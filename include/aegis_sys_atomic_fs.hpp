// @doc_ref: DOC-103 (docs/living_apps/DOC_103_aegis_core.md) | @work_order: AL-DEV-323
// ==============================================================================
// AEGIS CORE (libaegis_sys): ATOMIC FILESYSTEM, NOFOLLOW READS & OFD LOCK RAII
// File: packages/aegis-core/include/aegis_sys_atomic_fs.hpp
//
// Provides crash-safe 0600 atomic file replacement, O_APPEND + fdatasync record
// appends, symlink-safe bounded file reads, canonical root confinement checks,
// and RAII Open File Description (OFD) file locking.
//
// Strict Rule 6: Zero em-dashes and zero en-dashes across all source and comments.
// ==============================================================================

#ifndef AEGIS_CORE_SYS_ATOMIC_FS_HPP
#define AEGIS_CORE_SYS_ATOMIC_FS_HPP

#include "aegis_durable_io_lock.hpp"

#include <atomic>
#include <cerrno>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <fcntl.h>
#include <filesystem>
#include <string>
#include <string_view>
#include <sys/stat.h>
#include <sys/types.h>
#include <time.h>
#include <unistd.h>
#include <utility>
#include <vector>

namespace aegis::sys {

namespace fs = std::filesystem;

namespace detail {

inline void set_err(std::string* errOut, std::string msg) {
    if (errOut != nullptr) {
        *errOut = std::move(msg);
    }
}

inline std::string errno_msg(std::string_view prefix, int errNum) {
    std::string out(prefix);
    out += ": ";
    out += std::strerror(errNum);
    out += " (errno=";
    out += std::to_string(errNum);
    out += ")";
    return out;
}

inline uint64_t monotonic_ns_now() noexcept {
    struct timespec ts {};
    if (::clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0ULL;
    }
    return static_cast<uint64_t>(ts.tv_sec) * 1000000000ULL +
           static_cast<uint64_t>(ts.tv_nsec);
}

inline uint64_t next_stage_seq() noexcept {
    static std::atomic<uint64_t> sSeq{1ULL};
    return sSeq.fetch_add(1ULL, std::memory_order_relaxed);
}

inline bool fsync_retry(int fd) noexcept {
    while (true) {
        errno = 0;
        if (::fsync(fd) == 0) {
            return true;
        }
        if (errno == EINTR) {
            continue;
        }
        return false;
    }
}

inline bool fdatasync_retry(int fd) noexcept {
    while (true) {
        errno = 0;
#if defined(__APPLE__)
        if (::fcntl(fd, F_FULLFSYNC) == 0) {
            return true;
        }
        if (errno == EINTR) {
            continue;
        }
        if (errno == ENOTSUP || errno == EINVAL) {
            errno = 0;
            if (::fsync(fd) == 0) {
                return true;
            }
            if (errno == EINTR) {
                continue;
            }
        }
        return false;
#else
        if (::fdatasync(fd) == 0) {
            return true;
        }
        if (errno == EINTR) {
            continue;
        }
        return false;
#endif
    }
}

inline bool fsync_parent_dir_best_effort(const fs::path& target) noexcept {
    const fs::path parent = target.has_parent_path() ? target.parent_path() : fs::path(".");
    const int dfd = ::open(parent.c_str(), O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (dfd < 0) return false;
    const bool ok = (::fsync(dfd) == 0);
    (void)::close(dfd);
    return ok;
}

inline bool write_all_fd_retry(int fd, const void* buf, size_t len) noexcept {
    const uint8_t* ptr = static_cast<const uint8_t*>(buf);
    size_t written = 0;
    while (written < len) {
        errno = 0;
        const ssize_t n = ::write(fd, ptr + written, len - written);
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            return false;
        }
        if (n == 0) {
            errno = EIO;
            return false;
        }
        written += static_cast<size_t>(n);
    }
    return true;
}

inline bool ensure_parent_dir_exists(const fs::path& target, std::string* errOut) {
    fs::path parent = target.parent_path();
    if (parent.empty()) {
        return true;
    }
    struct stat pst {};
    errno = 0;
    if (::lstat(parent.c_str(), &pst) == 0) {
        if (S_ISDIR(pst.st_mode)) {
            return true;
        }
        if (S_ISLNK(pst.st_mode)) {
            struct stat resolvedSt {};
            if (::stat(parent.c_str(), &resolvedSt) == 0 && S_ISDIR(resolvedSt.st_mode)) {
                return true;
            }
        }
        set_err(errOut, "Parent path exists and is not a directory: " + parent.string());
        return false;
    }
    if (errno != ENOENT) {
        set_err(errOut, errno_msg("Failed to stat parent directory " + parent.string(), errno));
        return false;
    }
    std::error_code ec;
    fs::create_directories(parent, ec);
    if (ec) {
        set_err(errOut, "Failed to create parent directory " + parent.string() + ": " + ec.message());
        return false;
    }
    (void)::chmod(parent.c_str(), 0700);
    return true;
}

inline std::vector<std::string> split_norm_components(const fs::path& p) {
    std::vector<std::string> parts;
    for (const auto& comp : p) {
        const std::string s = comp.string();
        if (s.empty() || s == "/" || s == ".") {
            continue;
        }
        parts.push_back(s);
    }
    return parts;
}

inline bool verify_path_within_root_impl(
    const fs::path& canonRoot,
    const std::vector<std::string>& rootParts,
    const fs::path& candidate,
    fs::path* canonicalOut,
    unsigned int depth
) {
    if (depth > 16u || candidate.empty()) {
        return false;
    }
    std::error_code ec;
    const fs::path resolvedInput = candidate.is_absolute() ? candidate : (canonRoot / candidate);
    const fs::path canonCand = fs::weakly_canonical(resolvedInput, ec);
    if (ec || canonCand.empty() || !canonCand.is_absolute()) {
        return false;
    }

    const std::vector<std::string> candParts = split_norm_components(canonCand);
    if (candParts.size() < rootParts.size()) {
        return false;
    }
    for (size_t i = 0; i < rootParts.size(); ++i) {
        if (candParts[i] != rootParts[i]) {
            return false;
        }
    }

    // Walk trailing components to catch dangling symlinks that weakly_canonical leaves unexpanded.
    fs::path cur = canonRoot;
    for (size_t i = rootParts.size(); i < candParts.size(); ++i) {
        cur /= candParts[i];
        std::error_code sec;
        const fs::file_status st = fs::symlink_status(cur, sec);
        if (!sec && fs::is_symlink(st)) {
            std::error_code lec;
            const fs::path linkTarget = fs::read_symlink(cur, lec);
            if (lec || linkTarget.empty()) {
                return false;
            }
            fs::path nextPath = linkTarget.is_absolute()
                ? linkTarget
                : (cur.parent_path() / linkTarget);
            for (size_t j = i + 1; j < candParts.size(); ++j) {
                nextPath /= candParts[j];
            }
            return verify_path_within_root_impl(canonRoot, rootParts, nextPath, canonicalOut, depth + 1u);
        }
    }

    if (canonicalOut != nullptr) {
        *canonicalOut = canonCand;
    }
    return true;
}

} // namespace detail

inline bool atomic_write_file_0600(
    const fs::path& target,
    std::string_view bytes,
    std::string* errOut = nullptr
) {
    if (target.empty() || target.filename().empty()) {
        detail::set_err(errOut, "atomic_write_file_0600 requires a non-empty file path");
        return false;
    }

    struct stat existingSt {};
    errno = 0;
    if (::lstat(target.c_str(), &existingSt) == 0) {
        if (S_ISLNK(existingSt.st_mode)) {
            detail::set_err(errOut, "Refusing to write through or replace symlink target: " + target.string());
            return false;
        }
        if (!S_ISREG(existingSt.st_mode)) {
            detail::set_err(errOut, "Refusing to overwrite non-regular target: " + target.string());
            return false;
        }
    } else if (errno != ENOENT) {
        detail::set_err(errOut, detail::errno_msg("lstat failed on target " + target.string(), errno));
        return false;
    }

    if (!detail::ensure_parent_dir_exists(target, errOut)) {
        return false;
    }

    fs::path parent = target.parent_path();
    if (parent.empty()) {
        parent = ".";
    }
    const std::string baseName = target.filename().string();
    const pid_t pid = ::getpid();

    fs::path stagePath;
    int fd = -1;
    int lastErr = 0;
    for (int attempt = 0; attempt < 16; ++attempt) {
        const uint64_t seq = detail::next_stage_seq();
        const uint64_t mono = detail::monotonic_ns_now();
        stagePath = parent / ("." + baseName + ".aegis_stage." +
                              std::to_string(static_cast<long long>(pid)) + "." +
                              std::to_string(seq) + "." +
                              std::to_string(mono));
        errno = 0;
        fd = ::open(
            stagePath.c_str(),
            O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC,
            static_cast<mode_t>(0600)
        );
        if (fd >= 0) {
            break;
        }
        lastErr = errno;
        if (lastErr != EEXIST) {
            break;
        }
    }

    if (fd < 0) {
        detail::set_err(errOut, detail::errno_msg("Failed to create stage file for " + target.string(), lastErr));
        return false;
    }

    if (!bytes.empty() && !detail::write_all_fd_retry(fd, bytes.data(), bytes.size())) {
        const int werr = errno;
        (void)::close(fd);
        (void)::unlink(stagePath.c_str());
        detail::set_err(errOut, detail::errno_msg("Failed writing stage file for " + target.string(), werr));
        return false;
    }

    errno = 0;
    if (::fchmod(fd, static_cast<mode_t>(0600)) != 0) {
        const int cerr = errno;
        (void)::close(fd);
        (void)::unlink(stagePath.c_str());
        detail::set_err(errOut, detail::errno_msg("fchmod(0600) failed on stage file for " + target.string(), cerr));
        return false;
    }

    if (!detail::fsync_retry(fd)) {
        const int serr = errno;
        (void)::close(fd);
        (void)::unlink(stagePath.c_str());
        detail::set_err(errOut, detail::errno_msg("fsync failed on stage file for " + target.string(), serr));
        return false;
    }

    errno = 0;
    if (::close(fd) != 0 && errno != EINTR) {
        const int clerr = errno;
        (void)::unlink(stagePath.c_str());
        detail::set_err(errOut, detail::errno_msg("close failed on stage file for " + target.string(), clerr));
        return false;
    }

    struct stat recheckSt {};
    errno = 0;
    if (::lstat(target.c_str(), &recheckSt) == 0) {
        if (S_ISLNK(recheckSt.st_mode) || !S_ISREG(recheckSt.st_mode)) {
            (void)::unlink(stagePath.c_str());
            detail::set_err(errOut, "Target became a symlink or non-regular file prior to rename: " + target.string());
            return false;
        }
    } else if (errno != ENOENT) {
        const int lerr = errno;
        (void)::unlink(stagePath.c_str());
        detail::set_err(errOut, detail::errno_msg("Pre-rename lstat failed on " + target.string(), lerr));
        return false;
    }

    errno = 0;
    if (::rename(stagePath.c_str(), target.c_str()) != 0) {
        const int rerr = errno;
        (void)::unlink(stagePath.c_str());
        detail::set_err(errOut, detail::errno_msg("rename failed for " + target.string(), rerr));
        return false;
    }

    if (!aegis::io::fsync_parent_dir(target)) {
        detail::set_err(errOut, "fsync_parent_dir failed for " + target.string());
        return false;
    }

    return true;
}

inline bool append_record_0600_fdatasync(
    const fs::path& target,
    const void* data,
    size_t len,
    std::string* errOut = nullptr
) {
    if (target.empty() || target.filename().empty()) {
        detail::set_err(errOut, "append_record_0600_fdatasync requires a non-empty file path");
        return false;
    }
    if (len > 0 && data == nullptr) {
        detail::set_err(errOut, "append_record_0600_fdatasync received null data pointer with non-zero length");
        return false;
    }

    if (!detail::ensure_parent_dir_exists(target, errOut)) {
        return false;
    }

    errno = 0;
    const int fd = ::open(
        target.c_str(),
        O_WRONLY | O_CREAT | O_APPEND | O_NOFOLLOW | O_CLOEXEC,
        static_cast<mode_t>(0600)
    );
    if (fd < 0) {
        detail::set_err(errOut, detail::errno_msg("Failed to open append target " + target.string(), errno));
        return false;
    }

    struct stat st {};
    errno = 0;
    if (::fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
        const int serr = errno;
        (void)::close(fd);
        detail::set_err(
            errOut,
            serr != 0
                ? detail::errno_msg("fstat failed on append target " + target.string(), serr)
                : ("Append target is not a regular file: " + target.string())
        );
        return false;
    }

    if ((st.st_mode & static_cast<mode_t>(0777)) != static_cast<mode_t>(0600)) {
        errno = 0;
        if (::fchmod(fd, static_cast<mode_t>(0600)) != 0) {
            const int cerr = errno;
            (void)::close(fd);
            detail::set_err(errOut, detail::errno_msg("fchmod(0600) failed on " + target.string(), cerr));
            return false;
        }
    }

    if (len > 0 && !detail::write_all_fd_retry(fd, data, len)) {
        const int werr = errno;
        (void)::close(fd);
        detail::set_err(errOut, detail::errno_msg("Atomic append write failed on " + target.string(), werr));
        return false;
    }

    if (!detail::fdatasync_retry(fd)) {
        const int derr = errno;
        (void)::close(fd);
        detail::set_err(errOut, detail::errno_msg("fdatasync failed on " + target.string(), derr));
        return false;
    }

    errno = 0;
    if (::close(fd) != 0 && errno != EINTR) {
        detail::set_err(errOut, detail::errno_msg("close failed on " + target.string(), errno));
        return false;
    }

    // AL-DEV-856 (P1-1): Ensure directory entry durability for newly created or extended append logs
    (void)detail::fsync_parent_dir_best_effort(target);
    return true;
}

inline bool read_file_bounded_nofollow(
    const fs::path& target,
    size_t maxBytes,
    std::string& out,
    std::string* errOut = nullptr
) {
    out.clear();
    if (target.empty()) {
        detail::set_err(errOut, "read_file_bounded_nofollow requires a non-empty file path");
        return false;
    }

    errno = 0;
    const int fd = ::open(target.c_str(), O_RDONLY | O_NOFOLLOW | O_CLOEXEC);
    if (fd < 0) {
        detail::set_err(errOut, detail::errno_msg("Failed to open file for bounded read: " + target.string(), errno));
        return false;
    }

    struct stat st {};
    errno = 0;
    if (::fstat(fd, &st) != 0) {
        const int serr = errno;
        (void)::close(fd);
        detail::set_err(errOut, detail::errno_msg("fstat failed on " + target.string(), serr));
        return false;
    }
    if (!S_ISREG(st.st_mode)) {
        (void)::close(fd);
        detail::set_err(errOut, "Target is not a regular file: " + target.string());
        return false;
    }
    if (st.st_size < 0 || static_cast<uint64_t>(st.st_size) > static_cast<uint64_t>(maxBytes)) {
        (void)::close(fd);
        detail::set_err(
            errOut,
            "File size (" + std::to_string(static_cast<long long>(st.st_size)) +
            ") exceeds maxBytes bound (" + std::to_string(maxBytes) + "): " + target.string()
        );
        return false;
    }

    std::string buf;
    buf.reserve(static_cast<size_t>(st.st_size));
    char chunk[16384];
    while (true) {
        errno = 0;
        const ssize_t n = ::read(fd, chunk, sizeof(chunk));
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            const int rerr = errno;
            (void)::close(fd);
            detail::set_err(errOut, detail::errno_msg("Read error on " + target.string(), rerr));
            return false;
        }
        if (n == 0) {
            break;
        }
        const size_t got = static_cast<size_t>(n);
        if (got > maxBytes - buf.size()) {
            (void)::close(fd);
            detail::set_err(errOut, "File grew past maxBytes bound during read: " + target.string());
            return false;
        }
        buf.append(chunk, got);
    }

    (void)::close(fd);
    out = std::move(buf);
    return true;
}

inline bool verify_path_within_root(
    const fs::path& rootDir,
    const fs::path& candidate,
    fs::path* canonicalOut = nullptr
) {
    if (rootDir.empty() || candidate.empty()) {
        return false;
    }
    std::error_code ec;
    const fs::path canonRoot = fs::weakly_canonical(rootDir, ec);
    if (ec || canonRoot.empty() || !canonRoot.is_absolute()) {
        return false;
    }
    const std::vector<std::string> rootParts = detail::split_norm_components(canonRoot);
    return detail::verify_path_within_root_impl(canonRoot, rootParts, candidate, canonicalOut, 0u);
}

class ScopedFileLock {
public:
    ScopedFileLock() noexcept = default;

    explicit ScopedFileLock(
        const fs::path& lockPath,
        bool exclusive = true,
        bool nonBlocking = false,
        std::string* errOut = nullptr
    ) {
        (void)acquire(lockPath, exclusive, nonBlocking, errOut);
    }

    ScopedFileLock(const ScopedFileLock&) = delete;
    ScopedFileLock& operator=(const ScopedFileLock&) = delete;

    ScopedFileLock(ScopedFileLock&& other) noexcept
        : lockPath_(std::move(other.lockPath_)),
          fd_(other.fd_),
          locked_(other.locked_) {
        other.fd_ = -1;
        other.locked_ = false;
    }

    ScopedFileLock& operator=(ScopedFileLock&& other) noexcept {
        if (this != &other) {
            release();
            lockPath_ = std::move(other.lockPath_);
            fd_ = other.fd_;
            locked_ = other.locked_;
            other.fd_ = -1;
            other.locked_ = false;
        }
        return *this;
    }

    ~ScopedFileLock() noexcept {
        release();
    }

    bool acquire(
        const fs::path& lockPath,
        bool exclusive = true,
        bool nonBlocking = false,
        std::string* errOut = nullptr
    ) {
        release();
        if (lockPath.empty() || lockPath.filename().empty()) {
            detail::set_err(errOut, "ScopedFileLock requires a non-empty lockfile path");
            return false;
        }
        if (!detail::ensure_parent_dir_exists(lockPath, errOut)) {
            return false;
        }

        errno = 0;
        const int fd = ::open(
            lockPath.c_str(),
            O_RDWR | O_CREAT | O_NOFOLLOW | O_CLOEXEC,
            static_cast<mode_t>(0600)
        );
        if (fd < 0) {
            detail::set_err(errOut, detail::errno_msg("Failed to open lockfile " + lockPath.string(), errno));
            return false;
        }

        struct stat st {};
        if (::fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
            (void)::close(fd);
            detail::set_err(errOut, "Lockfile is not a regular file: " + lockPath.string());
            return false;
        }
        (void)::fchmod(fd, static_cast<mode_t>(0600));

        if (!aegis::io::acquire_ofd_lock_fd(fd, exclusive, nonBlocking)) {
            const int lerr = errno;
            (void)::close(fd);
            detail::set_err(errOut, detail::errno_msg("Failed to acquire OFD lock on " + lockPath.string(), lerr));
            return false;
        }

        lockPath_ = lockPath;
        fd_ = fd;
        locked_ = true;
        return true;
    }

    void release() noexcept {
        if (fd_ >= 0) {
            if (locked_) {
                aegis::io::release_ofd_lock_fd(fd_);
            }
            (void)::close(fd_);
            fd_ = -1;
            locked_ = false;
        }
        lockPath_.clear();
    }

    bool is_locked() const noexcept { return locked_ && fd_ >= 0; }
    bool owns_lock() const noexcept { return is_locked(); }
    explicit operator bool() const noexcept { return is_locked(); }
    int fd() const noexcept { return fd_; }
    const fs::path& path() const noexcept { return lockPath_; }

private:
    fs::path lockPath_{};
    int fd_ = -1;
    bool locked_ = false;
};

} // namespace aegis::sys

#endif // AEGIS_CORE_SYS_ATOMIC_FS_HPP
