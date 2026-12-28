// @doc_ref: DOC-103 (docs/living_apps/DOC_103_aegis_core.md) | @work_order: AL-DEV-218B
// ==============================================================================
// AEGIS CORE: CANONICAL POSIX OFD LOCKING & DURABLE I/O PRIMITIVES
// File: packages/aegis-core/include/aegis_durable_io_lock.hpp
//
// Provides:
//   1. Non-blocking and blocking POSIX Open File Description (`F_OFD_SETLK` /
//      `F_OFD_SETLKW`) lock acquisition and release on stable lock inodes
//      (zero lockfile unlink race, zero process-wide `F_SETLK` close-on-any-FD
//      drop hazard).
//   2. EINTR-resilient `pwrite_all_retry()`, `pread_all_retry()`, and
//      `fsync_parent_dir()` primitives.
//
// Strict Rule 6: Zero em-dashes and zero en-dashes across all source and comments.
// ==============================================================================

#ifndef AEGIS_CORE_DURABLE_IO_LOCK_HPP
#define AEGIS_CORE_DURABLE_IO_LOCK_HPP

#include <cerrno>
#include <cstddef>
#include <cstdint>
#include <fcntl.h>
#include <filesystem>
#include <string>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

#ifndef F_OFD_GETLK
#define F_OFD_GETLK 36
#endif
#ifndef F_OFD_SETLK
#define F_OFD_SETLK 37
#endif
#ifndef F_OFD_SETLKW
#define F_OFD_SETLKW 38
#endif

namespace aegis::io {

inline bool acquire_ofd_lock_fd(int fd, bool exclusive = true, bool nonBlocking = false) noexcept {
    if (fd < 0) return false;
#if defined(__linux__)
    struct flock fl {};
    fl.l_type   = exclusive ? F_WRLCK : F_RDLCK;
    fl.l_whence = SEEK_SET;
    fl.l_start  = 0;
    fl.l_len    = 0;
    fl.l_pid    = 0;
    const int cmd = nonBlocking ? F_OFD_SETLK : F_OFD_SETLKW;
    while (true) {
        errno = 0;
        if (::fcntl(fd, cmd, &fl) == 0) {
            return true;
        }
        if (errno == EINTR) continue;
        if (errno == EINVAL) {
            break;
        }
        return false;
    }
#endif
    const int fallbackFlags = (exclusive ? LOCK_EX : LOCK_SH) | (nonBlocking ? LOCK_NB : 0);
    while (true) {
        errno = 0;
        if (::flock(fd, fallbackFlags) == 0) return true;
        if (errno == EINTR) continue;
        return false;
    }
}

inline void release_ofd_lock_fd(int fd) noexcept {
    if (fd < 0) return;
#if defined(__linux__)
    struct flock fl {};
    fl.l_type   = F_UNLCK;
    fl.l_whence = SEEK_SET;
    fl.l_start  = 0;
    fl.l_len    = 0;
    fl.l_pid    = 0;
    if (::fcntl(fd, F_OFD_SETLK, &fl) == 0) {
        return;
    }
#endif
    (void)::flock(fd, LOCK_UN);
}

inline bool pwrite_all_retry(int fd, const void* buf, size_t len, off_t offset) noexcept {
    const uint8_t* ptr = static_cast<const uint8_t*>(buf);
    size_t written = 0;
    while (written < len) {
        errno = 0;
        ssize_t n = ::pwrite(fd, ptr + written, len - written, offset + static_cast<off_t>(written));
        if (n < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        if (n == 0) return false;
        written += static_cast<size_t>(n);
    }
    return true;
}

inline bool pread_all_retry(int fd, void* buf, size_t len, off_t offset) noexcept {
    uint8_t* ptr = static_cast<uint8_t*>(buf);
    size_t totalRead = 0;
    while (totalRead < len) {
        errno = 0;
        ssize_t n = ::pread(fd, ptr + totalRead, len - totalRead, offset + static_cast<off_t>(totalRead));
        if (n < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        if (n == 0) return false;
        totalRead += static_cast<size_t>(n);
    }
    return true;
}

inline bool fsync_parent_dir(const std::filesystem::path& targetPath) noexcept {
    std::error_code ec;
    std::filesystem::path parent = targetPath.parent_path();
    if (parent.empty()) parent = ".";
    int dirFd = ::open(parent.c_str(), O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (dirFd < 0) return false;
    bool ok = (::fsync(dirFd) == 0);
    ::close(dirFd);
    return ok;
}

} // namespace aegis::io

#endif // AEGIS_CORE_DURABLE_IO_LOCK_HPP
