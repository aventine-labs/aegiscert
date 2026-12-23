// @doc_ref: DOC-103 (docs/living_apps/DOC_103_aegis_core.md) | @work_order: AL-DEV-218A
// ==============================================================================
// AEGIS CORE: CANONICAL RFC 8259 JSON ESCAPE & MINIMAL SERIALIZATION PRIMITIVES
// File: packages/aegis-core/include/aegis_json_minimal.hpp
//
// Consolidates the 5 duplicated jsonEscape / jsonEscapePal implementations
// across acvs, aldb, os_pal, aegis-pdf, and aegis-specula into one strict
// RFC 8259 control-character-safe implementation.
//
// Strict Rule 6: Zero em-dashes and zero en-dashes across all source and comments.
// ==============================================================================

#ifndef AEGIS_CORE_JSON_MINIMAL_HPP
#define AEGIS_CORE_JSON_MINIMAL_HPP

#include <string>
#include <string_view>

namespace aegis::json {

inline std::string escape(std::string_view input) {
    static constexpr char kHex[] = "0123456789abcdef";
    std::string out;
    out.reserve(input.size() + 8);
    for (unsigned char c : input) {
        switch (c) {
            case '"':  out += "\\\""; break;
            case '\\': out += "\\\\"; break;
            case '\b': out += "\\b";  break;
            case '\f': out += "\\f";  break;
            case '\n': out += "\\n";  break;
            case '\r': out += "\\r";  break;
            case '\t': out += "\\t";  break;
            default:
                if (c < 0x20u) {
                    out += "\\u00";
                    out.push_back(kHex[(c >> 4) & 0x0Fu]);
                    out.push_back(kHex[c & 0x0Fu]);
                } else {
                    out.push_back(static_cast<char>(c));
                }
                break;
        }
    }
    return out;
}

} // namespace aegis::json

#endif // AEGIS_CORE_JSON_MINIMAL_HPP
