# Release notes · 1.0.0

This release retains the 69 Lean sources, four configuration files, public acquisition pins, verification fixtures, reference fingerprints and finite test data. The text clarifications in the paper leave the formal target unchanged.

The source checker now runs the cross-check of all four configuration files. The driver checks for the pinned executables, records each command, checks the manifest before and after the run and rechecks the project inputs after replay. Expected results and test thresholds are unchanged.

A fresh B06 build, same-kernel replay, structural comparison and all 12 finite checks passed on Linux x86_64 using a prebuilt upstream cache. See [REPRODUCE.md](REPRODUCE.md) for the scope and limitations. This result covers the fixed-profile Theorem 1. It provides no certification of the entire article.

The release includes citation metadata and a file-specific license scope. See [LICENSE_SCOPE.md](LICENSE_SCOPE.md).
