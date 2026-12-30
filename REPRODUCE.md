# Reproducing the fixed-profile result

**Reproduction materials · Version 1.0.0**

Use a clean, extracted copy of this directory. It must contain exactly the files covered by `SOURCE_MANIFEST.sha256` plus that manifest. Export without Git history, dotfiles, build products or editor files. Check the manifest digest against a trusted copy before running code. A local checksum alone cannot authenticate its publisher.

## 1. Local checks

Use Bash on Linux x86_64 with Python 3.11 or later, curl, GNU tar and zstd. On WSL2 Debian, use the Linux filesystem under your home directory. Start at the directory containing this guide. Keep the following commands in one shell. The first block runs offline.

~~~bash
set -euo pipefail
BASE="$(mktemp -d "$HOME/paper1-repro.XXXXXXXX")"
printf 'Work directory %s\n' "$BASE"
python3 -I -B tools/verify_manifest.py
python3 -I -B tools/verify_formal.py
python3 -I -B verify_checks.py
~~~

Expect 619 declared source entries with matching names, locations and hashes, nine pinned packages, 69 project modules in the B06 closure, 25 distinct direct external imports and 12 matching JSON outputs. The source check reports that it has not run Lean. The last block below performs that separate test.

## 2. Pinned public dependencies

~~~bash
python3 -I -B tools/provision.py "$BASE/env" --timeout 900 --workers 16 2>&1 | tee "$BASE/provision.log"
~~~

The timeout applies to each transfer. Allow the public endpoints in `pins/retrieval.json`, their release redirects and the mathlib cache at `lakecache.blob.core.windows.net`. There are 12 archives, including Lean 4.19.0, leantar, ProofWidgets assets and nine package sources, plus 2,256 pinned prebuilt cache archives. Every archive is checked against its SHA-256 before use. A moved tag, changed compression, timeout or missing archive requires investigation. Stop on failure. Keep the logs and use a new work directory for any later attempt. Never bypass a mismatch or replace the pinned versions.

For the nine package trees the verifier skips .git and .lake directories, hashes each .lean file and every lean-toolchain, lake-manifest.json or lakefile.toml, then hashes a sorted JSON map of relative POSIX paths to hex digests with Python's default ASCII escaping and compact separators. It also checks package revisions, archive hashes and LICENSE Git blobs. This procedure uses upstream binaries and prebuilt artifacts. It does not rebuild all dependencies from source.

## 3. New project build and replay

~~~bash
python3 -I -B tools/run_lean.py "$BASE/env" "$BASE/run" 2>&1 | tee "$BASE/run.log"
python3 -I -B tools/verify_manifest.py
~~~

The output directory must be new. The driver copies the 73 inputs into an empty project and writes a local package override outside the source tree. It runs `lake --packages=… --file=completed.toml --wfail build B06` from that project. The default target J4A would reach only 14 modules. Check the final PASS and the per-command stdout, stderr, timestamps and exit codes under `$BASE/run/logs`. Keep paths and logs private.

| Check | Required result |
|---|---|
| Build | 69 modules, no warnings, project inputs unchanged |
| Probe, Smoke, Meaning | exit 0, eight axiom reports in Meaning |
| Reject | exit 1, type mismatches on lines 4, 6, 8, 12 |
| Refute | exit 1, type mismatches on lines 5, 9, 11, 11, 14 |
| ReplayLive | fresh same-kernel replay and dependency graph |
| Structural comparison | 619 types, 618 applicable bodies, direct references and reachable axioms match |
| Exact checks | 12 byte-identical JSON outputs |

The 619 include 510 earlier declarations and 109 additions. Each of the 109 reaches exactly Classical.choice, Quot.sound and propext. The inductive J4B.Strip has no body to compare. The main theorem reaches 319 named source declarations including itself and 96 additions. The whole graph has 32,910 vertices and 687,419 edges. None of the 180 excluded compiler-generated entries is reachable. Technical checks use structural hashes with child hashes substituted for local indices. Rechecking an existing graph with `python3 -I -B tools/verify_formal.py --dag "$BASE/run/dag.txt.gz"` only checks the supplied record. A new build and replay require all steps above.

## 4. Reference run

R7 passed on Debian 13 x86_64 with Python 3.12.16, Lean 4.19.0 (6caaee842e94) and Lake 5.0.0-6caaee8. Provisioning took 492 s. The full driver took 162 s including the controls, replay and finite checks. The unpacked environment and run directory together occupied about 3.70 GiB of apparent file size at completion. Allow at least 10 GiB free as a working estimate. Peak memory, peak disk use, transfer time on other networks and WSL2 performance were not measured. No other proof kernel was tested.
