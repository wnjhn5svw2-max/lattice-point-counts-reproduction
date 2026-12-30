# Lattice-point counts in polygonal bands and convex polygons

**Reproduction materials · Version 1.0.0**

These materials accompany H. Matsunami, *Sharp moment thresholds and height extension for lattice-point counts in polygonal bands and convex polygons*. Begin with [the reproduction guide](REPRODUCE.md). The formal entry point is [J4D.fixed_profile_theorem](lean/B06/Threshold.lean). Build the target **B06** explicitly.

## Theorem 1 · Fixed profiles

For a fixed width \(a>0\), two continuous finite piecewise-linear profiles on the same open interval \((0,a)\) are fixed before varying the height. The translated lattice uses independent uniform phases, with a shared vertical phase across columns. For a positive integer \(r\), the following are formalized:
- Universal determination of all small-height marginal laws from the first \(r\) raw moment curves at small heights is equivalent to \(r\ge\lceil a\rceil\).
- Universal determination of all positive-height marginal laws from the same small-height moments is equivalent to the same threshold.
- Equality of the small-height marginal laws themselves implies equality of all positive-height marginal laws (no moment-order threshold in this implication).

The laws here are marginal at each height. There is no assertion of joint equality across heights or equality at each translation. At width at most one, no observations are needed and the minimum positive order is one.

The comment in `lean/J4D/Target.lean` refers to an intermediate result with a witness hypothesis. The completed target provides the witness in `lean/B06/Witness.lean` and assembles the result in `lean/B06/Threshold.lean`.

## Evidence and limits

The 69 project modules were built in a new directory using the four unchanged configuration files. The same Lean kernel replayed the declarations. We checked 619 type fingerprints, 618 applicable bodies, dependencies and reachable axioms. The 109 additions within that total comprise 94 theorems and 15 definitions. The build used pinned upstream binaries and prebuilt dependencies. Twelve exact arithmetic regression checks also matched their reference JSON files.

The formal result covers the three clauses of Theorem 1 only. The convex-model Theorems 2–4, Proposition 1, the appendices as a whole and derivation of the width-three example's absolute probability vectors from the shapes are outside this certification. Finite checks illustrate particular cases. They establish neither the whole paper nor its novelty. AI assisted with the research, code and checks. The author reports no understanding of the arguments and proofs and no independent verification. No independent human specialist review or journal peer review is claimed.

## Contents and rights

- `lean/` contains only the fixed project inputs.
- `verification/` contains controls, a replay driver and expected structural fingerprints.
- `pins/` and `tools/` specify acquisition, verification and the build.
- `checks/`, `data/` and `verify_checks.py` supply finite diagnostics.
- [Release notes](RELEASE_NOTES.md) and [dependency notices](THIRD_PARTY_NOTICES.md) describe the release and the upstream materials.

The manuscript and private records are separate. Upstream packages and caches are acquired during reproduction and are not distributed here. See [license scope](LICENSE_SCOPE.md) for the division between MIT-licensed original code and documentation, CC0 data and technical metadata to the extent of the rights held in the original contributions, and third-party materials governed by their own terms. Cite these reproduction materials using [CITATION.cff](CITATION.cff).
