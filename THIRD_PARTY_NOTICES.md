# Third-party dependencies — notices

This repository references public upstream packages by exact revisions; it does not contain their source code, object files or dependency-cache archives. It contains artifact hashes and URLs only, not copies of the upstream artifacts. Upstream licenses govern upstream materials separately from the license for the original project contributions.

For R7 we obtained each pinned source archive and checked the Git blob ID of its LICENSE against the expected revision record. No NOTICE-named file was detected in those nine source trees outside .git and .lake directories. This filename check does not settle attribution, redistribution rights or other obligations. Refer to the pinned upstream licenses for the applicable terms.

| Package | Exact commit | License recorded at pin | LICENSE git blob SHA-1 | Official pin-specific LICENSE |
|---|---|---|---|---|
| mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` | Apache-2.0 | `8dada3edaf50dbc082c9a125058f25def75e625a` | [LICENSE](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) |
| plausible | `77e08eddc486491d7b9e470926b3dbe50319451a` | Apache-2.0 | `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64` | [LICENSE](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) |
| LeanSearchClient | `25078369972d295301f5a1e53c3e5850cf6d9d4c` | Apache-2.0 | `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64` | [LICENSE](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) |
| importGraph | `e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b` | Apache-2.0 | `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64` | [LICENSE](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) |
| proofwidgets | `c4919189477c3221e6a204008998b0d724f49904` | Apache-2.0 | `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64` | [LICENSE](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) |
| aesop | `5d50b08dedd7d69b3d9b3176e0d58a23af228884` | Apache-2.0 | `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64` | [LICENSE](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) |
| Qq | `fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02` | Apache-2.0 | `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64` | [LICENSE](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) |
| batteries | `f5d04a9c4973d401c8c92500711518f7c656f034` | Apache-2.0 | `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64` | [LICENSE](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) |
| Cli | `02dbd02bc00ec4916e99b04b2245b30200e200d0` | MIT | `98b19b60b19889fb74443ff5fe2cf36babf017f9` | [LICENSE](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) |

The Lean/Lake 4.19.0/5.0.0 toolchain, leantar, ProofWidgets release assets, external cache files and Python runtime are required or referenced by the reproduction workflow, not bundled. If redistribution of any upstream asset is proposed, audit the exact asset's LICENSE/NOTICE requirements and add its required notices separately. The original contribution license scope is described in [LICENSE_SCOPE.md](LICENSE_SCOPE.md). Nothing in that scope relicenses third-party materials or grants rights in upstream software, names, or licenses.
