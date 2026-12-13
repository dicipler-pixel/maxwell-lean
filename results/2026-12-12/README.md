# Verification of the 12 December Maxwell sources

[GitHub Actions run 49132593302](https://github.com/dicipler-pixel/maxwell-lean/actions/runs/49132593302) succeeded on 13 December 2026 for PR #3 at head `94fe3cd361f8b2800c931fb9ab12d7424630c170`. These files document that run only. Each later branch needs fresh CI.

The [lean-evidence artifact](https://github.com/dicipler-pixel/maxwell-lean/actions/runs/49132593302/artifacts/16684321683) has ZIP SHA-256 `26782cb90157bae3920138d5917399a8c6d086db7a7dcb4b192821a1b66f1f40`. Its toolchain and manifest match the reviewed head byte for byte. Lean is 4.36.0 and Mathlib is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Each linked file below is an unedited copy of its corresponding artifact member.

| Evidence | Artifact member | Outcome |
| --- | --- | --- |
| [Build](build.txt) | build.log | 5,864 jobs completed, warnings retained |
| [Axioms](axioms.txt) | axioms.log | 313 reports, standard axioms only |
| [Kernel replay](replay.txt) | replay.log | 22 modules passed |
| [OCR](sources.txt) | sources.log | 16 matches, 8 partial, 0 missing |

Check the eight partial matches against the printed pages. The OCR test covers the 24 registered quotations and cannot establish that an equation is correct.

The [earlier local RC2 record](https://github.com/dicipler-pixel/maxwell-lean/tree/94fe3cd361f8b2800c931fb9ab12d7424630c170/results/2026-12-12) covers 311 names and uses temporary dependency paths. It also describes the separate arithmetic and collation checks.
