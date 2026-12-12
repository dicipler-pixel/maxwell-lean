# Local verification · 12 December 2026

Base commit 36251da8b4128b1e7af03f3684a8289b25c783e6. The new Lean files are imported by Maxwell.lean. The verification below applies to these source files. This record reports local execution independently of GitHub Actions.

- Lean 4.36.0-rc2, Linux x86_64, b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a. Mathlib 1b1ccf4b088b32fa3f23f2de1127433254a81e1e. All nine dependency sources came from GitHub archive URLs at their manifest revisions. The local build used transient path entries for those checkouts, so Lake emitted a source-kind warning. The committed manifest is unchanged. The build used prebuilt Mathlib cache files.
- Local lake build finished successfully (5846 jobs). There were linter and module-system warnings. The [build summary](build.txt) records the targets. It excludes repeated warnings and dependency progress.
- [Axiom audit](axioms.txt) passed for 311 distinct names, including 27 new names. No placeholder axiom or additional mathematical axiom appeared in these reports.
- [Kernel replay](replay.txt) passed for every one of the 22 files under Maxwell/. Run bash scripts/replay_all.sh after building. The script discovers files recursively. The old hosted workflow still uses an explicit subset. No workflow changes were made.
- The [OCR checks](sources.txt) apply to the 24 pre-existing records in Maxwell/Sources.lean. They do not cover every new citation. The eight partial matches were located in the scans separately. The direct references for new theorems appear in the module headers. OCR overlap alone cannot verify an equation.
- Recomputed both chapter comparison files and the [exact arithmetic test](../../docs/reading/test_I.txt) with Python 3. All three outputs matched the saved data byte for byte. 19,683 three-layer inputs were tested on a finite rational grid. A discrepancy in the 1892 editorial coefficient is conditional on reading the fraction as printed.

## Reproduce with the committed manifest

From the repository root, install the pinned Lean toolchain. With Git dependencies available, run the following commands.

```sh
lake exe cache get
lake build
bash scripts/check_axioms.sh
bash scripts/replay_all.sh
python3 scripts/check_sources.py
python3 docs/reading/test_I.py
```

The two collation scripts take a directory of ITEMID.txt files. See [sources.csv](../../docs/reading/sources.csv) for the Archive URLs. Compare mathematical notation against the printed image before attributing an error.
