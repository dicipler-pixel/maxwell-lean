# Can the last exposure tell two stacks apart?

Jeromie Beasley · modern inverse problem · 13 December 2026

**One later exposure suffices under a finite mode bound.** At most K distinct positive relaxation times are allowed in each candidate. Start with the same normalized linear stack and two calibrated preparations. At K−1 distinct positive times observe both recovery R and rapid-charge survival S. Use the steady-charge decay P = R + S for the last observation. All compared preparations must preserve the same stack parameters.

[Sampling.md](Sampling.md) proves in writing that one extra P reading strictly after the pairs identifies the aggregate distribution. A nonnegative exposure with genuine later weight works too. It also explains why ambiguous candidates must interlace, how an earlier reading can fail and why one fewer scalar generally leaves alternatives. Normalization supplies the observations at zero. The procedure cannot recover layer order or resolve equal time constants. Exact identification alone gives no noise tolerance.

| Check | Where to look |
|---|---|
| Two explicit candidates agree at log 2 and disagree at 2 log 2 | [Exact example and enumeration](expected/verify.txt) |
| A whole recovery curve can hide a mode at the mean | [Derivations M1–M8](Proofs.md) |
| Integral identity for an ideal pair of preparations | [Lean source](../../Maxwell/Modern/RecoveryWindow.lean) and [scope](../../docs/reading/RecoveryWindow.md) |
| Candidate means admitted by finite tolerances | [Design](design.md), [grid](expected/grid.csv) and [extension plan](extension-plan.md) |
| Finite charging pulse and calibration errors | [Pulse table](expected/pulse.csv) and [three preparations](expected/three-runs.csv) |

The two notes use different examples. The letters A and B are local to each note. The grid varies over mixtures on 121 allowed times, so its 905 candidates for recovery alone at T = 2 and tolerance 0.001 are compatible with an exact theorem that assumes a small known K. All examples are mathematical models. No optical data are fitted.

## Reproduce

Use Python 3.12 with assertions enabled in this folder. For the rational examples and enumeration, run the first command alone. It uses the standard library.

    python verify.py
    python -m pip install -r requirements.txt
    python replay.py --out my-run

The full replay runs eight scripts, including 16,016 linear programs, the integral error checks and a million generated mixtures. It retains all intermediate files in a new output directory. Omit the output option for a temporary directory. The three CSVs are compared cell by cell as text. Differences in solver or floating-point versions may require inspecting the residuals before interpretation. The test of the Jacobian polynomial at a rational substitution is a finite diagnostic. The general argument is in the note.

These are AI-assisted written arguments and numerical checks for a modern extension. Only the linked Lean results carry kernel verification. No attribution of the inverse design to Maxwell or claim of priority is intended.

### Saved numerical output

The 13 December 2026 replay used Python 3.12.16 and the five exact versions in
[requirements.txt](requirements.txt). It reproduced the three tables and the
exact example. The [rational brackets](logs/maxwell.log) and
[solver diagnostics](logs/profile.log) are copies of the corresponding
standard output files. Compare a fresh run from this directory with

    cmp my-run/maxwell.txt logs/maxwell.log
    cmp my-run/profile.txt logs/profile.log

These are local Python checks, independent of the Lean CI run.
