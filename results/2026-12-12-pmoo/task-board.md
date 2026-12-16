# Task board (head b2c95854 → openmath/maxwell-pmoo)

Base: `b2c95854c48150ab993c1739886475ce7bb12ab8` (branch `codex/maxwell-absorption-20261212`),
local work branch `openmath/maxwell-pmoo`. `main` stays at `36251da8b4128b1e7af03f3684a8289b25c783e6`.

| # | Lane | Assignee | File(s) | Prerequisite | Head | Status | Next action |
|---|---|---|---|---|---|---|---|
| A | Truncated kernel integrability | swarm `smxk8rbg0` m3/m6/m7/m8 | `.ultramath/smxk8rbg0/m8/Solenoidal.lean` | base | b2c95854 | PROVED (`truncatedKernelIntegrable`) | integrated: `Maxwell/Treatise/NewtonianPotentialKernel.lean` |
| B | Solenoidality + C² regularity | swarm `smxk8rbg0` m5/m7/m8 | same | A | b2c95854 | PROVED (`newtonianPotentialIsSolenoidal`, `contDiff_two_newtonPotential`) | integrated |
| C | Diagonal Poisson identity `∇²P = 4πC` | swarm `smxk8rbg0` (d4, d6, d9, several re-attempts) | none complete | A, B | b2c95854 | OPEN | next run: excised-cube flux `6∫∫(1+u²+v²)^{-3/2}=4π` or heat-mollifier limit (m4 partial: `HeatNewton.lean` identity `maxwellNabla2_truncatedNewtonHeat`) |
| D | Art. 617 / 616 targets | coordinator | `Maxwell/Treatise/NewtonianPotentialKernel.lean` | C | openmath/maxwell-pmoo | CONDITIONAL on C; reduced to the single identity by `newtonianPotentialSolvesPoisson_of_poisson_identity`, `art617_existence_of_poisson_identity` | close C |
| E | Art. 329 unique recovery maximum | swarm `smxk8ujpg` m3/m4/m5 | `.ultramath/smxk8ujpg/m3/ExponentialRecovery.lean` etc. | base | b2c95854 | PROVED (`art329_unique_recovery_maximum`) | integrated: `Maxwell/Treatise/ExponentialRecovery.lean` |
| F | Exponential-sum zero count | swarm `smxk8ujpg` m2/m3/m4/m1 | same | base | b2c95854 | PROVED (`card_zeros_expSum_succ`, `expSum_zero_subsingleton`, `expSum_fin_zero_subsingleton`) | integrated |
| G | Reading: 1881 II pp. 237–238 and 1873 errata | coordinator | `results/2026-12-12-pmoo/reading-findings-1881-1873.md` | scans | — | DONE for Arts. 616–617; 1881 errata not yet checked | continue with 1881 errata leaves |
| H | Coverage ledger | coordinator | `docs/reading/coverage.py`, `coverage.csv`, `scan_meta.json` | Archive metadata | — | DONE (14 scans; 18 page-image links checked) | page-level reading still outstanding |
| I | Art. 626/627–635 energy, Art. 634 weak pairing, Art. 331–332/659/802–805, Arts. 377/644, §82 gravity | not started this run | — | — | — | UNREAD / OPEN | next run after C |
| J | Independent review | coordinator | this directory | integrated head | openmath/maxwell-pmoo | DONE for the 39 new declarations (see `README.md`) | push topic branch for review |
