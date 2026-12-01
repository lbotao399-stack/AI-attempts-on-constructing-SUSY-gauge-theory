# Scope and reproducibility record

Baseline: main 1393f147044ca7e3357b55e805cbdd4beca172c6, verified against the live repository on 28 November 2026. Task: Issue 72, Wilson–Majorana B08/C14/C15. Human operator: the requesting user. Each author and reviewer below is a separately tasked OpenAI Codex agent. This is internal AI review.

| Result | Author | Independent checks |
|---|---|---|
| Exact compact Schur condition and source shear | Root agent | C14 agent checked charge congruence, source metric and inverse estimate, and identified the needed gamma-five reality step. C15 agent independently checked the orientation and row metric. |
| Actual first-block Pfaffian factorization and local source metric | Root agent | Direct block elimination against the repository's exact quadratic source map. The metric retains both the pinned covariance and the pulled-back coarse covariance. |
| Thermal Schur coefficient and Gaussian concentration | C14 agent | C15 agent rederived the Clifford contraction, color coefficient, transverse cancellation, scalar tadpole and fluctuation scales. Root agent checked the Fourier normalization, including the thermal seam. |
| Exact nonlinear Gaussian source theorem | C14 agent | Root agent checked the high form comparison, Hermitian inverse remainder, Gaussian first-order and source-row shears, and the polynomial versus logarithmic domain distinction. |
| First-block compact scalar mass root | B08 agent | Root agent checked the conditional integration of the quadratic coefficient, two triangular Haar sweeps, curvature-weighted Taylor bound, exact sea covariance and scale of the second-moment bound. |
| First-block forest gap and connected-source obstruction | C15 agent | Root agent checked the tree recursion and rank-one interlacing, localization to the cover, angle coefficient and auxiliary-law quartic cumulant, and reproduced the certificate. |

The root agent also checked the grouped bare-history argument, which applies the exact normalized tree transports, a local Neumann gap and a flat thermal holonomy example. The same agent replayed its exact cyclotomic cancellation at depths two through ten.

There is no proposed change to the frozen criteria. The Gaussian proofs preserve the actual Wilson operator but use a Gaussian reference probability. The auxiliary two-background law uses actual compact links and the actual pinned kernel but is a different probability from the conditional Wilson law. The mass zero uses the full compact retained body at one step, with a projected scalar rather than the physical temporal Ward condition. These distinctions are needed for the remaining estimates in the main note.

## Replay

The following scripts were executed from this directory with Python 3.11.6, NumPy 2.1.3 and SciPy 1.15.2.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -I -B verify_signed_schur.py
OPENBLAS_NUM_THREADS=1 python3 -I -B verify_thermal_schur_mass.py
OPENBLAS_NUM_THREADS=1 python3 -I -B verify_b08_compact_root.py
OPENBLAS_NUM_THREADS=1 python3 -I -B verify_c15_forest.py
python3 -I -B verify_grouped_pin.py
~~~

- The compact Schur fixture evaluates 20,736 momentum blocks, with eight retained modes. It checks high-reweighted inversion, the full Schur inverse and the maximum original-coordinate row metric.
- The Gaussian replay gives rational bounds on the mixing and mass coefficients. It also checks the quadratic coefficient against two-sided step differences of exact thermal Wilson matrices with noncommuting colors, and checks even-lattice Nyquist transversality.
- The compact root replay checks 32 exact quaternion coordinate reconstructions and the thermal \(3^3\times6\) mass and first-derivative fixtures, including a complete gauge transformation.
- The forest replay uses exact fractions on 27 pivots and checks the connected-source angle coefficient at thermal sides 3, 6, 9, 12 and 18.

On the exact input snapshot, the unchanged milestone and coordination checkers passed. The milestone checker reported 75 criteria and Wilson 40/100. The finite replays check their stated outputs. The volume-uniform and joint-limit claims follow from the written proofs. Lean certification remains open.
