# Finite-scale charge calibration on the original overlap torus

[Claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8232509990) and [scope confirmation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8232665933) in #1686,
group 4, task `overlap-adjoint-20261205`, [U1.U05](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/mass_gap_h1_u1_progress_20261228/SCORE.md#L76).
Human operator `chidafenxiaogui-alt`, research, Lean and author checks
with OpenAI Codex (GPT-6), 30–31 December 2026 UTC.
The original proof notes are pinned at [dcfd5ecebb8be62e4e0338986f94481a060ea11c](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/dcfd5ecebb8be62e4e0338986f94481a060ea11c).
The [open question](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/54b281ad0786a17e715625423fbc78caedd06356/n1/research/lattice_gap_dag_20261229/WANTED.md#L445-L461) and the
[import list](UPSTREAM.tsv) use [54b281ad0786a17e715625423fbc78caedd06356](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/54b281ad0786a17e715625423fbc78caedd06356).
The one changed file in this list since the claim is `LatticeDag.FieldNodes`
(comments). See [replay](replay.md) for the separate historical dependency.

## What this supplies

The issue in [Vacuum energy, Lemma 6(b)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L577-L616) is to get a
**lower** bound on the action coefficient $a$ at the *same* level at which
a finite set of current products is close to the free theory. Taking an
iterated limit for each box does not give the cost of that level.

1. [Free tests](free.md). Two separated smearings suffice. We compute a
   nonzero divergence against the opposite time current and a nonzero
   differentiated scalar pair, with explicit lower bounds for positive
   smearings. The original matrix `chargeSpin` fixes the signs.
2. [One-scale proof and selection](calibration.md).
   Under the two Ward readings and the stated word errors we get
   $|\sigma_q|\ge 1/2$ and $c_0 s_q/2\le a\le 3c_0 s_q/2$.
   With the physical free normalization this is $8s_q\le a\le24s_q$.
   There is an explicit admissible error, no phase limit and no hypothesis
   $a>0$. The bound survives noncommuting transport. A single level works
   for every experiment with the given cell data and weight.
3. [Bare derivative, stress and deficit](energy.md).
   On the actual finite AP and magnetically twisted periodic ensembles,
   differentiation in the bare parameter gives a plaquette insertion
   identity. Under explicit microscopic stress and contact limits it
   gives $e=-m/a$. We account for the different volumes in the notes
   and the DAG, even when the typed deficit is negative.

The last theorem has the exact conclusion
[`LatticeDag.Energy.EnergyGrowth S`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean#L74-L96).
It requires $n_0>0$, `PartitionBound S` (even a real AP upper bound
suffices), `CouplingRate S` and [`SmallCells S n₀ M ν`](ChargeCalibration/Source.lean).
These must concern **one** disk, including its original choice of vacuum
scalar. The last input quantifies over positive vacuum and ratio limits.
It has no energy argument, assumes no action lower bound and does not
take the identity $e=-m/a$ as a premise.

| Entry point | Declaration |
|---|---|
| Free constants and thresholds | [`physical_calibration`](ChargeCalibration/FreeInput.lean), [`action_error`](ChargeCalibration/Calibration.lean) |
| All experiments at one level | [`finite_scale`](ChargeCalibration/FiniteScale.lean), [`cell_bound`](ChargeCalibration/Adaptive.lean) |
| The two actual lattice integrals | [`finite_energy`](ChargeCalibration/LatticeEnergy.lean), [`measure_both`](ChargeCalibration/Measurements.lean) |
| Limits on a common refinement | [`energy_eq`](ChargeCalibration/Realization.lean), [`growth_of_upper` and `energyGrowth`](ChargeCalibration/Growth.lean) |
| Reproduction and individual theorem names | [Author receipt](replay.md), [Lean checker](verify.py), [optional free checks](check_free.py) |

## Scope for independent review

The kernel proofs start at the displayed finite Wick contractions, numerical
Ward readings and bounds, and at the actual definitions of the two
finite integrals. The continuum derivation of the Wick sums, construction
of separated profiles and their interpretation as readings are written
arguments. The free flux identity is imported explicitly in [free.md](free.md).

The outstanding task is to supply the same interacting current, raw words,
small-cell bounds (19) and (20), Ward identities, trace coefficients and
stress limits uniformly along the indicated histories. The numerical
structures in [`Experiment`](ChargeCalibration/Cell.lean) and
[`Cover`](ChargeCalibration/Contact.lean) do not identify physical fields
by themselves. The concrete lattice remainder tests still need estimates.
This supplies a reduction and finite identities. The DAG leaf, the
physical construction and all grades remain open as before.

Please check in particular the two conjugate current coefficients, the
two powers of inverse mesh on the left, and the order of the quantifiers
in `SmallCells`. Independent review is requested on the exact PR head.
