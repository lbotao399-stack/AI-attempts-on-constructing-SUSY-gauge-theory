# Actual regular linked local Wilson-heat excitation tensors

Native local Lean4.32 supplier under Yunbo Sun (Renko6626), Issue
#1655 / owner PR #1639, actual Step18 heat auxiliary route. Complements
the preceding raw whole-ket Hilbert norm obstruction: **the genuine
fixed-regular-gauge matrix endpoints DO have a volume-independent
weighted ℓ¹ locality and heat-time damping bound**. This is one
actual finite source theorem, not a whole marked RG, mass fit or
continuum comparison; no remote, Codex, ledger, G or score.

## Input and non-duplication

Main e6fcc9447fba0cee857f2867d992d46d0c959f77, actual
Heat sections 1–3 `overlap_gram_heat_dec25.md` blob
811a954fedcb13e86aaf8f6061994c41a71e7e8d. Its D_u is the exact
two projected matrices of T_u=e^{-2u|H|}, with constant physical
quaternionic pairing, creation Q=1−Π and removal Π. In Heat §2
the existing prose proof uses holomorphic connected root/hit matrix
sums, block extensions, and first six derivatives. Here we prove only
the regular fixed-gauge **matrix entry/row/column** part with actual
H, projection, T and pairing on the actual doubled fine source. The
transport/volume proof uses a different elementary weighted-row
interpolation than the Cauchy grouping in Heat §2; does not duplicate
its analytic extension or full root norm.

Owner b7035a5e2169aeff0c66d78e148f1031c4b34e64, Paper.Step02,
Symmetry, Functional, Haar exact byte identity. Previous validated
owner cache header-only Pfaffian and Target doc-comment deltas in
prior packets. Actual donor source pin
986dd35e0c0c930b90b0cd5886fb066ff7126be0, repo
yang-mills-group/OpenAI-chiral-20261115:
- `YM/CF/Lattice/Local.lean` 26fdb72e7f23ce04b9faf07b8f989fa47b42e131:
  Hlocal radius 1; bound from projector-tail and actual admitted band.
- `YM/CF/Operator/Series.lean` 1b15fc0b5224a50fdef22230ab250d9506651ff4:
  actual Safe, rho=511/512, polarity_spectral.
- `YM/CF/Operator/Spectral.lean` 6efebfffbea3599ef44b41a85ee0adb750157b4a:
  exact unitary spectral decomposition and twist norm.
- `YM/Lattice/Site.lean` 8f1fbf59a4036a3796f600b3023f8a3c27f0d6b0:
  periodic max-coordinate distance, lift, triangle.
- `YM/Push/FREE_RESOLVENT/Torus.lean`
  ce813b4e87424706a1226166514ea8fc3f01b2eb: prior donor
  volume-price context, not cached olean, not imported/rebuilt.
All these and donor Frame/Blocks source byte identity checked.
Only a small new actual ball-counting lemma and complex matrix
weighted row calculus needed; no giant donor build. Existing
prior heat and actual native kernel/occupied locks verified.
Lean 4.32.0, exact cached Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.
No donor source copied in package.

## Formal results and explicit constants

All exact new declarations `Step18Aux.LocalHeat`, with actual
Paper.Component N = periodic n^4 sites × 4 spin × 3 color,
Paper.distance = donor max-coordinate torus separation. Damping
on owner exact all-AP coarse H and source literal link `fermionLinks`.

1. **ActualHeatVolume**: true periodic shortest distance and exact
   injection of a radius-r component ball into a four-coordinate
   integer box [-r,r] with 12 spin/color labels. Consequently
   #ball≤12(2r+1)^4 for every positive n, including torus wrap and
   saturated boxes. Define
   C_vol(s)=Σ_{k≥0}12(2k+1)^4 exp(−sk) <∞ for s>0.
   `uniform_torus_volume` proves Σ_q exp(−s d(p,q))≤C_vol(s),
   uniform n,p, no guessed lattice count.

2. **WeightedHeatRows**: actual weighted ℓ1 row cost
   row_s(A,p)=Σ_q exp(s d(p,q))‖A_pq‖. From exact distance
   triangle, weighted product rows multiply (not a factor of total
   dimension); finite sums, power series and closure under the
   original finite matrix norm convergence. `row_exp` proves
   row_s(exp A,p)≤exp M if max row_s(A)≤M, s,M≥0.
   `row_entry` and actual volume lemma convert entry decay and
   rows both ways with rate reserve.

3. **ActualRegularHeatRows**: write rho=511/512 (owner Safe),
   b=−log(rho)/2>0, σ=b/2>0.
   Owner Hlocal and Step02 ‖H‖≤13 prove H row_σ bounded by
   HCost=12*(2*1+1)^4*13 exp(σ).
   For Π exact owner spectral projector, `Pi_point_decay` gives
   ‖Π_pq‖≤256 exp(3b) exp(−b d(p,q)): actual projector tail
   256 rho^{floor(d/2)−1} for d≥2, actual norm≤1 otherwise.
   P=PiCost=256 exp(3b) C_vol(σ); Q's row ≤1+P.
   A=AbsCost=HCost (2P+1) bounds |H|'s weighted row, since
   |H|=H polarity H=H(2Π−1) with actual admitted spectral data.
   All constants volume/field independent (very conservative).

4. **ActualHeatDamping**: actual spectral functional calculus,
   abs H literal absolute eigenvalues; T_u exact matrix exponential,
   projected ΠT_u and QT_u. Owner gap |λ|≥1/2 conservative gives
   each one's operator norm≤exp(−u), hence entries ≤exp(−u);
   actual matrix exp weighted row ≤exp(2u A).
   Both projected matrices' row≤(1+P) exp(2u A); all three
   self-adjoint (same spectral frame).
   `actual_damping_spectral_bound` is a genuine regular-field
   spectral estimate, not a heat trace or raw ket normalization.

5. **ActualHeatLocalSuppression**: choose
   dampRate = σ/(4A+2)>0,
   localRate = dampRate/2>0,
   C_local = (1+P) C_vol(localRate).
   Combining two entry bounds by splitting at
   σ d=(2A+1)u, the key pointwise theorem gives each of T, ΠT, QT
   norm ≤(1+P) exp(−u/2) exp(−dampRate*d).
   On nearer entries use spectral bound; farther entries absorb
   weighted exponential growth. No unjustified operator-norm
   interpolation or retained unreduced spatial rate.
   `actual_damping_weighted_rows` and
   `actual_damping_weighted_columns` prove both absolute sums
   with weight exp(localRate*d) ≤ C_local exp(−u/2),
   uniformly over n, p, regular fields and u≥0.

6. **ActualHeatExcitationTensors**: physical J=Paper.onSpin realForm
   (constant skew spin pairing), row and column cost ≤12 at any
   rate by actual same-site support and size bound. For literal
   cre=QT_u J and rem=(ΠT_u J)^* (reverse adjoint order),
   both row and column costs ≤12 C_local exp(−u/2).
   Derive actual projector quaternionic intertwining ΠJ=J Π̄,
   same for Q; exact both-leg identity cre Q̄=cre and its
   positive-pair adjoint removal counterpart. No incorrect
   transpose, no opposite independent color frame, no replacement
   of removal by forward creation. The projected tensors are the
   precise local coefficient matrices of Heat §1 D_u.

7. **ActualFineHeatLocalReceiver**: exact native Hlinked and
   previously proved owner reindex, native abs H, native T_u,
   native creator/remover mapped through same reindexOp into
   actual physical coarse component slots on literal doubled
   fine field U. Native sign and occupied projector, J and
   exponential all mechanically equal. Under actual `IsCutoff c`
   and wilsonWeight(β,c,U) ≠0, regularity from owner's wilsonFamily
   (no separate input gauge law); `actual_fine_heat_tensor_locality`
   supplies uniform actual weighted row/column bound on those
   exact linked D_u tensor matrices. No period onset or additional
   coefficient fit presumed.

## Scope (important)

These are matrix-value bounds on each **regular** admitted gauge
fiber, in actual coarse lattice units. This does not mechanically
prove the actual connected root/hit summation over paths with
nonregular extension and parameter-derivative moments through six
orders in Heat §2. Nor does it prove selection of a common
repair/flag history, locality of differentiating an arbitrarily
chosen eigenbasis, analytic jet extension or a fitted comparison
mass trajectory. The proof uses functional calculus plus existing
finite range and projector locality, not derivatives of eigenvectors.
No implicit bound on fields outside the admitted support. Actual
scalar compensation, marked insertions, common normalized same-law
comparison and Step18 finite physical auxiliary operator assembly
remain separate. The preceding whole raw Hilbert ket obstruction
and current uniform endpoint row result are entirely compatible:
the latter does not count all complete occupation patterns at once.

## Reproduction

7 new modules, 43 named axioms audits, all standard-only or
axiom-free. Lean 4.32, cached exact owner/donor declarations,
fresh strict trust=0, warnings as errors and j1 replay; source
and dependency provenance verified. Disk guard >850,000 KiB.
check_local_heat.py independently tests exact torus-ball cardinal
arithmetic, weighted row multiplication and scalar interpolation
(powers of 2, rational cases), plus nonreal quaternionic J pairing
and removal order on exact small matrices. 20 ball counts, 320
weighted product bounds, 5,400 interpolation checks, eight
killed mutations. These are actual arithmetic diagnostics, not
a numerical substitute for the all-n regular spectral theorem.
