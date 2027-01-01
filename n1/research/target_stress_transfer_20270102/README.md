# From compact commutators to the stress estimates

This packet proves the low resolution and both orders of large energy transfer used in [the single insertion argument, §2](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md#2-a-single-field-between-two-long-heat-factors). It supplies the two operator inputs of [TargetStressDecay.original](../target_stress_decay_20270101/TargetStressDecay/Final.lean) on the original finite family of point forms. It concerns the construction steps E15.2 and E16.2.

Write $P_E$ for the closed $[0,E]$ spectral band, $B(E)$ for the maximum norm of the point insertions compressed to that band, and $D(r)$ for the maximum norm between two heat factors of time $r$. The two [final theorems](TargetStressTransfer/Final.lean) give

$$
 B(E)=O(E^{5+M})\quad(E\downarrow0),\qquad
 D(r)=O(r^{-5-M})\quad(r\to\infty)
$$

for every natural $M$. No positive spectral threshold is assumed.

## Inputs at the field level

Use one positive-energy representation, one heat family and corresponding fields satisfying [the original boundedness, smearing and point form conditions](../target_reconstruction_20261230/donors/Recon/Stmt/Fields.lean). Fix a finite nonempty index set. The scaled charge $K_{\mu,R}$ is a sum of these fields smeared with $f_{\mu j}(x/R)$. Its action in [OnTests](TargetStressTransfer/Fixed.lean) is
$$
 [K_{\mu,R},\phi_i(g)]v=z_{i\mu}\,\phi_i(\partial_\mu g)v,\qquad |z_{i\mu}|=1 .
$$
The phase is fixed before the compactly supported Schwartz test $g$. The equality holds on the common smooth domain for all sufficiently large real $R$. The threshold can depend on $g$. The proof makes it uniform on every fixed compact support, then uses the result on a concentrating family. This does not require an extra hypothesis of linearity or continuity in the test.

* [from_fields](TargetStressTransfer/Final.lean) uses $B(E)=o(E^5)$ and the [averaged low reading](TargetStressTransfer/Low.lean) at a fixed complex Schwartz profile $h$ of integral one. Its bound is $A E^{7/2}t^{3/2}$ for $0<t\le E\le e$.
* [from_diagonals](TargetStressTransfer/Final.lean) uses only [diagonal matrix elements](TargetStressTransfer/MatrixTest.lean) for that low reading and $o(r^{-5})$ for the long heat reading. Each is a uniform bound times the squared norm of the vector. Neither operator has to be self-adjoint. Pointwise convergence on each fixed vector would change the hypothesis.

The [proof guide](PROOF.md) identifies where to supply the physical fields. In particular this packet does not verify the local action for the interacting family, the initial soft estimates of (1), or the sector construction and its common normalization. The estimates here say nothing by themselves about existence of a theory or an isolated mass shell. No score change is requested.

## Verification

The [joint import](CheckStressTransfer.lean) contains 148 explicit queries. All 36 proof files and the joint file passed two strict Lean 4.32.0 builds and a fresh kernel replay. [Receipt and reproduction](RECEIPT.md) · [declaration list](declarations.tsv) · [source pins](upstream.tsv).
