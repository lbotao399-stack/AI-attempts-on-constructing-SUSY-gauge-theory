# Recovering scalar and vector covariance

Throughout, the theory is the one reconstructed at the given selection. All equations are equations of labels, so matching only one expectation value would be insufficient. The goal is [the original half multiplet](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/Half.lean) with the two representation laws restored. See [the reduced statement](MassScalar/Reduced.lean) and [the proof joining the steps](MassScalar/Restore.lean).

## 1. The positive mass label

Use the ordered mass form \(D=C(1+\Gamma)/2\). Its nonzero block is
\(\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)\). For \(\rho\ne\sigma\) put \(G=\gamma_\sigma\gamma_\rho\). The finite [Clifford calculation](MassScalar/Clifford.lean) proves \(G^tD=-DG\) over the Gaussian integers before extending scalars. Since \(G^2=-1\), the [rotation](MassScalar/Rotation.lean) \(S=(1-G)/\sqrt{2}\) satisfies
\[
 S^tDS=\tfrac12(D-DG-G^tD+G^tDG)=D .
\]
The transpose is bilinear. For a fixed colour, expand both rotated gluinos and collect the coefficient of each **ordered** pair of slots. [Tensor](MassScalar/Tensor.lean) obtains precisely the congruence above without interchanging any two gluinos. Summing the three colours and keeping the exterior factor \(1/2\) proves invariance of `plusRaw`. [Positive](MassScalar/Positive.lean) passes through the classical quotient with the normalization already allowed by `PlusName`. In particular the proof does not solve for the normalization by dividing a correlation.

The [read map](MassScalar/Fixed.lean) intertwines each specified lift. Dimension six in doubled units embeds into level seven. In this filtered piece, the free frame weight theorem gives invariance under both complex diagonal tori from invariance under the \(32\) and \(10\) lifts. With the \(30\) lift the stabilizer is the full group by [three_lifts](MassScalar/Weights.lean). This step needs the weight bound. Fixing a finite lattice group alone would not justify a continuous symmetry.

## 2. Obtaining the algebra before the vector law

* An odd raw word of weight at most six has weight at most five. In the label quotient level five vanishes. Thus every level-six label is even. Apply parity of the read map to the named mass and current entries. [Reduced](MassScalar/Reduced.lean) does this without using the central element of an assumed vector representation.
* The retained \(\delta R\) formula bounds the current dimension. The existing quarter-current data and short-distance frame give current spin. [Reflected](MassScalar/Reflected.lean) derives the reflected equations with the actual phase in the adjoint relation. [Numbers](MassScalar/Numbers.lean) applies `Supplied.numbers` to get the variations on the selected theory. The original existential witnesses \(a,r\) are kept for the final reconstruction. We need neither their uniqueness nor division by \(r\).
* [Early](MassScalar/Early.lean) obtains the mixed algebra from the stress Ward identity and variations, and implements the charges. [ChargeSquare](../overlap_charge_square_20261231/) gives the vanishing of \(\delta_0^2\) on **every** label. For a row \(x\) of a determinant-one matrix, apply this identity to the inverse-rotated input and rotate the output. The result is \(\sum_{i,j}x_i x_j\delta_i\delta_j V=0\). Testing the coordinate rows and their sum gives all unbarred relations, and reflection gives the barred ones. [Polarize](MassScalar/Polarize.lean) works even at a label whose transformation is unknown. The charge scale is positive by the original action and frame argument.

## 3. A decomposition without assuming covariance of the axial current

Use the [local Ward argument](MassScalar/Local.lean) on the odd current and split the other label as \(V+\mathrm{par}(V)\) and \(V-\mathrm{par}(V)\). Even locality and odd locality imply vanishing of the graded bracket on the separated part of the profile. The sum of the two current variations cancels \(C_1\). Its improvement term is proportional to \(C_3^{0\nu}\). The repeated time component vanishes and the remaining derivatives can be transferred to the spatial edge of the profile. The original inequality \(2\rho+\tau<r\) separates this edge from the test. [Improve](MassScalar/Improve.lean) therefore needs only even parity of each \(R_\mu\).

[Translate](MassScalar/Translate.lean) matches the resulting commutator with the mixed charge relation and cancels the positive scale. This gives `StressCharge` for the original profiles. The sector disintegration theorem now applies to the fields, spacetime action and charges. This is the point at which a sector becomes available. We do not start from a constructed SYM model or its gap.

## 4. The defect and the possible constant term

Write \(J_{jk;i}\) for the bispinor on the spacetime index of \(J_{\mu i}\). The trace identity and the variation of \(R\) give
\[
  \delta_iR_{jk}
  =J_{jk;i}-\tfrac23(J_{jk;i}-J_{ik;j})
  =\tfrac13J_{jk;i}+\tfrac23J_{ik;j}.
\]
Both terms have the same tensor transformation. For \(A,B\in \mathrm{SL}_2\) define
\[
  v_{jk}=\mathrm{rot}(A,B)R_{jk}
     -\sum_{b,c}(A^{-1})_{jb}(B^{-1})_{kc}R_{bc}.
\]
[Trace](MassScalar/Trace.lean) transports the preceding equation. Cancellation of the invertible spin matrix in [Defect](MassScalar/Defect.lean) gives \(\delta_i v_{jk}=0\). The adjoint interchanges \(j,k\) and the conjugate group factors. The parity-compatible adjoint formula for the variations gives the barred vanishing as well. The [mixed algebra](MassScalar/Derivative.lean) and the positive charge scale force all four label derivatives of \(v_{jk}\) to vanish.

Derivative vanishing alone allows a field that depends only on the integral of the test. To exclude it, choose **one** sector where the operator statements and the free limit at every level hold together. Let \(K\) be the subspace of original labels whose fields in that sector vanish on all tests of integral zero. It contains the original null space \(N\). For each finite level \(D_n\) the sector free-limit probes are all of integral zero, so the limiting rank comparison applies with this larger kernel. It gives
\[
  \dim(K\cap D_n)\le \dim(N_{\rm free}\cap D_n)\le \dim(N\cap D_n).
\]
The second comparison is the field-equation bound from the frame and vanishing vacuum energy. The inclusion in the other direction gives equality of the subspaces. Every label belongs to some finite level. By [Static](MassScalar/Static.lean), derivative vanishing puts any preimage of \(v_{jk}\) in \(K\), hence in \(N\). The defect is zero on the selected theory. No scalar offset, axial naming hypothesis or uniform bound over sectors is needed.

## 5. Placement in the construction

[Ordinary](MassScalar/Ordinary.lean) builds the comparisons and the reconstruction with the previous hypotheses. [Programme](MassScalar/Programme.lean) supplies all inputs above from the same geometry and theory tuple, inserts the recovered `HalfMultiplet` into `ChargedWave.finish` and keeps all magnetic tests. The exact-zero specialization supplies its original mass and contact clauses through `ReducedZero.on_zero`. The auxiliary decomposition and the flux estimate are therefore used before any appeal to `LatticeGap.Existence` as a conclusion. The [audit](Audit.lean.in) compares the four retained projection types, the selection and coefficient binders, and the signatures of all consumers.
