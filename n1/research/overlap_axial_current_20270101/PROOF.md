# A common coefficient for the first current variation

All indices below run over \(0,1\) except the vector indices \(\mu,\nu\). Work at one selection of vanishing energy. In the notation of [the original local conditions](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/Half.lean), we prove
\[
 q_i X_{jk}=J_{jki}-\frac{4r}{3}\epsilon_{ij}\lambda_k,\qquad
 X_{jk}=\sum_\mu t^\mu_{jk}R_\mu,\qquad \lambda_k=b_k\bar\phi .
\]
Here \(q_i=\delta_i,\ b_k=\bar\delta_k\). The last index on \(J\) and on its reflected partner \(\bar J\) denotes the current component. Their first two indices encode the vector by the same matrices \(t^\mu\). We use \(\epsilon_{01}=1\). The field \(\bar\phi\) is the named mirror and a nonzero scalar relating it to the adjoint is allowed.

## 1. Data and order

The assertion in [Restore](AxialCurrent/Restore.lean) assumes only the following local equations on the labels, with the same real \(a\) in all components.
\[
 b_i\phi=0,\qquad
 b_l J_{\mu i}=a\sum_\nu t^\nu_{il}
     (\Theta_{\mu\nu}+\tfrac12 C_{1,\mu\nu}+\tfrac14 C_{3,\mu\nu}).
\]
The usual field, Ward, name, rotation and short-distance hypotheses of this route are essential. Require \(J_{\mu i}\in T.\mathrm{dim}\,7\) in the doubled filtration. [Columns](AxialCurrent/Columns.lean) verifies this from the original \(S,T\) columns via [current_dim](../overlap_lattice_symmetries_20261231/LatticeSymm/Names.lean) and the definition of the built filtration. Only the relative label and coefficient identifications matter here. No nonzero free overlap of the chosen linear combination is assumed.

At that level the quarter-turn argument gives the current spin law and the Ward identities then give charge covariance. [Before](AxialCurrent/Before.lean) applies [WardLabels.mixed](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/WardAlgebra.lean) to the second displayed equation and the Ward and stress tests. This gives
\[
 M_{il}:=q_i b_l+b_lq_i=a\,\partial_{il}.
\]
Use [TraceSpin.implement_at](../overlap_trace_spin_20270101/TraceSpin/Witness.lean) to implement the charges with the original charge choice. Use the representation isomorphisms alone in the [charge square](../overlap_charge_square_20261231/) via [Early](AxialCurrent/Early.lean), then polarize and reflect as in [#2718](../overlap_mass_scalar_20270101/). In particular \(q_iq_j+q_jq_i=0\). This entire step can set the two unused numerical coefficients to zero. It does not require a choice that supplies full current variations. No convergence of variations, size or shell estimate enters the square. The subsequent nonvanishing argument uses more of the frame. Positivity of \(a\) follows by [scale_pos](AxialCurrent/Active.lean). If \(a\le0\), both charges act trivially on the labels by [variations_zero](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/Scale.lean), contradicting [chargesAct](../lattice_gap_open_20261230/LatticeOpen/Act.lean) from the same frame.

## 2. Transport before axial covariance

[Mirror](AxialCurrent/Mirror.lean) reflects the dotted equation. The reflected right hand side has the opposite sign on \(C_1\) and the same sign on the other two terms. Subtraction cancels the stress and \(C_3\) even without symmetry of the stress. Put
\[
 N_{jikl}=b_l J_{jki}-q_i\bar J_{jkl},\quad
 A_{jikl}=M_{il}X_{jk},\quad C=\sum_\mu \partial_\mu R_\mu .
\]
The index order is that of [Data](AxialCurrent/Data.lean). From \(C_{1,\mu\nu}=\partial_\nu R_\mu-\delta_{\mu\nu}C\) and
\(\sum_\mu t^\mu_{jk}t^\mu_{il}=2\epsilon_{ji}\epsilon_{kl}\), [Difference](AxialCurrent/Difference.lean) gives
\[
 N_{jikl}=A_{jikl}-2\epsilon_{ji}\epsilon_{kl}\,aC.
\]
Write \(\tau A=A_{0101}-A_{1001}-A_{0110}+A_{1010}\). [Contract](AxialCurrent/Contract.lean) checks the inverse matrix identity, so \(\tau A=2aC,\ \tau N=-6aC\), and
\[
 A_{jikl}=N_{jikl}-\tfrac13\epsilon_{ji}\epsilon_{kl}\,\tau N .
\]
Thus the double trace determines the correction even before dividing by any coefficient.

By the spin laws, \(N\) transforms by the two inverse undotted matrices and the two inverse dotted matrices. The two alternating contractions and the insertion intertwine these actions by determinant one. Consequently \(A\) transforms by the same four matrices. See [Tensor](AxialCurrent/Tensor.lean), [Transport](AxialCurrent/Transport.lean) and [Mixed](AxialCurrent/Mixed.lean). Cancelling the two matrices acting on the charge indices proves \(M_{il}W=0\) for every \(i,l\), where \(W\) is the difference between the rotation of \(X_{jk}\) and its prescribed vector transform.

The weaker consequence \(q_iW=0\) suffices. Indeed all rotations of \(W\) are again in the joint mixed kernel. Apply the corresponding diagonal mixed relation to the vacuum with any test. The adjoint sign turns it into a vanishing sum of two squared norms. The vacuum tests of all rotated \(q_iW\) vanish by charge covariance, so the [orbit separation theorem](../overlap_trace_spin_20270101/TraceSpin/Separation.lean) gives the label equality. This is [Project](AxialCurrent/Project.lean). Hence the new error
\[
 D_{jki}=q_i X_{jk}-J_{jki}
\]
has the same spin law as \(J\), as shown in [Spin](AxialCurrent/Spin.lean). No assertion that \(W\) itself is zero was used.

## 3. A highest component vanishes

Fix \(k\). Put \(u=(x,y)\), \(q(u)=xq_0+yq_1\), \(b(\bar u)=\bar x b_0+\bar y b_1\) and \(D(u)=\sum_{j,i}u_j u_i D_{jki}\). The identity for \(N\) gives
\[
 b_lD_{jki}=-q_i(b_l X_{jk}+\bar J_{jkl})+2\epsilon_{ji}\epsilon_{kl}\,aC .
\]
Symmetric contraction in \(j,i\) kills the last term. The square of \(q(u)\) vanishes, so \(q(u)b(\bar u)D(u)=0\). For \(S_f(V)=\mathrm{field}(V,f)\Omega\), [Pencil](AxialCurrent/Pencil.lean) computes
\[
 \langle S_f(W), S_f(b(\bar u)V)\rangle
   =-\langle S_f(q(u)W),S_f(V)\rangle .
\]
Taking \(W=b(\bar u)D(u)\) and \(V=D(u)\) gives \(S_f(b(\bar u)D(u))=0\). Evaluating at \((1,0),(0,1),(1,\pm1),(1,\pm i)\) separates all six coefficients of this vector-valued identity. [Polarize](AxialCurrent/Polarize.lean) retains the conjugation on \(u\) in the dotted factor. The two real shears alone would not separate these coefficients.

The spin law now gives vanishing vacuum tests for every rotation of \(b_1D_{111}\). Apply orbit separation again to get \(b_1D_{111}=0\), as in [Top](AxialCurrent/Top.lean). The label \(D_{111}\) has doubled level at most seven and weights \((2,1)\). The [free table](AxialCurrent/Weight.lean) gives at most one direction there, the colour contraction of the dotted gluino and the undotted field strength. Its \(b_1\) image has an even term detected with value one by the two equal evaluation probes of [Detector](AxialCurrent/Detector.lean). The two odd factors are invisible to that probe. Were \(D_{111}\ne0\), its normalized subsequence in the short-distance frame would have a nonzero limit of these weights annihilated by the free dotted variation. [WeightZero](AxialCurrent/WeightZero.lean) excludes this using convergence of the variation on that same subsequence.

Apply Weyl rotations in both factors and a unipotent shear in the first to the equality \(D_{111}=0\). [Alternating](AxialCurrent/Alternating.lean) gives
\[
 D_{jki}=\epsilon_{ij}Y_k,\qquad Y_k=D_{1k0}.
\]
The remaining pair \(Y\) is a dotted spinor at level seven.

## 4. Nonvanishing of the physical doublet

The [mass scalar theorem](../overlap_mass_scalar_20270101/MassScalar/Fixed.lean) uses only the name, the quarter turns and the frame. Its reflected form makes \(\lambda\) a dotted spinor. If \(\lambda_1=0\), Weyl rotation kills both components. By chirality and the reflected variation rule, both the undotted and dotted variations then annihilate each of \(\phi,\bar\phi\). Since \(a>0\), the mixed relation and the inverse spin matrices kill all four derivatives of both labels. See [Active](AxialCurrent/Active.lean).

This contradicts an earlier, independent measurement. Take the two fixed directions \(V,W\) and time-ordered tests \(f,g\) of [ChargedWave.Pair](../overlap_charged_wave_20261231/ChargedWave/Direction.lean). The directions may be different. Each belongs to the complex span of the two mass labels after reading. Both are even and would have zero derivatives. With the original dilation \(f_t(x)=f(x/t)\), set
\[
 H(t)=t^{-2}\,\omega[(V,f_t),(W,g_t)],\qquad t>0 .
\]
[Euler integration by parts](AxialCurrent/Euler.lean) on the separated supports replaces each \(x\cdot\partial\) insertion by \(-4\) times the original value. Thus \(tH'(t)=6H(t)\), including when \(H(t)=0\). [Radial](AxialCurrent/Radial.lean) differentiates \(H(t)/t^6\) without dividing by \(H\). At \(t=e^{-hn}\), \(h>0\), this gives the geometric bound \(|H(1)|(e^{-h})^{6n}\).

[Moving](AxialCurrent/Moving.lean) identifies these very values with the selected Schwinger samples, then applies [high_equiv](../overlap_sparse_running_20261231/SparseRunning/Native.lean) and the ordered limits. The original high test forbids every such geometric bound. This uses neither low blocks nor a uniform lower bound on the individual samples. In particular \(\lambda_1\ne0\).

## 5. One coefficient and the same mixture

In [Coefficient](AxialCurrent/Coefficient.lean) use the same equivariant isomorphism at level seven for \(Y_1,\lambda_1\). By [TraceSpin.at_frame](../overlap_trace_spin_20270101/TraceSpin/Doublet.lean) both images lie on one fixed line. The coefficient of \(\lambda_1\) there is nonzero. Hence \(Y_1=c\lambda_1\), and the Weyl rotation gives \(Y_0=c\lambda_0\) with the same \(c\). Take \(r=-3c/4\). [Recovery](AxialCurrent/Recovery.lean) proves the three equations of #2732 with this \(r\) and the original \(a\).

Only after restoring these equations does [Programme](AxialCurrent/Programme.lean) invoke the trace and then the full half multiplet. The final call reaches the same construction and conditional gap theorems. The argument supplies neither a microscopic interacting dotted law nor the remaining estimates.
