# The dotted trace of the selected current

Use doubled dimensions throughout. The conventions are those of [the supercharge algebra, §§3–4](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md) and its [one-chirality statement](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/Half.lean). The following is a proof inside the reconstruction. It does not assume an interacting representation of the free variations.

## 1. Work with the input numbers

Fix a selection of zero vacuum energy. Keep the witnesses \(a\in\mathbb R\), \(r\in\mathbb C\) of the [three local equations](TraceSpin/Conserved.lean). Temporarily install the numbers \((a,r,0)\) on that very theory. The third number is unused. Denote the variations by \(q_i,b_k\), the latter dotted. Write
\[
 R_{jk}=\sum_\mu t^\mu_{jk}R_\mu,\qquad
 J_{jki}=\sum_\mu t^\mu_{jk}J_{\mu i},\qquad
 D_{ik}=\sum_\mu t^\mu_{ik}\partial_\mu,\qquad \ell_k=b_k\bar\varphi .
\]
The desired trace is \(J_{jki}-J_{ikj}=2r\epsilon_{ij}\ell_k\) with \(\epsilon_{01}=1\). There is only one independent antisymmetric pair. Define
\[
 Y_k=J_{1k0}-J_{0k1}-2r\ell_k.
\]

[Support](TraceSpin/Support.lean) puts every component of the current at level seven directly from
\(q_iR_{jk}=J_{jki}-(4r/3)\epsilon_{ij}\ell_k\)
and the given level bounds. This supplies the level input to the quarter-turn theorem for the current. The mirror gives its other chirality and the flux gives the spinor law of the charges. Separately, the plus name and the three original lifts give scalar covariance by [#2718](../overlap_mass_scalar_20270101/MassScalar/Fixed.lean). Reflecting it proves the same for \(\bar\varphi\). Contracting the two undotted indices of the current uses \(\det(A^{-1})=1\), so [Error](TraceSpin/Error.lean) proves
\[
 \rho(A,B)Y_i=\sum_j(B^{-1})_{ij}Y_j.
\]
This calculation uses no axial transformation law.

[Witness](TraceSpin/Witness.lean) uses the original separated Ward readings and the \(bJ\) equation in the flux comparison, obtaining \(\{q_i,b_k\}=aD_{ik}\). Both variations commute with derivatives. Derivatives commute with one another. For the action on the common smooth domain, the total variation of each word is unchanged on replacing the numbers. This follows by induction including the parity in the prefix. Only the charge choice in `Supplied` is invoked. In particular there is no choice of coefficients justified by first assuming the entire current multiplet. [Algebra](TraceSpin/Algebra.lean) now obtains one square on the whole label space from the operator square and field injectivity. Polarizing on all labels and reflecting gives \(\{q_i,q_j\}=\{b_i,b_j\}=0\). Current conservation is supplied by the original Ward argument.

## 2. The dotted representation and its second variation

We need an exact fact about the selected space. If a dotted pair \(Y\) obeys the preceding spin law and \(Y_1\) is at level seven, there is a rotational scalar \(v\) at level six with
\[
   Y_i=b_i v,\qquad b_0Y_1=0\ \Longrightarrow\ Y_0=Y_1=0 .
\]
Zero is allowed. The [proof](TraceSpin/Doublet.lean) has two parts.

* **At most one copy.** For component 1 the weights are \((0,1)\). The left Weyl element and the right raising unipotent fix it. In the free coordinate algebra [Table](TraceSpin/Table.lean) enumerates three candidate terms in this weight space,
  \(U=\bar\lambda_1 F_{01}\),
  \(V=\bar\lambda_1 \bar F_{01}\) and
  \(W=\bar\lambda_0 \bar F_{11}\),
  with the original colour contractions. The left Weyl action removes the \(U\) term. The right unipotent subtracts the same nonzero vector from \(V\) and \(W\), so only their difference survives. This only uses a spanning table. There is no independence assumption on the three terms. The exact level-seven intertwiner of `Frame.Free3.same` transfers the one-dimensional bound to the selected labels. The right Weyl element determines component 0.
* **A detectable copy.** Let \(m=\bar\lambda_0\bar\lambda_1\) in the free algebra. [Response](TraceSpin/Response.lean) computes \(b^0_1m=V-W\) and \(b^0_0(V-W)\ne0\) by a two-spinor evaluation on the curvature product. [Scalar](TraceSpin/Scalar.lean) and [Center](TraceSpin/Center.lean) show that \(u+\rho(-1,1)u\) is fixed by the full group at level six. The central sign kills the mixed terms. Each same-chirality pair is a determinant, and no triple fits at this level. Use this sum on the inverse frame images of \(m\). The resulting labels are fixed at every scale, and their frame limit is \(2m\). Apply convergence of the dotted variations twice, with the original scale factors. If all the projected labels had zero second variation, the frame limit of those variations would be zero. This contradicts the calculation on \(2m\). [Lift](TraceSpin/Lift.lean) therefore finds a single scalar \(x\) with \(b_0b_1 x\ne0\).

Compare \(Y\) and \(b x\) using the same level-seven intertwiner. The latter has nonzero component 1. This gives \(Y_i=t b_i x\) for one coefficient \(t\), and \(v=t x\) proves both assertions. The proof needs no identification of \(x\) with either named mass.

## 3. Conservation and the contracted equations

Set \(C_\mu=(q_1J_{\mu0}-q_0J_{\mu1})/2\). By the first variation of \(R\) and anticommutation,
\[
 q_iY_k=\sum_\mu t^\mu_{ik} C_\mu.
\]
For \(i=0\), subtract \(\{q_0,q_1\}R_{0k}\) from \(\{q_0,q_0\}R_{1k}\) and divide by two. For \(i=1\), use \((\{q_1,q_0\}R_{1k}-\{q_1,q_1\}R_{0k})/2\). After expanding the first variations these are exactly the two errors in the displayed formula. In particular the factor \(4/3\) fixes the factor \(2\) in \(Y\). Conservation of \(J\) and commutation with derivatives give \(\sum_\mu\partial_\mu C_\mu=0\). The original Pauli contraction in [Conserved](TraceSpin/Conserved.lean) yields
\[
 D_{10}q_0Y_1-D_{00}q_1Y_1-D_{11}q_0Y_0+D_{01}q_1Y_0=0 .
\]

Let \(B=b_0b_1\) and \(H=Bv\). Since \(Bb_i=b_iB=0\), we have \(Bq_i Y_k=aD_{ik}H\). Apply \(B\) to the contraction. Using commutation and dividing by two gives
\[
   a(D_{01}D_{10}-D_{11}D_{00})H=0 .
\]
Apply the mixed algebra again, now to \(q_1q_0 H\). Since \(b_jq_iH=aD_{ij}H\), we obtain
\[
 Bq_1q_0 H = a^2(D_{11}D_{00}-D_{01}D_{10})H=0.
\]
See [Bilinear](TraceSpin/Bilinear.lean) and [Vacuum](TraceSpin/Vacuum.lean). This is a multiple of the wave equation. The proof divides by neither \(a\) nor \(r\).

## 4. Positivity and separation

Write \(s_g(u)=\mathcal O(u;g)\Omega\) for a Schwartz test \(g\). The actual charge operators kill the vacuum. Hence the variations intertwine with the operators on these vectors. With the original minus sign in each adjoint relation the two signs cancel,
\[
   \langle s_g(w),s_g(Bv)\rangle
      =\langle s_g(q_1 q_0 w),s_g(v)\rangle .
\]
Taking \(w=H\) and replacing \(v\) by \(q_1q_0 H\) gives \(s_g(q_1q_0H)=0\). Returning to \(w=H\) with the original \(v\) gives \(s_g(H)=0\). By [Invariant](TraceSpin/Invariant.lean), the two dotted operations on a scalar transform by a determinant of one. Consequently the entire rotation orbit of \(H\) annihilates the vacuum.

Here vacuum annihilation must imply vanishing of a **label**. We prove the precise implication used. Pull back to the original label space the submodule whose entire orbit gives zero on the vacuum for every test. It is stable under parity and rotations. On an ordered list with such a label last, the field product kills the vacuum. Uniqueness of continuation gives zero for the Euclidean value. For a general slot \(i\), choose distinct first spatial coordinates with \(i\) the largest. A lifted quarter turn sends this coordinate to time, and sorting places \(i\) last. The homogeneous permutation rule preserves vanishing. This configuration occupies a nonempty open set within the originally ordered domain. Analytic continuation there gives vanishing for all ordered points. Splitting every label by parity and using the original ordered-null criterion gives membership in the reconstruction kernel. Surjectivity and the exact kernel identity finish the argument. [Last](TraceSpin/Last.lean) and [Separation](TraceSpin/Separation.lean) implement this right-hand version of the proof in [Separate](../lattice_gap_dag_20261229/LatticeDag/Split/Separate.lean).

It follows that \(H=b_0Y_1=0\), hence \(Y=0\) by §2. This proves the complete trace equation at the original coefficients. In [Restore](TraceSpin/Restore.lean) the entire calculation takes place before the prior proof of axial covariance. [Programme](TraceSpin/Programme.lean) applies that proof only after all four local laws are available on the same reconstruction. The eight [construction](TraceSpin/Existence.lean) and [gap](TraceSpin/Final.lean) theorems keep the upstream ordering of cutoffs, periods and selected limits.
