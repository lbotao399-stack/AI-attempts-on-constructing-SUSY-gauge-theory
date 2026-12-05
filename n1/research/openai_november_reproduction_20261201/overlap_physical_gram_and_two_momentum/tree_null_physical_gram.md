# Physical B02 test: a tree-null plaquette Gram is fed by regular torons before one loop

This is a concrete physical test design following the scalar holonomy obstruction, not a proof of full interacting reflection positivity. It uses only a real local gauge-invariant spatial plaquette/clover-square word in one time half and the actual overlap weight. The scoped target here is the leading sign of this test in the ordered weak-coupling limit at fixed finite lattice, not a running-\(N\) result.

Take all-even small fixed spatial periods and even temporal extent large enough for the following finite time filter. Let \(O(s)=\sum_{\mathbf x}|F_{12}(\mathbf x,s)|^2\), with the actual real clover and finite uniform normalization. Use the original time reflection at an integer time slice and choose positive clocks \(s_0,\ldots,s_0+D\), so all fields forming these \(O(s)\) lie in the positive half. Let \(Q=\sum_{j=0}^D a_j O(s_0+j)\) with polynomial \(P(z)=\sum_{j=0}^D a_j z^j\). At a central toron the gauge Hessian for every nonzero spatial lattice momentum \(\mathbf k\) yields bosonic lattice temporal energy \(\omega(\mathbf k)\). The spatial clover multiplier is an actual spatial difference (it vanishes at zero momentum). The tree Gaussian connected covariance of the averaged square is a positive combination of \(e^{-2\omega r}\), \(e^{-2\omega(T-r)}\), and time-constant terms, where \(r\) is separated time on the thermal circle. Choose nonzero real \(P\) divisible by
\[
 (z-1)\prod_{\mathbf k\ne0}
       (z-e^{-2\omega(\mathbf k)})(z-e^{2\omega(\mathbf k)}),
\]
with duplicates omitted. It exactly kills this leading central reflected Gram. The slow constant curvature piece in the central-log saddle is also killed: its square is time-constant and its cross term with the nonconstant magnetic curl vanishes after the full spatial sum because the curve multiplier is zero at spatial momentum zero.

At a regular flat toron \(a\), the actual pure-gauge quadratic Hessian covariances in its Cartan frame decompose into neutral and opposite charged momenta, using the literal clover shifts and the two thermal arcs. The real square observable contracts a charged wave with its conjugate. Its spatially averaged covariance is therefore a positive-weight sum of \(|G_{a,\mathbf k}(r)|^2\), times squared spatial clover factors. For a free charged periodic boson with temporal holonomy \(e^{i a_4}\), away from the finitely many contact times one may use a gauge-rotated frame to write \(G(r)=A e^{-\omega r}+B e^{-\omega(T-r)}\) where the possibly complex \(A,B\) include holonomy phases; a common phase in \(r\) cancels in the modulus. Then
\[
 |G(r)|^2=|A|^2 e^{-2\omega r}
           +|B|^2 e^{-2\omega(T-r)}
           +2e^{-\omega T}\operatorname{Re}(A\overline B).
\]
The last term and the disconnected term are killed by \(P(1)=0\). On a reflected sum \(\sum_{i,j}a_i a_j C(s_i+s_j)\), each remaining term is positive or zero because it contains \(P(e^{\pm2\omega})^2\) times its positive clock prefactor. For a genuine open set of spatial toron angles, some charged \(\omega(a,\mathbf k)\) moves continuously away from the finite list of central roots and the literal magnetic clover is nonzero; the regular flat Gaussian test coefficient is then strictly positive. The actual overlap Pf is continuous positive at a generic flat close to central AP, and the original collar is positive there, so the regular flat determinant weight does not remove that positive set.

**What needs checking to turn this into an actual statement.** The tree-null normalization must be done in the real compact central-log saddle with two literal square insertions, not by ignoring the zero-action locus. A route parallels the unrestricted curvature calculation: write true constant noncommuting coordinates \(A\), \(F_A\) spatially and temporally constant, and Gaussian fast coordinates \(\xi\). After applying \(\sum a_j=0\), the only linear fast term from the zero spatial-frequency component is \(2F_A\cdot L_A\xi\); its magnetic clover derivative there is \(O_N(|A|)\), while \(F_A/g\) has all finite moments from the exact constant action. The centered conditional body after dividing by \(g^4\) then differs from the killed central coefficient by a term bounded near the toron origin by \(C_N(|A|+g)(1+(S_c(A)/g^2)^2)\) under the Gaussian. This is integrable with the central \(dr/r\) residue and its central contribution tends to zero after a small origin neighborhood shrinks. If the corresponding actual higher-order clover/measure and reflection-contact estimates are checked, the first nonzero compact contribution would be a *positive* regular-flat \(1/\log(1/g)\) term, earlier than a possible nonlocal fermion loop. In that case a naive tree-null numerical test cannot diagnose scalar-holonomy negativity in the actual gauge-invariant form. This note does not claim those actual toron/contact estimates fully proved or any uniform bound at \(\beta=4\log N/K_0\); it identifies a physical Gram family and the intervening term that must be removed or controlled.


## Fixed-cutoff completion of the tested Gram sign

Use the actual rooted compact central-toron chart of the earlier Ward/curvature analysis. Let \(d_f=9(V-1)\) be the count of real nonconstant coexact directions; constant fields \(A\) are the remaining four adjoint axes, and the regular flat normal dimension is \(d_f+6\). At the field \(U_A\) the spatial clover \(F_A\) is independent of lattice site. In a fixed central chart, for the fast coordinate \(g y\),
\[
 F=F_A+g L_A y+O_N(g^2\|y\|^2),\qquad
 \|F_A\|\le C_N\sqrt{S_c(A)},\qquad
 \|L_A-L_0\|\le C_N|A|.
\]
These are real compact finite-word estimates; plaquette clover bound is the same \(O(S)\) squared as the actual Ward sources. With the test polynomial \(P(1)=0\), the constant \(F_A^2\) cancels in \(Q\) pointwise. Also \(\sum_{\mathbf x} (L_0y)(\mathbf x,s)=0\) for the spatial \(12\) curl at every time slice, so no \(A\)-independent linear cross term survives on any field. Expanding the square gives for the rescaled word
\[
 |Q(U)/g^2-Q_{\rm tree}(y)|
 \le C_N(|A|+g)(1+\sqrt{S_c(A)}/g)(1+\|y\|^4),
\]
and the identical bound for its reflected partner, in the fixed fast small-neighborhood chart. The reflection has no odd source sign: each word is a real spatial curvature norm. Hence the product's error is bounded by \(C_N(|A|+g)(1+S_c(A)/g^2)(1+\|y\|^8)\), after reducing the neighborhood and enlarging a fixed cutoff constant if needed.

All existing original prefactors, including the overlap Pfaffian, Haar/quotient Jacobian and collar, are bounded smooth near the central lifts and have variation \(O_N(|A|+g\|y\|)\); they are not cancelled in the numerator on arbitrary fields. By actual translation stationarity in each constant chart, the gauge action is \(S_c(A)+g^2Q_A(y)+O_N(g^3\|y\|^3)\), with \(Q_A-Q_0=O_N(|A|\|y\|^2)\) and both shifted actions bounded below by \(c_N g^2\|y\|^2\) after removing \(S_c\). The elementary difference-of-exponentials estimate gives an integrable \(O_N(|A|+g)\) variation after Gaussian moments in \(y\). The fixed reference Gaussian expectation \(E_0(Q^\Theta_{\rm tree} Q_{\rm tree})\) is exactly zero by the displayed polynomial roots, not simply small. Thus the absolute fast-integrated true centered numerator is bounded by
\[
 C_N\, g^{d_f+4}\,e^{-S_c(A)/g^2}
 (|A|+g)(1+S_c(A)/g^2)
\]
in the central chart. For \(|A|\le\delta\), the exact constant action estimate and rank-one singular value decomposition give \(\int |A|\exp[-S_c(A)/(2g^2)]\,dA\le C_N\delta g^6+O_N(g^{13/2})\), while \(g\int \exp[-S_c/(2g^2)]dA=O_N(g^7\log(1/g))\). The polynomial action multiplier is absorbed in the halved exponential. Hence the central chart contributes at most \(C_N\delta\) to the numerator scaled by \(g^{d_f+10}\) after taking the fixed-N weak limit. There is no unaccounted finite central-core contribution.

On the complement of central \(\delta\)-charts, actual regular-flat Gaussian normal integration applies: the original product of two squares has \(|Q^\Theta Q|\le C_NS_W^2\), so the standard shifted Gaussian domination applies up to its second action moment (and all nonflat compact patches are exponentially smaller). The leading \(\delta\)-restricted numerator divided by \(g^{d_f+10}\) is the true positive-density regular-flat toron integral of the Gaussian Hankel contrast in the preceding section. Absolute integrability as \(\delta\downarrow0\) follows from the centered chart estimate, or directly from smooth variation of the tree-null coefficient. Each regular toron contributes nonnegatively, and an open set of regular torons contributes strictly positively. Call its full coefficient \(A_N>0\). The true physical partition is \(Z\sim B_N g^{d_f+6}\log(1/g)\) with \(B_N>0\), including the actual AP vacuum and all center lifts. Therefore this explicit tree-null finite gauge-invariant half-word obeys
\[
 \langle \Theta Q\,Q\rangle_{\rm actual}
  =\frac{A_N}{B_N}\frac{g^4}{\log(1/g)}
      +o_N\!\left(g^4/\log(1/g)\right)>0
\]
at sufficiently weak fixed-volume coupling. This proves the positive intervening toron term for this test, not joint RP for all words, any estimate uniform in the running lattice size, or any restoration theorem. In particular the flat scalar temporal holonomy's high-representation negativity cannot simply be diagnosed by this tree-null physical plaquette Gram.
