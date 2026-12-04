# The full native Dirac contact has a curvature-controlled low-momentum bound

Keep the original fine AP Wilson operator, original transport representation, and original coincident scalar insertion. This deterministic estimate has no assumption about the ambient angular or signed gauge probability. It supplies an inverse/contact inequality on histories satisfying a much stronger curvature hypothesis than the older strict strip alone. Write \(U_\mu\) for the whole-lattice unitary covariant shift (including the AP sign), \(W_\mu=I-(U_\mu+U_\mu^*)/2\), \(W=\sum W_\mu\), \(P_\mu=(U_\mu-U_\mu^*)/2\). In the convention of [the scalar Hessian](RG_NATIVE_SCALAR_CONTACT_HESSIAN.md) let \(D_m=m+W+\mathcal K\), \(\mathcal K=\sum_\mu\gamma_\mu P_\mu\), with Hermitian Euclidean Clifford matrices and \(\mathcal K^*=-\mathcal K\). The mass \(m\) is constant. Let \(\epsilon\) bound the operator norm deviation of every fine plaquette transport from the identity in the actual representation. Then every \([U_\mu^{\pm1},U_\nu^{\pm1}]\), \(\mu\ne\nu\), has norm at most \(\epsilon\): their difference is a unitary shift followed by a transported oriented plaquette defect. The spin boundary sign is flat and cancels in the commutator, not in the Dirac operator.

## A linear, not square-root, curvature error

Define \(B_\mu=(I-U_\mu)/\sqrt2\), so \(B_\mu^*B_\mu=W_\mu\). For \(\mu\ne\nu\),
\[
 W_\mu W_\nu=B_\mu^*W_\nu B_\mu+B_\mu^*[B_\mu,W_\nu],
 \qquad \|B_\mu^*[B_\mu,W_\nu]\|\le\epsilon.
\]
The first term is positive; adding the adjoint gives the operator bound \(W_\mu W_\nu+W_\nu W_\mu\succeq-2\epsilon I\). Also \(-P_\mu^2=2W_\mu-W_\mu^2\) exactly and the Clifford cross terms obey
\[
 -\mathcal K^2=2W-\sum_\mu W_\mu^2-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu[P_\mu,P_\nu],
 \qquad\Big\|\sum_{\mu<\nu}\gamma_\mu\gamma_\nu[P_\mu,P_\nu]\Big\|\le6\epsilon.
\]
Finally \([W_\mu,P_\mu]=0\), and hence \(\|[W,\mathcal K]\|\le12\epsilon\). Combining the six anticommutator bounds, the six Clifford terms and the twelve mixed commutators, in **either** inverse orientation one obtains
\[
 D_m^*D_m,\quad D_mD_m^*
 \ \succeq\ [m^2-30\epsilon] I+(2+2m)W.
\]
No norm of a commutator is estimated by discarding fermionic source terms. If \(-1/2\le m<0\) and \(\epsilon\le m^2/60\), both matrices dominate \(m^2 I/2+W\). This proves actual invertibility on the tube; it does not determine the absolute Pfaffian orientation on the tube.

## Local trace and arbitrary onsite directions

With \(G=D_m^{-1}\), positive inversion and covariant heat domination by the periodic walk give
\[
 \max_x\big\{\operatorname{tr}(G^*G)_{xx},
                  \operatorname{tr}(GG^*)_{xx}\big\}
 \le C\big(1+1/(N^4m^2)\big).
\]
Indeed the diagonal of \((m^2/2+W)^{-1}\) is bounded by the integral of \(C e^{-m^2t/2}[(1+t)^{-2}+N^{-4}]\); the AP sign and the non-Abelian links remain in the operator and disappear only in the scalar envelope. For any real site directions \(v,w\), \(B_v=\sum v_xP_x^{\rm site}\), trace Cauchy with \(G B_v,G B_w\) therefore gives
\[
 |\operatorname{Tr}(G B_v G B_w)|
 \le C(1+1/(N^4m^2))\|v\|_2\|w\|_2.
\]
The proof is not restricted to staggered directions and includes the full onsite constant mass mode. At \(m=-b/\beta\) with fixed \(b>0\) it is uniformly \(O(1)\), rather than \(O(\log\beta)\), under the explicit curvature tube. An additive actual correction \(L\) (e.g. a collapsed terminal matrix with \(\|L\|=O(L_{\rm block}^{-1})\)) retains the same contact scale whenever \(\|L\|\le |m|/4\). Indeed \(D_m+L=D_m(I+G L)=(I+L G)D_m\); \(\|G\|\le\sqrt2/|m|\) allows both bounded factors, giving the same row and column square norm budgets up to one fixed factor. If any angular mass modulation is retained, it must also be included in this operator-norm budget.

On an angular-positive real history to which these hypotheses apply, this is a pointwise bound on the original fermion contact with the actual source normalization. It extends by positive averaging on any such restricted angular event. In a signed Hessian conclusion one still needs either a quantitative native upper bound on the complementary weighted angular contact or a sharper estimate that uses less than the worst plaquette; the deterministic condition \(\epsilon=O(\beta^{-2})\) is not a claim about a typical weak-coupling sample. No covariance bound, zero-free continuation through the pole, or ledger increase follows here.

## Local curvature concentration may replace the uniform tube

The same square estimate has a localized version. At each site let \(V_x\) be the maximum norm of the plaquette defects with a corner within fine graph distance six of \(x\). Then
\[
 D_m^*D_m,\ D_mD_m^*\succeq m^2+(2+2m)W-C_*V
\]
with a fixed numerical \(C_*\) independent of the volume. To see this without assuming a bounded derivative of curvature, expand the error commutators above into signed words in shifts and inverses. Each nonzero summand is a weighted partial transport between sites at distance at most four, containing one oriented plaquette defect within distance at most six of both endpoints. This is because the longest expression is \(B_\mu^*[B_\mu,W_\nu]\): at most one extra shift prefixes the two-shift commutator; taking the adjoint reverses its path. Clifford matrices have norm one. A summand of the resulting quadratic form is bounded by its coefficient times \(V_{\text{end}}\|\psi_{\text{end}}\|^2/2\) at each endpoint using \(2ab\le a^2+b^2\); each shift word is a permutation of sites and there are finitely many terms. The first reordering term \(B_\mu^* W_\nu B_\mu\) remains genuinely positive, and is not included in \(V\).

Let \(g_{m^2}\) be the exact periodic *scalar* Green function of \(m^2+W_{\rm scalar}\). A sufficient hypothesis for the same contact budget is the computable curvature-concentration condition
\[
 C_*\,\sup_{x:V_x>0}\sum_y g_{m^2}(x-y)V_y\le\tfrac12.
\]
Indeed heat domination bounds the block kernel of \((m^2+W)^{-1}\) by \(g_{m^2}\). The weighted Schur test on the support of \(V\), with weights \(\sqrt{V_x}\), bounds \(\|V^{1/2}(m^2+W)^{-1}V^{1/2}\|\) by the supremum in this display. Rotate the two factors to bound \(\|(m^2+W)^{-1/2}V(m^2+W)^{-1/2}\|\) by the same number. Hence the curvature error costs at most half of \(m^2+W\) in form order, since \(2+2m\ge1\). Unlike a pointwise cap, the condition permits small fixed-amplitude isolated defects even when \(m\) runs to zero. For instance the heat diagonal bound shows that \(C'\sum_x V_x\) suffices when \(1/(N^4m^2)\) is bounded; a bounded number of sufficiently weak defective plaquettes does not require their amplitudes to shrink with \(\beta\). The criterion is still only a deterministic subsystem test, not a claim about the distribution of physical curvature on the actual history.

[Exact finite noncommutative replay](check_rg_native_dirac_curvature_contact.mjs).
