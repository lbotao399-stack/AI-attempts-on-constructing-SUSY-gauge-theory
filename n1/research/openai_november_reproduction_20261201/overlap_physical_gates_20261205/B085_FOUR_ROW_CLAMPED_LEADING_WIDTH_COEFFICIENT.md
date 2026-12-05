# B08.5: the leading width coefficient is an inverse-free sum of actual four-row concentrations

Keep the original physical massless AP overlap, skew charge form \(C\) and nonnegative unshifted Pf \(p_0\). Assume the actual retained admissible A09 kernel property that the complex nullity \(k\) is divisible by four, and the native quaternionic \(J\) commutes with chirality \(\Gamma\). The following comparison uses the two previously constructed widths: the **physical** orthogonal \(P\) for the actual change of measure, and the auxiliary positive contraction \(R\) for the literal low/high source amplitudes. Neither changes the original Wilson weight \(w\).

## Inverse-free coefficient at every original field

For any positive contraction \(X\) commuting with \(J,\Gamma\), choose mutually orthogonal quaternionic lines \(E_i\) in its eigenspaces, with complex rank two, eigenvalues \(r_i>0\) and orthogonal projectors \(P_i\); \(X=\sum_i r_i P_i\). Since \(\Gamma\) commutes with \(J\) and \(X\), choose each \(E_i\) inside a chirality. Define \(F_{ij}=E_i\oplus E_j\). Denote by \(p^{[ij]}\) the positive oriented Pf of the actual overlap principal section on \(F_{ij}^{\perp}\), with four complementary Majorana coordinates clamped to unit Gaussian blocks, not regularized by an extensive mass. In the original charge-compatible ordered basis, this is exactly the raw Pf of
\[
 D^{[ij]}_* = \Pi_{F_{ij}^{\perp}}D\Pi_{F_{ij}^{\perp}}+\Pi_{F_{ij}}.
\]
Contraction onto \(F_{ij}^{\perp}\) uses the same field and exact sources; it is a determinant diagnostic only.

Write \(p_{v,X}=p_0+\sum_{\ell\ge1} a_\ell[X]v^{2\ell}\) with the previously proved nonnegative coefficients, including the captured singular strata. Then
\[
 \boxed{\quad a_1[X]=\sum_{i<j}r_i r_j\,\bigl(p^{[ij]}-p_0\bigr).\quad}
\]
Indeed independent widths \(u_i\) along the lines have a multiaffine raw Pf polynomial: every skew update on \(E_i\) has one Pf pair, and its \((1-u_i)\) normalization turns \(1,\alpha_i\) into \(1-u_i,u_i\). One nonzero width on its own has body equal to \(p_0\): if \(D\) is invertible it compresses the odd Cayley matrix to one chirality; for \(k\ge4\) it cannot capture the kernel. For two lines, the total width degree is two. Its mixed coefficient is therefore obtained by evaluating both widths at 1, where the continuous clamped operator is precisely \(D^{[ij]}_*\). Put \(u_i=v r_i\) and read the \(v^2\) coefficient. Each \(p^{[ij]}-p_0\) is nonnegative by the same charge-compatible capture/Pf domination \(p_{v,P_i+P_j}\ge p_0\) and its continuity as \(v\uparrow1\). The sum is basis-independent, including coincident eigenvalues of \(X\), since it is the coefficient itself. It can be evaluated fieldwise before choosing a measurable basis; if desired spectral subspaces and the ratio-free total give the resulting measurable observable.

On invertible fields this agrees with \(p_0\operatorname{Tr}[(X^{1/2}KX^{1/2})^2]/4\), where the trace is of the square of the Hermitian compressed Cayley matrix. In particular \(a_1[X]\ge p_0\|X^{1/2}KX^{1/2}\|^2\) by chiral/quaternionic multiplicity. If \(k=4\), the same coefficient on the singular stratum is the exact kernel capture amplitude \(p_h\sqrt{\det(P_0 X P_0|_{\ker D})}\) (zero if capture fails). If \(k\ge8\), it vanishes. Neither singular case should be evaluated as a divided inverse. The rank-four deletions furnish a finite raw evaluation that does not require a small inverse cutoff, though individually they can still be large relative to the original \(Z_0\).

## Actual normalized width comparison without the full detector pressure

Let \(e=\mathcal E/V\) be the original enstrophy density, \(Z_0=\int w p_0>0\), and \(\Delta_u=p_{u,P}-p_0\ge0\). Write \(A_u[g]=\int w g\,\Delta_u/(u^2 Z_0)\) and \(W_R[g]=\int w g\,a_1[R]/Z_0\) for nonnegative \(g\). For the exact symmetric spectral-cut transport of the literal signed old mark \(O\), call its width version \(O_u\). Keep the previously derived actual pointwise \(|O_u|\le C e/u\) at the native clock, amplitude-sensitive \(R\), and the A09 treatment of zero-body insertions. The signed difference satisfies
\[
 \bigl|\mathbb E_{\mu_u} O_u-\mathbb E_{\mu_0} O\bigr|
 \le C u \bigl(W_R[e]+A_u[e]+A_u[1]\,\mathbb E_{\mu_0}e\bigr).
\]
Indeed the old-law source error (lost low band plus transported odd legs) is paid directly by \(u\,a_1[R]\) with its true \(e\). The remaining **true** measure change is exactly \(Z_u^{-1}\int w\Delta_u(O_u-\mathbb E_{\mu_0}O_u)\), where \(Z_u\ge Z_0\). This preserves native phase and all original normalizers; the result is still an absolute error. The separately established local soft-filter remainder is not included.

For \(0<u\le v<1\), set \(M_P[g]=\int w g\,a_1[P]/Z_0\). Termwise positivity gives the explicit higher-degree gain
\[
 M_P[g]\le A_u[g]\le M_P[g]+(u/v)^2\bigl(A_v[g]-M_P[g]\bigr).
\]
This selects two concrete **undivided** physical-weight coefficients instead of charging a full pressure ratio at both widths. Finite-degree interpolation alone cannot prove their scale. In particular a free AP retained mode can have Cayley magnitude of order \(1/u\); the leading coefficient itself can then be large. No pointwise claim of a small physical measure change, no signed Ward lower bound, and no score credit follows.
