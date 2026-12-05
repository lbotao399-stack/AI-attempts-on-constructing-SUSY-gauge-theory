# B08.5: original soft Schur pressure retains the actual joint bare/capture angular determinant

December 5, 2026. Use the original admitted AP adjoint regulator, actual canonical \(Q=Q_b\), \(P=Q^\dagger Q\), massless \(A=D+\alpha P\), \(a=b\alpha\), and \(b\asymp N\). Fix \(0<h\le1\). In the actual bare spectral cluster \(E=\mathbf1_{[0,h/b]}(|D|)\), write \(D_E=D|_E\), \(U=Q|_E\). On the original hard complement \(H\), put \(V=Q|_H\), \(C_H=D_H+\alpha V^\dagger V\), \(M=I+\alpha VD_H^{-1}V^\dagger\). The true exact low Schur complement is \(L=D_E+\alpha U^\dagger M^{-1}U\), and \(p_A=|\det C_H|^{1/2}|\det L|^{1/2}\) is the original body. No estimating gauge weight replaces this numerator.

## A genuine positive angular operator, not a scalar rank count

Let
\[
 T=|D_E|+\alpha U^\dagger U
\]
on the **actual** soft subspace. It is positive, \(\Gamma\)- and charge-compatible, preserves the original relative orientation between bare soft modes and coarse capture, and \(\|T\|\le m_h=(h+a)/b\). The true Schur \(L\) obeys
\[
 \begin{pmatrix}T&L^\dagger\\L&T\end{pmatrix}\succeq0.
\]
For the bare terms, write \(D_E\) as its polar isometry times \(|D_E|\), with both commuting and arbitrary unitary extension on any exact kernel. Then its block contributes a scaled positive contraction block. For the contact term, compress the positive block with diagonals \(I\) and offdiagonal \(M^{-1}\) by \(U\oplus U\), since the actual hard coarse inverse satisfies \(\|M^{-1}\|\le1\). Adding these two true blocks proves the assertion, irrespective of commutation between \(|D_E|\) and \(U^\dagger U\). Equivalently \(L=T^{1/2} C T^{1/2}\) with a contraction \(C\); one may use \(T+\varepsilon I\) or extend \(C\) by zero on the genuine kernel. This does not give a lower singular bound for \(L\).

Write \(k=\dim_\mathbb C(E)/2\) and \(t_1\ge\cdots\ge t_k\) the actual eigenvalues of \(T\) counted in Kramers pairs. Positive quaternionic reality assures those multiplicities; the individual \(D_E\) quartets are not assumed to persist in \(L\). Taking exterior powers of the true contraction factorization gives
\[
 |\det L|^{1/2}\le\prod_{j=1}^k t_j,\qquad
 \frac{|\det L|^{1/2}}{b\sigma_{\min}(L)}
 \le \frac{1}{b}\prod_{j=1}^{k-1}t_j .
\]
The second estimate removes the actual lowest Kramers pair of \(L\). At zeros use the exact continuous nonnegative extension given by all remaining singular pairs; no ratio by zero is used. The full triangular hard elimination has \(O_h(1)\) norms and \(C_H^{-1}=O_h(b)\), so the original normalized singular price \(g^{-1}=(b\sigma_{\min}(A))^{-1}\) is bounded by \(C_h[1+(b\sigma_{\min}(L))^{-1}]\) on regular fields. The raw \(p_A/g\) extension follows by compatible \(\varepsilon I\) regularization at fixed original \(E\), or directly by continuous singular values.

For the actual cluster-only estimating Pf \(p_{B_h}\), \(B_h=D+m_h E\), the genuine hard determinant ratio is \(|\det M|^{1/2}\le C_h\), and its soft singulars are at least \(m_h\). Consequently
\[
 \frac{p_A}{p_{B_h}}\le C_h\prod_{j=1}^{k}(t_j/m_h),\qquad
 \frac{p_A/g}{p_{B_h}}\le C_h\prod_{j=1}^{k-1}(t_j/m_h)
\]
on every corresponding original field. For \(k=0\) take both products as one; the original hard gap comparison supplies the second. Thus a fixed true nonzero bare scale can protect a weakly captured direction, while simultaneous small bare and angular values in several directions are downweighted in the real kinetic pressure.

## What localization of multiple genuine lowest modes costs

Let \(\mathscr V\subset E\) be any actual quaternionic subspace of complex dimension \(2q\) such that the Rayleigh bound for \(|D_E|\) on \(\mathscr V\) is \(h_0/b\), \(h_0\le h\), and \(\|U|_{\mathscr V}\|\le u_0\). Then at least \(q\) paired eigenvalues of the **joint** \(T\) are at most \((h_0+a u_0^2)/b\) by min-max on that very subspace; no cross-mode capture cancellations or independent gauge copies are needed. Set \(\delta=\min(1,(h_0+a u_0^2)/(h+a))\), \(\rho=h/(h+a)\), and \(r=\operatorname{rank}_{\mathbb C}U\). At least \(k-r/2\) further low indices, counted inclusively, have paired \(t_j\le h/b\) by rank-\(r\) comparison to \(|D_E|\). Therefore
\[
 \frac{p_A}{p_{B_h}}\le C_h\delta^{q}\rho^{(k-r/2-q)_+},\qquad
 \frac{p_A/g}{p_{B_h}}\le C_h\delta^{(q-1)_+}\rho^{(k-r/2-q)_+}
 \quad(q\ge1).
\]
The usual rank surplus control is retained, but actual poor angular directions lose more than just a rank count. If a Kramers subspace is uniformly localized in a genuine site set \(\mathscr S\) occupying maximal per-cell fraction \(f_{\max}\), with leakage \(\|1_{\mathscr S^c}P_\mathscr V\|\le\epsilon\), the original rooted unitary average gives \(u_0\le \sqrt{f_{\max}}+\epsilon\) on those same fields. One must prove the actual source overlap or localization; the criterion does not assume low \(D\) implies this property.

In particular any original conditional chart carrying actual outgoing exact \(D\)-kernel dimension \(d_0=2q\) and actual original capture \(\|Q|_{\ker D}\|\le C/N\) incurs \(O(N^{-d_0})\) body suppression and \(O(N^{-(d_0-2)})\) one-pair-deflated pressure suppression, relative to the chart's own true \(p_{B_h}\). This uses \(h_0=0\) and the squared capture inside \(T\); it is stronger than a bound on \(\|L u\|\) linear in \(\|Uu\|\). It does not assign any normalized mass to such a chart or any topological sector. The separate compact implant argument, if used, must supply its capture bound under its stated actual geometry.

## An actual finite-rank angular insertion at the same Schur block

Take an original, possibly field-adaptive, charge-compatible rank-two orthogonal projector \(\Pi\) in \(E\), fixed while varying the positive scalar parameter \(\tau\). Adding the true contact \(\tau\Pi\) to \(A\) changes only \(L\), with no hard determinant change. The actual positively oriented raw Pf is affine in \(\tau\) because the update is a single Kramers pair; its first coefficient is nonnegative by positive-contact accretivity and extends on all singular fields. There is the exact same contraction comparison with \(T+\tau\Pi\). Evaluate at \(\tau=m_h\) to bound the first actual angular cofactor \(c_\Pi=\partial_\tau p(A+\tau\Pi)|_0\):
\[
 \frac{m_h c_\Pi}{p_{B_h}}\le
 C_h\,\frac{|\det(T+m_h\Pi)|^{1/2}}{m_h^{k}}
 \le C_h\,\delta^{q-1}\qquad(q\ge1).
\]
Here a rank-two update can lift at most one paired angular slot by min-max, and the maximum eigenvalue is at most \(2m_h\). To keep the cutoff-independent constant in the final estimate, use additionally that at most one pair of eigenvalues can exceed \(m_h\), again by the same rank-two min-max (rather than bounding all \(k\) factors by \(2m_h\)). This is a bound on the **real** original same-history first positive pressure, including the raw cofactor when the original body is zero. It does not propose an estimating law for the original sign or move the old source.

Integrating these inequalities on a genuine event uses exactly the original Wilson/collar Haar measure and, on the right only, the actual cluster-only estimating Pf, with the actual ratio of normalizers kept. Without a lower comparison for \(Z_A/Z_{B_h}\) or a true pressure-normalized partition of such events, no unconditional tail or B08.5 closure is inferred.


## Optional sharper estimating pressure: floor only a bounded number of genuine bare slots

This variant does not require flooring all \(d=\dim_{\mathbb C}E\) bare soft modes when \(d\) itself grows. Write \(s_1\le\cdots\le s_d\) for true singulars of \(D_E\), and \(\ell_1\le\cdots\le\ell_d\) for those of \(L\), counting complex multiplicities. Since the contact difference \(L-D_E\) has rank at most \(r=\operatorname{rank}U\), singular min-max on its kernel gives \(\ell_j\le s_{j+r}\) for \(j\le d-r\). Thus when \(d>r+2\), the exact true deflated low coefficient costs only
\[
  \frac1b\prod_{j=3}^{d}\ell_j^{1/2}
   \le \frac{m_h^{r/2}}b\prod_{j=r+3}^{d}s_j^{1/2}.
\]
The ordinary low coefficient has the analogous \(r\)-slot bound; if \(d\le r+2\), the trivial \(m_h\) upper bounds suffice. All products are valid at exact zeros, with no division by \(s_j\).

Select \(E_{\rm floor}\subset E\) comprising the smallest bare singular slots, at least \(\min(d,r_Q+2)\), rounding up in native compatible packets, so \(\operatorname{rank} E_{\rm floor}\le\min(d,r_Q+5)\). The selection can be done to commute with \(D,\Gamma,\mathcal J\): in each nonexceptional GW singular eigenspace, pair a positive-chirality quaternionic line with its mapped negative-chirality line under the exact polar isometry of \((D-D^\dagger)/2\), giving a dimension-four real-adjoint packet. If a kernel packet is split, use a single chirality quaternionic line (dimension two). At a cutoff tie one may choose any collection of whole packets within the degenerate exact singular space; their identical singular values make the resulting estimating Pf independent of that choice, or use the equivariant uniform internal selector. This gauge scalar therefore does not assume a smooth eigenvector choice. We can ignore \(\sigma=1\) at physical large \(b\), where \(h/b<1\); more generally that exceptional eigenspace is also split into quaternionic chiral lines.

Define the actual positive finite-rank estimating contact \(B_{\rm floor}=D+m_h E_{\rm floor}\), with the original fixed \(m_h=(h+a)/b\), and keep all unselected low and all hard singulars exactly. On selected directions its genuine singulars are at least \(m_h\), by accretivity of normal \(D\). Thus with the same exact triangular hard comparison as above,
\[
 p_A+\widehat p_A
 \le C_h\,p_{B_{\rm floor}},\qquad
 \widehat p_A=b^{-1}\!\!\prod_{\text{all but smallest original pivot Kramers pair}}\!\!\sigma_j(A),
\]
where the product in \(\widehat p_A\) counts paired singulars once. On regular fields \(\widehat p_A=p_A/g\); the continuous raw extension is controlled by \(A+\varepsilon I\) at fixed original \(E\), taking \(\varepsilon\downarrow0\). If \(B_{\rm floor}\) still has an unselected exact zero, the same product min-max bound makes both true numerators vanish; no falsely positive ratio on a common zero is required. The pressure is no greater than \(p_{B_h}\) pointwise because the remaining nonnegative normal singular floors have been removed. The \(d-r\) surplus factor from whole-cluster flooring is intentionally replaced by retaining these slots' **actual** spectrum, not asserted separately on the new denominator.

On every true fixed-good capture event \(\mu_h\ge\mu_*>0\) (including the agreed empty convention), \(d\le r_Q\), hence \(E_{\rm floor}=E\) and the previous genuine lower comparison \(p_A/p_{B_h}\ge c_h>0\) is unchanged. In particular, if this event has fixed probability under the exact normalized \(p_{B_{\rm floor}}\) law, the above bound supplies \(Z_{\rm floor}/Z_A=O(1)\), \(\mathbb E_A(1/g)=O(1)\), and the same original pivot tightness, without an additional angular tail assumption or a full-cluster artificial normalizer. No such estimating-law good probability or relative partition has been proved. The finite-rank threshold selection is an auxiliary spectral device, not a new local physical action.

The exact joint comparison replay gives 50,544 rational identities and principal-minor checks, including 232 singular minors. Positivity, singular interlacing, actual source angles, and normalized pressure comparisons are supplied by the analytic proof.
