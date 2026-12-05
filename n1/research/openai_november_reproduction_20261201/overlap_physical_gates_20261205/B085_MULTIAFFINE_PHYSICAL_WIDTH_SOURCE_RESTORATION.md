# B08.5: multiaffine-width exact restoration of literal two-leg sources

Fix one admitted physical AP overlap gauge history. Let \(D\) be the original massless overlap, \(C\) its unitary skew charge form, and \(P_j\) mutually orthogonal **actual** retained projections, each compatible with charge (\(P_j^T C=C P_j\)) and of complex rank \(2d_j\). For example, this applies to disjoint orthogonal blocks of a real charge-compatible blocking; overlapping or repeated projections do not qualify. The compensating change below acts on the source slots, not on their physical positions, clocks, gauge coefficients or Fourier marks. Use \(F=1-D\),
\[
 U=\sum_j u_jP_j,\quad \alpha_j=u_j/(1-u_j),\quad
 B=1+\sum_j\alpha_j P_j,\quad L=(1-U)^{1/2}=B^{-1/2},\quad
 A=B-F,\quad D_*=LAL .
\]
Here \(0\le u_j<1\), and the underlying gauge weight is unchanged throughout.

## Exact polynomial in physical widths, including invisible kernel strata

The normalized body is \(p_*=\operatorname{Pf}(CA)\prod_j(1-u_j)^{d_j}\). To compute the restored-source, contact-subtracted kernel, it is essential to retain the full width dependence of both source legs. The exact cancellation is
\[
 T=L^{-1}(D_*^{-1}-1)L^{-1}=B A^{-1}B-B=F+F A^{-1}F.
\]
The second expression is obtained just by \(B=A+F\); it does not use a Weyl gap. Multiplying by \(p_*\), write it in terms of the raw Pfaffian cofactor of \(CA\), using \(A^{-1}=(CA)^{-1}C\). This provides the unique cofactor extension of the two-leg raw mark at singular \(A\), with no division by a vanishing baseline. In particular do not discard invisible width strata merely because their body is zero.

Both \(p_*\) and \(p_*T\) are polynomials of degree at most \(d_j\) in each \(u_j\). Indeed \(CP_j\) is a rank-\(2d_j\) skew form; its exterior power above \(d_j\) vanishes. Hence its Pf and all two-leg insertions have degree at most \(d_j\) before stripping. Every monomial \(\alpha_j^a\) becomes \(u_j^a(1-u_j)^{d_j-a}\) after stripping, with no denominator. Multiplication by the original \(F\), exact chirality projection or an unchanged literal source coefficient does not increase any degree. These are exact ambient identities after integrating the same gauge weight at fixed cutoff, since the finite raw polynomials have bounded coefficients under the original finite Haar integration. The *normalized* expectations are ratios of those two polynomials, not polynomials in general. The physical point is \(u_j=0\), and positive-width numerator/partition pairs determine it by exact interpolation if they can be certified. This finite-dimensional identity gives neither an efficient high-rank integration nor a relative lower bound at that point.

## Two rank-two widths: exact same-history paired coefficient on invertible fields

Suppose \(D\) is invertible and the two rank-two choices are also \(\Gamma\)-invariant, with native \(\Gamma\) commuting with the quaternionic charge structure. In rank two each range has a single chirality. Let \(S=D^{-1}-1=iK\), \(\Gamma S\Gamma=-S\). Then
\[
 T=S(1+US)^{-1},\qquad \det(D_*)/\det D=\det(1+US).
\]
The first follows by expanding \(F+FA^{-1}F\) or applying the resolvent identity to \(D_*=1-LFL\); the second follows from \(\det D_*=\det(1-U)\det A\). The restricted odd matrix has zero diagonal in each rank-two block. If chirality agrees also its off-diagonal blocks vanish. Otherwise the off-diagonal quaternionic map has \(M^*M=\kappa^2 I_2\); the two singular values agree by charge. Consequently \(p_*/p_D=1+u_1u_2\kappa^2\) on the positive oriented branch, with \(\kappa=0\) for the equal-chirality case. The even star parity is important: it is the **odd-chirality projection** of \(T\) that is even under simultaneous reversal of \(u_1,u_2\), since \(\Gamma T(U)\Gamma=-T(-U)\).

Multiaffineness plus this parity proves an exact formula for the raw, chirality-odd corrected kernel on invertible fields:
\[
 p_*T_{\mathrm{odd}}=p_D\left[
 S+u_1u_2\left(\kappa^2 S+S P_1 S P_2 S+S P_2 S P_1 S\right)
 \right].
\]
The last two terms are obtained by the second resolvent coefficient. No positivity claim follows for their signed sum. Localizing the original gauge integral to an invertible, width-independent set, the matching normalizer is \(Z_0(1+u_1u_2 E_0\kappa^2)\). The normalized paired change of a literal signed reader is exactly \(u_1u_2\) times a quotient with numerator the original \(\operatorname{Cov}_0(\kappa^2,O)\) **plus** the expectation of the two transported source terms. These expectations are meant where both pieces are separately integrable (e.g. on a fixed positive gap set), otherwise keep the unsplit finite raw polynomial. Do not extend this even-only formula to a singular topological stratum by density: the general cofactor polynomial above applies there. Polarizing one width at a time therefore distinguishes a true individual source/contact response from an opposing-chirality mixed width, without changing the underlying gauge histories.

Exact rational companion checks the multiaffine pointwise Pf bodies, cofactor-aware restoration, opposing-chirality coefficient and the presence of raw two-leg contributions at zero Pf body. These are finite GW/skew fixtures, not an ambient physical sign result.
