# Whole-color center projection of complete native two-clover marks

In the original pure-Wilson sampling law, fix the exterior fundamental signs and all adjoint links, retaining the true AP seam and original orientations. Disintegrate each remaining SU(2) link into a fixed lift \(u_e\) of its adjoint image and a fair central sign \(\sigma_e\). Use this as an exact conditional projection of raw marked integrals, not as an approximation or a replacement for the Pfaffian-weighted gauge law.

## A positive law allowing many center signs at once

Form the link graph by joining distinct links that occur on a common elementary plaquette. Each link lies on six faces and each such face has at most three other links, so the degree is at most 18. A deterministic greedy coloring uses at most 19 colors. Choose any color class \(I\), leaving all other signs and every adjoint link unchanged. Every face contains at most one selected link. Thus under the exact pure-Wilson conditional gauge law, selected signs are independent with
\[
 \Pr(\sigma_e=\pm1\mid\mathrm{exterior})=\frac{e^{\pm h_e}}{2\cosh h_e},\qquad
 h_e=\beta\sum_{p\ni e}\tfrac12\operatorname{ReTr}(u_{\partial p})
                    \prod_{f\in\partial p\setminus\{e\}}\sigma_f .
\]
Signs on inverse orientations enter the same way (\(\sigma_e^{-1}=\sigma_e\)). Seam navigation changes the original geometry of a face but not this rule. A color class of size at least \(4N^4/19\) exists. For time/space periodic finite volumes with standard distinct plaquette links, this is a genuine exact same-history conditional, not independent sampling of discarded plaquettes or unrelated exteriors.

## No new Majorana factorization and a necessary correction to averaging source maps

The original Wilson–Majorana precision acts on adjoint links. Its oriented Pfaffian, inverse and undivided cofactors are identical for all these selected lift signs, including through singular fields. A native local fundamental plaquette clover source is linear in its signed leaf contributions, so each full separated source decomposes as \(L=L_0+\sum_{e\in I}\sigma_e L_e\), \(R=R_0+\sum_{e\in I}\sigma_e R_e\). Full origins, leaf signs and native projector factors are still in \(L,R\). This decomposition is for the actual fundamental-leaf source definition; if a more complicated source sees more signs per leaf, expand it to its actual monomials rather than reuse a linear tape. It does not assert that the clover itself is center-blind.

Write \(\mathcal B(L,R)\) for the correctly oriented undivided two-source contraction on this fixed adjoint configuration. It is bilinear, also at Pfaffian zeros, and any required external conjugation is included in the source convention (center signs are real). With \(\mu_e=\tanh h_e\),
\[
 \mathbf E[\mathcal B(L,R)\mid\mathrm{exterior}]
 =\mathcal B\Big(L_0+\sum_e\mu_e L_e,\ R_0+\sum_e\mu_e R_e\Big)
       +\sum_e(1-\mu_e^2)\mathcal B(L_e,R_e).
\]
This contact between the two source tapes is **from the same random link**. Averaging each source then contracting would drop it, even at zero staples. In regular solves the vacuum is shared; near Pfaffian zeros evaluate the same cofactor bilinear by undivided arithmetic. If source/sink time supports are disjoint sufficiently that no link can occur on both tapes, the correction vanishes exactly for that pair of origin and lag. For the native one-plaquette leaves at \(N=36\), every link in a clover at clock \(t\) has base clock in \(\{t-1,t,t+1\}\) modulo 36. At lags 11, 12 and 13 those two allowed bands are disjoint, even across the AP seam. For that complete heavy stencil, the conditional two-clover mark is therefore exactly the old cofactor contraction with each source tape averaged once; the displayed correction is needed only if other chosen source supports can share a selected link.

In transformed centered sign variables \(\xi_e=\sigma_e-\mu_e\), any component of the mark has the finite expansion \(F=\bar F+\sum_e a_e\xi_e+\sum_{e<f}a_{ef}\xi_e\xi_f\) (reduce \(\sigma_e^2=1\) first). With \(v_e=1-\mu_e^2\), conditional covariance of a real oriented vector is exactly
\[
 \sum_e v_e a_e a_e^T+\sum_{e<f}v_ev_f a_{ef}a_{ef}^T .
\]
Distinct square-free centered monomials are orthogonal by independence. Thus exact projection removes this positive covariance term; it may be small in stiff center sectors and does not remove exterior variation or original path weight variance. If combining with the two-history U-statistic, use distinct original histories, and apply the projection in each history's own valid conditional (e.g. its final genuine center color refresh with the inherited pre-update weight). The projection of a nonlinear same-history Pf-normalized ratio would not be this rule.

The 19,438-check exact replay covers color independence, first and repeated-sign source terms, and conditional vector covariance using positive rational sign fields on even and odd periodic toy lattices. There is no original ensemble sign/determination or score increase in this compiler.
