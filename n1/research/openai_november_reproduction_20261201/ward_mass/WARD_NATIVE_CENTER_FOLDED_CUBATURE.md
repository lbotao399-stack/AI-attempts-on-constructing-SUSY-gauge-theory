# Center-conditioned native two-link marks and folded quaternion cubature

Freeze the actual exterior of two active neighboring links and use the same two-link native Wilson block WARD_NATIVE_TWO_LINK_STAPLE_VMF. Its positive gauge density is
\[
   \exp(h\cdot q+k'\cdot r+Jq\cdot r)\,d\sigma(q)\,d\sigma(r)
\]
after rotation of the second quaternion by its actual transport. There is no flat-exterior, seam-alignment, small-staple or independent-link assumption. The undivided original oriented AP Majorana vacuum, both native source leaves and all marked contractions remain the observable. This construction applies to genuine native endpoint samples or to a final true conditional block Gibbs update whose original path weight is fixed before the update. A likelihood that depends on the changed pair must instead be included in the mark.

## Four binary weights, one fermion chart

For projective representatives \(u,v\) write \(q=\epsilon u,\ r=\eta v\), where \(\epsilon,\eta\in\{\pm1\}\). With \(H=h\cdot u,\ K=k'\cdot v,\ T=J u\cdot v\), the true center-label density conditional on \(u,v\) is proportional to \(e^{H\epsilon+K\eta+T\epsilon\eta}\). Use the original exact block draw and merely forget the labels if actual projective samples are needed; the projective pair is not sampled independently. The exact normalization is \(2D\) with
\[
 D=e^T\cosh(H+K)+e^{-T}\cosh(H-K).
\]
The three nontrivial character means \(m_{10},m_{01},m_{11}\) are respectively
\[
 D^{-1}\big[e^T\sinh(H+K)+e^{-T}\sinh(H-K)\big],\quad
 D^{-1}\big[e^T\sinh(H+K)-e^{-T}\sinh(H-K)\big],\quad
 D^{-1}\big[e^T\cosh(H+K)-e^{-T}\cosh(H-K)\big].
\]
Use \(m_{00}=1\) and character addition modulo two. Even when both explicit exterior fields vanish, \(\mathbb E\epsilon=\mathbb E\eta=0\) but \(\mathbb E(\epsilon\eta)=\tanh T\), demonstrating the coupling independent labels would miss.

The original adjoint Wilson hopping and precision depend only on \(\operatorname{Ad}u,\operatorname{Ad}v\), so they, their signed vacuum and Pfaffian cofactors are identical on all four labels, including at a Pfaffian zero. This is a statement about the undivided polynomial with its original common orientation, not about fieldwise determinant square roots. Write the linear left and right clover coefficients in the finite character basis, \(L=\sum_\alpha\chi_\alpha L_\alpha,\ R=\sum_\gamma\chi_\gamma R_\gamma\). Each leaf has a sign determined by its actual link incidences, with \(\epsilon^{-1}=\epsilon,\eta^{-1}=\eta\); in particular a leaf using the shared plaquette can carry index \(11\). With \(K_M\) denoting the oriented two-source Pfaffian cofactor bilinear, the exact raw center mean is
\[
  \bar F(u,v)=\sum_{\alpha,\gamma}m_{\alpha+\gamma}\,K_M(L_\alpha,R_\gamma).
\]
Apply the original AP transport, spatial/origin summation and spin projectors in these same bilinears. Additional native contacts can be kept by explicit character expansion; a contact cannot simply be declared center-even. At nonsingular selected anchors the cofactor bilinear is assembled from one common oriented factorization plus all live source columns together; at zeros use the undivided bordered extraction. Thus there is one precision assembly, one oriented vacuum and one selected factorization, not four full label re-factorizations. Up to four right parity classes per source may still be needed. The saving is in shared expensive precision/factorization work; no claim of fourfold end-to-end throughput.

For any raw vector \(F=\sum_\alpha f_\alpha\chi_\alpha\), the exact removed conditional covariance is
\[
  \operatorname{Cov}_{\mathrm{labels}}(F)=
  \sum_{\alpha,\gamma}(m_{\alpha+\gamma}-m_\alpha m_\gamma)
                   f_\alpha f_\gamma^T.
\]
Outputting \(\bar F\) retains the original mean and removes exactly this contribution, not the projective/exterior covariance. Using the product of these separately averaged vectors in the direct Ward product requires independent histories as before. No sample-dependent normalization is introduced. If deciding whether to evaluate every parity channel, a certified alternative is to use the dominant label \(s_*\) only with deterministic conditional contrast error
\[
  |\bar F_v-F_v(s_*)|\le
  \frac{\sum_{s\ne s_*} e^{-g_s}\,|F_v(s)-F_v(s_*)|}
       {1+\sum_{s\ne s_*}e^{-g_s}},
\]
where \(g_s\) is the exact exponent gap and the differences may be bounded outward independently. Compute this in the actual signed raw contrast scale. For example choose signs so \(H,K\ge |T|+A\), \(A>0\); the gaps from \(++\) then give omitted probability at most \(2e^{-2A}+e^{-4A-4|T|}\). This is an error tube, not unconditional unbiasedness or evidence about typical fields. Keep exact sums if it is not affordable in the target scale.

## Half-range radial folding of the true one-link conditional

After the first full quaternion is drawn from its exact marginal, the second's conditional field is \(w=k'+Jq\), not \(k'\). Put \(\rho=|w|\) and use \(r=(z,\sqrt{1-z^2}\,n)\) in that actual conditional frame. The original full one-link cubature bounds the complete contact-free source mark by degree 14 and the undivided vacuum by 12. Project into even and odd under \(r\mapsto-r\) without changing \(q\). After full azimuth and polar average, all surviving transverse degrees are even; therefore the even part is a polynomial \(p_e(y)\) of degree at most 7 in \(y=z^2\), and the odd part is \(z p_o(y)\) of degree at most 6 in \(y\). At \(\rho=0\) the odd integral is exactly zero. At \(\rho>0\), use the positive radial measures
\[
 \begin{split}
  d\nu_e(y)&= \frac{2}{\pi Z(\rho^2)}
       \cosh(\rho\sqrt y)\,y^{-1/2}(1-y)^{1/2}\,dy,\\
  d\nu_o(y)&= \frac{2}{\pi Z(\rho^2)}
       \sinh(\rho\sqrt y)\,(1-y)^{1/2}\,dy,\qquad 0<y<1.
 \end{split}
\]
Then the exact conditional mark is \(\int p_e d\nu_e+\int p_o d\nu_o\). The odd integral includes only one power of \(z\) in the original odd polynomial; at a positive Gaussian node divide the angular-averaged odd mark by \(\sqrt y\) to evaluate \(p_o\). This is a radial coordinate, not a vacuum division. Its nodes are strictly interior. The moments of \(\nu_e,\nu_o\) are respectively the original normalized \(z^{2j}\) and \(z^{2j+1}\) tilted moments, calculated with the same vMF derivative series through order 15 for these rules. The odd moment Hankel should first be rescaled by \(\nu_o([0,1])\) if enclosing nodes near \(\rho=0\); retain its quantitative factor in the signed sum. No uniform bit-conditioning statement is needed.

Each parity needs only four positive Gaussian radial nodes. For the even part use 15 uniform azimuths and 8-point Gauss–Legendre in the transverse polar coordinate; for the odd part the original projected polynomial has degree at most 13, so 14 azimuths and 7 Gauss–Legendre nodes suffice. The two radial node sets need not coincide. Costs are at most 480 distinct quaternion geometries for known center-even marks, 392 for known odd marks, or 872 when both parity contributions are needed, versus the 960 all-parity native point rule. For the pure vacuum use 13 azimuths and 7 Gauss–Legendre nodes, at most 364 geometries. At every geometry the antipodal orientation, if needed to extract a parity, reuses its precision and factorizations, or the parity source coefficients directly; these are counts of expensive distinct gauge geometries, not an assertion about node conditioning or how many source RHS survive. Odd and even angular weights must not be freely reused across radial laws. Generic additional differentiated marks may have larger degree, and require a fresh count.

If forgetting also the first label, the second conditional is a **mixture** over the first label \(\epsilon\), with weights proportional to
\[
   e^{\epsilon H} Z(|k'+J\epsilon u|^2).
\]
For each branch use its own field and the associated folded inner rule. This identity follows by integrating the full second quaternion before conditioning on the projective first; it is not independent projective quadrature, and loses no sign or factor of the actual seam. On an exact full block sample, the cheaper simultaneous two-label estimator above operates at the sampled pair without this nested cubature.

No argument here shows reduced variance per wall time on actual interacting exteriors, the integrated heavy sign or a score-gate change. The replay certifies two-bit characters and covariance, folds exact sphere polynomial moments under a finite rational Taylor representation of the two radial tilts, and verifies the distinct geometry budgets.

The companion passed 3,680 exact rational checks.
