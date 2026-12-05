# A09 exact ordinary axial selection in the canonical single-scale blocked source functional

Use the original adjoint overlap on the entire actual admitted massless trajectory. Input: the accepted all-field index in \(4\mathbb Z\) and [the original normalized full Majorana blocking](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/main/n1/research/overlap_adjoint_20261205/uv20_exact_blocking.md). The result is an identity on the same physical Haar fibers, not a change of kernel, retained variables, source normalization or admissibility.

## Fine contact subtraction, including actual kernel sectors

For the one full fine Majorana source exponential \(Z_U(\eta)\) at fixed gauge, the positive-exponent convention gives covariance in the source exponential \((CD)^{-1}=D^{-1}C^{-1}\). Let \(g=i\Gamma\). Define
\[
 \widehat Z_U(\eta)=e^{-\eta^TC^{-1}\eta/2}Z_U(\eta).
\]
On the invertible locus its covariance is \((D^{-1}-I)C^{-1}\), which is invariant under \(g\)-congruence by the exact overlap relation and charge compatibility. At a true zero mode, keep the full ordered kernel-saturation factor. On the invariant complement the same covariance identity holds. The contact subtraction's kernel terms vanish upon multiplying full source saturation and there is no mixed charge pairing. The kernel saturation transforms by \(\det(g|_{\ker D})=e^{i(\pi/2)\operatorname{index}D}=1\). Thus \(\widehat Z_U(g^T\eta)=\widehat Z_U(\eta)\) on **every** admitted field. There is no pointwise vacuum division at a singular gauge field and no exclusion of nonzero-index components.

## Deterministic contact at one canonical retained scale

The actual repeated block to \(b=3^j\) has mean \(b^{-1/2}Q_b\lambda\), exact \(Q_bC^{-1}Q_b^T=C_b^{-1}\), \(Q_b\Gamma=\Gamma_bQ_b\), and centered contact \(c_b=(1-b^{-1})/2\) in the source exponent. Hence, at any fixed output coarse gauge configuration and with any axial-invariant scalar gauge spectator, the **same** canonical blocked source polynomial takes the form
\[
 Z_b(\eta)=e^{\frac{d_b}{2}\eta^TC_b^{-1}\eta}\,\widehat Z_b(\eta),\qquad
 d_b=c_b+b^{-1}=\frac{1+b^{-1}}2 ,
\]
\[
 \widehat Z_b(\eta)=
 \int_{\operatorname{true\ Haar\ fiber}} W_\beta(U)\,
 \widehat Z_U\!\left(b^{-1/2}Q_b^T\eta\right)dU,\qquad
 \widehat Z_b(g_b^T\eta)=\widehat Z_b(\eta),\quad g_b=i\Gamma_b.
\]
This retains both AP arcs, all complete coarse Grassmann degrees, and all microscopic gauge-dependent transports. Unlike a general composite source, the single-scale bare contact is deterministic because of the **original** charge-coisometry. In particular the canonical \(Z_b\) obeys the exact identity
\[
 Z_b(g_b^T\eta)=e^{-d_b\eta^TC_b^{-1}\eta}Z_b(\eta).
\]
The identity itself remains well defined on physically empty or zero-body fibers. For mixed retained scales or literal gauge-dependent clover/other composite insertions, keep the actual fine and Gaussian mixed contacts inside the Haar fiber and transform every changed source; the single \(d_b\) formula must not be applied to those cross terms.

## Consequences and boundary of the result

At a positive finite partition, the formal connected function subtracts exactly the one quadratic deterministic contact, so **every connected pure single-scale gluino tensor of degree at least four** of the original block already obeys ordinary finite axial selection, with no interaction truncation or equality of coarse and fine Dirac operators. The two-point connected source matrix has the same selection after subtracting \(d_b C_b^{-1}\). In the usual matrix convention removing the charge factor, \(G_b=d_b I+S_b\) with \(S_b\) chirality-odd. Wherever \(G_b\) is invertible, its exact two-point inverse satisfies
\[
 \{\Gamma_b,G_b^{-1}\}=2d_b\,G_b^{-1}\Gamma_bG_b^{-1}.
\]
This is a statement about the inverse full connected two-point matrix, not an assertion that the canonical non-Gaussian coarse action is just a quadratic Ginsparg–Wilson action. The decontacted connected source functional is invariant; any formal Grassmann Legendre transform in invertible decontacted coordinates inherits that invariance. An actual local RG identification of that output, uniform mixed/composite Ward-source control and physical soft-branch selection are still needed for B08.5. The exact zero bare mass, the finite contact identity, and a formal Legendre argument alone do not supply that identification.

Exact rational source-polynomial replay: 121,848 checks, with 24 index-four block applications and 24 deliberately index-two negative controls (the latter fail the ordinary axial identity, as they must). It covers true kernel saturation algebra, deterministic contacts over multiple block dilations, and unchanged higher connected terms. These are finite algebra models, not evaluations of the interacting coarse Haar fiber.
