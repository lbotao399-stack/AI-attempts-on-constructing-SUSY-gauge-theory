# A soft mass subtraction from the full native axial transform

Use the two native actions separately, integral topological sectors at zero angles, periodic cubic lattices and the original physical normalization. The links and all original test sources are those of the [physical change of spacing](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/physical_gluino_block.md). We give a mass renormalization condition in the axial-breaking part of the **actual full local action**. It can be evaluated from one output at the given bare mass. At the first three-to-one step we prove a volume-uniform lower and upper mass response to both the fine mass and a direct additive counterterm in that output. Its massless identity holds on every subsequent physical gauge fiber as a polynomial identity before taking any logarithm.

## The axial transform of one entire output

For the parity-even retained density $Z$ use its physical Berezin Fourier polynomial
$$
Y_Z(\eta)=e^{\eta^T C^{-1}\eta/4}\int d\chi\,Z(\chi)e^{\eta^T\chi}.
$$
Any original source marks remain arguments of this map. Write $R=i\gamma_5$ and define $\mathcal A Z$ by replacing $\eta$ with $R^T\eta$ in $Y_Z$ and rotating all original gluino source slots by their own $R$. This operation and its inverse exist coefficientwise even with zero vacuum weight. Twice rotating gives fermion parity and hence the identity on the simultaneous even algebra. Since $R^TC R=-C$, the very same operation is the site Gaussian
$$
 (\mathcal A Z)(\chi')=\frac1{\operatorname{Pf}(C)}\int d\chi\,
 e^{-(\chi'-R\chi)^TC(\chi'-R\chi)/2}Z(\chi),
 \tag{1}
$$
with the stated original-source rotation understood. Indeed its ordinary Fourier transform is $e^{-\eta^TC^{-1}\eta/2}$ times the ordinary Fourier transform of $Z$ evaluated at $R^T\eta$. Multiplication by the prescribed physical contact recovers the definition.

Let $Z_m$ be the genuine compact output at fine bare mass $m$. At each invertible fine field the physical Majorana weight is even in $m$ and the original massive covariance at $-m$ is the covariance at $m$ with $R$ on both physical spinor slots. The original common heat subtractions are even, the complex kernel multiplicity is divisible by four, and the bordered minors extend through zero. This proves $\mathcal A Z_m=Z_{-m}$ separately on every sector, then under arbitrary compact pushforward. Equivalently at zero the continuous axial phase under this discrete rotation is $e^{-2\pi i q}=1$ at every integer charge $q$. Each later normalized Gaussian and its physical contact removal intertwine the rotation by the exact substitution $\eta\mapsto Q^T\eta/\sqrt3$. Arbitrary original source marks and subsequent conditioning on gauge links preserve the equality. [Fine massive source continuation, §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/gluino_source_mass_endpoint.md) · [Exact multiscale identity, §5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/physical_gluino_block.md)

Whenever both the original and transformed lifted bodies are nonzero, let $S(Z)=-\log[Z/Z(0)]$ in the complete source algebra, restoring the extensive scalar separately when required. Use the difference
$$
 S^-(Z)=\tfrac12\{S(Z)-S(\mathcal A Z)\}.
 \tag{2}
$$
It changes sign under the physical axial operation on the full density. Together with the half-sum it recovers the original complete action exactly. The half-sum and half-difference can equivalently be regarded as the even and odd functions of the **two-point orbit of this density**. The transform on densities need not preserve pointwise products of actions. For $Z_m$, (2) is precisely the coefficient part odd under the physical mass spurion. This defines the explicit axial-breaking interaction, and does not discard the axial-even induced scalar of the raw action. Extract the coefficient of the local $\sum_x\chi(x)^TC\chi(x)/2$ in (2) with the actual lattice zero-momentum spin/color scalar test of [the first-step normal form](../extraction/native_full_real_extraction.md). The test is the trace of the zero-momentum quadratic matrix divided by 12 at identity coarse links; equivalently perform it at every gauge transform of identity on the corresponding transported constant test rows. This is a gauge-invariant renormalization prescription on the actual action. It includes the higher operators through (1).

## The true fine mass perturbation

At the physical identity coarse fiber in weak coupling both signs of $m$ give full bounded local logarithms on a common volume-independent complex disk $|m|<r$ for some $r>0$. We detail the needed local estimates. In fine units the analytic objects in the native connected expansion use $G_m=(L_f+m)^{-1}$ and $D_m=2-(4/3)BG_mB^\dagger$. Reduce $r$ so that $r\sup\|L_f^{-1}\|<1/4$ in the larger reconstruction chart (also after the exponential spatial conjugation used there). The resolvent series gives the same two-leg localized estimates uniformly on this disk. At real $m$, the proper-time squared lift has the extra coefficient $m(L_f+L_f^\dagger)+m^2 I$ with $L_f+L_f^\dagger=(4/3)B^\dagger B$. Use this expression holomorphically with $m$ complex. The first added term is a bounded smoothing kernel with the same two local rows, and the scalar term is tracked by $e^{-m^2t}$. For positive heat times above one the original uniform heat gap persists on a smaller mass disk by bounded perturbation of the real gapped reference and the weighted semigroup bound. For short times the three full original heat subtractions are $a_0 t^{-2},-m^2 a_0t^{-1},a_4+m^4 a_0/2$. The difference from the continuum massive squared operator remains the original smooth lifting terms plus the displayed linear smoothing term. Duhamel with this trace-class localized perturbation is integrable at zero after the same subtractions. For mixed separated supports the resolvent Neumann series with two separated legs in the [native cardinality bound](../small_field/native_cardinality_atoms.md) converges with the same smaller margin by the uniform weighted massive gap. For neighboring supports use the identical massive proper-time differences; the extra local rows and bounded disk above give uniform per-cell estimates. Thus all scalar and exterior atom bounds hold on a fixed smaller disk.

The real gauge saddle, affine whitening, rough halo and all true Haar indicators are independent of $m$. Subtract the scalar heat value and retained quadratic at the gauge saddle in each fiber. Their remaining increments in the [GOOD expansion](../small_field/native_good_field_integration.md) use only the uniform atom bounds just checked. The [full compact restoration](../complement/native_real_compact_restoration.md) majorizes the residual activities absolutely, with the real Gaussian coming from the unchanged gauge action; no complex physical Pfaffian is used as a probability. This yields a holomorphic full logarithm after its nonvanishing scalar references are factored. At zero original sources and retained radius two the difference of all its positive-degree coefficients from their saddle values has rooted norm
$$
 C\{g^{5/8}+g^{7/8}+e^{-c g^{-1/4}}\}.
 \tag{3}
$$
In root frames with marked sources, their complete center quadratic is extracted as in the cited good integration. The scalar and source norms at either sign have the bounds proved there. Real links may vary over its fixed small coarse chart. At its identity the gauge saddle is the identity, independently of $m$; the flat zero mode obeys $Bw=w_{\rm sites}$ and $B^\dagger w_{\rm sites}=w$ by the radial partition of unity in coarse units.

Write $s(m)$ for the scalar of the raw full quadratic there. Its flat saddle value is $2-4/(2+3m)=6m/(2+3m)$. The mass defined by (2) is consequently
$$
 \frac{s(m)-s(-m)}2=
 \frac{12m}{4-9m^2}+m E_g(m),\qquad
 \sup_{|m|\le r/2}|E_g(m)|\le C_r g^{5/8}.
 \tag{4}
$$
Indeed the scalar projection has volume-uniform norm in (3), and Cauchy on the disk bounds the divided difference of its holomorphic error by the displayed constant. This is a response to the actual bare insertion $mI$ in the fine Dirac operator, with the native massive heat prescription. For real $|m|\le r/2$ reduce $r,g$ once so the ratio in (4), including its derivative at zero, lies between two positive constants independent of volume. The only zero in this interval is $m=0$. The factor three at $g=0$ is the conversion from fine to coarse Dirac units. Source and kinetic field rescalings by finite nonzero factors cannot move this zero.

An independent observable uses a single original gauge-covariant radial row $B_i$: vary the original Dirac operator by $u B_i^\dagger B_i$, take the normalized log-partition derivative at $u=0$, and take its root color and spin trace. This equals
$$
 \frac m2\left\langle\operatorname{Tr} B_i
  (\not D_f^\dagger\not D_f+m^2)^{-1}B_i^\dagger\right\rangle_m
$$
for $m\ne0$. The original positive law, finite-rank susceptibility lower bound and kernel saturation give it the strict sign of $m$ and the same unique zero at every finite cutoff, including untouched original-source insertions in its exact transport rule. [Gauge-invariant nonperturbative condition and explicit bounds](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/research/october_ym_majorana_20261124/native/local_scalar_mass.md) If one uses a strictly positive physical subtraction frequency, the independently normalized two-original-row Legendre ratio obeys $\mu/\mu_+\le m_{\rm sub}/m\le\mu/\mu_-$ with its actual shell tests and physical Dirac units. [Physical shell mass subtraction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22d8f300294a4ee72b88d5e1d6de507bd86e5c4e/n1/research/october_ym_majorana_20261124/native/band/physical_shell_legendre_mass.md)

At zero mass (2) vanishes as an entire action on every fiber with a logarithm at every depth. On body-zero sectors the stronger unnormalized equality holds, including the highest source-saturated terms. Along $m=0$ its local symmetry-breaking interaction is the zero element in every retained norm, irrespective of fiber conditioning. This fixes an explicit symmetry-breaking soft scalar in this subtraction scheme. The raw local quadratic of $S(Z_0)$ has a different scalar, strictly between positive multiples of $g^2$ at the first step; its symmetry-fixed contribution is supplied by the contracted quartic in the continuous Ward identity. Uniform locality of the **whole** interacting action at arbitrary later depth and physical infrared bounds for every retained source still require the other multiscale estimates. Equations (1)–(4) do not invert the contact-removed covariance or divide by a zero physical vacuum coefficient.

[Independent local counterterm calibration and action-coordinate inverse](local_counterterm_response.md)
