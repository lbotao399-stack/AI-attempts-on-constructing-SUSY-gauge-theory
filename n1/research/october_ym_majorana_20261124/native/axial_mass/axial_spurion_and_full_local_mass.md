# Native axial mass matching in the complete local action and at fixed physical resolution

24 November 2026. Both native actions use the same reconstructed continuum adjoint Dirac operator, physical Majorana source convention, and positive orientation at zero angles. All gauge expectations below are taken separately in the indicated original route. Let $m$ be its original scalar bare mass and let $p$ multiply the pseudoscalar mass insertion $\lambda^T C\gamma_5\lambda/2$ in the same units. Derivatives in $p$ in this note are evaluated at $p=0$. Write $q$ for the fine integer charge with $n_- - n_+=4q$, where $n_\pm$ are the two chiral zero-mode multiplicities. The exact physical source polynomial with its universal site contact removed is $Y_{q,m,p}$ in the [native convention](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/physical_gluino_block.md). Terms with external physical spinors transform on their original chiralities as well.

## An identity of the original measure, including its finite heat prescription

For nonzero real $m$ put $G=(\not D+m)^{-1}$ at a fine configuration. The chiral anticommutation of $\not D$ and $\gamma_5$ gives
$$
\gamma_5G+G\gamma_5=2mG\gamma_5G,\qquad
\partial_p(\not D+m+p\gamma_5)^{-1}=-G\gamma_5G .
$$
At $p=0$ the squared operator is $-\not D^2+m^2$. Its derivative is $2\gamma_5(\not D+m)$; the eigenvectors in every nonzero chiral pair give cancelling traces. The derivative of its heat trace is therefore $-2m t(n_+-n_-)e^{-tm^2}$. This is $O(t)$ as $t\downarrow0$, so none of the three subtracted divergent heat coefficients has a linear pseudoscalar variation. The original Majorana factor's $-1/4$ proper-time integral gives
$$
\partial_p\log\mathcal W(\not D+m+p\gamma_5)
=\frac{n_+-n_-}{2m}=-\frac{2q}{m}.
$$
The sign of the oriented Pfaffian is locally constant at nonzero real $m$, hence does not change this first logarithmic derivative. With the left-placement sign of the physical Gaussian source, its logarithmic derivative under $\eta\mapsto e^{t\gamma_5^T}\eta$ is minus one half of the contraction with $\gamma_5G+G\gamma_5$. Substitution gives, including the constant and all higher source coefficients,
$$
\left.\frac{d}{dt}Y_{q,m,0}(e^{t\gamma_5^T}\eta)\right|_{t=0}
       +4q\,Y_{q,m,0}=-2m\,\partial_pY_{q,m,p}.
\tag{1}
$$
This equality holds pointwise before any gauge integration. Insertions can be polarized to arbitrary original physical rows, with the derivative acting also on their two chiral components. At fixed cutoff the [gapped native bordered construction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/gluino_source_mass_endpoint.md) continues the unnormalized coefficients to $m=0$. Its extension in one pseudoscalar direction uses the same bounded perturbation of the lifted Dirac matrix, the analytically continued adjoint and local mass-dependent heat coefficients. The zero-mode contributions have their original exterior minors. Thus (1) at zero holds without inverting any physical body. The exact product gauge projection, all the covariant site coisometries, the $3^{-1/2}$ spinor scales, and the original sector-preserving integration commute with (1). This proves the identity at *every* finite blocking depth for the unnormalized full generating functional.

Equivalently for the retained-field density $Z_{q,m,p}$ use the actual operator on the left of the [native axial divergence identity, Section 2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/physical_gluino_block.md):
$$
\mathcal A Z=\partial_i\!\left[(\gamma_5\chi)^i Z+
\tfrac12(\gamma_5 C^{-1})^{ij}\partial_j Z\right],\qquad
(\mathcal A+4q)Z_{q,m,0}=-2m\,\partial_p Z_{q,m,p}.
\tag{2}
$$
The derivatives are the repository's left Grassmann derivatives. This statement is a linear identity of every density coefficient, valid at zero bodies and including the marked zero-mode-saturating channels. Sector summation retains the $4q$ term with its own weight.

## The scalar of an actual local output

When the scalar body is nonzero write $S=-\log Z$ locally. On the actual first-block identity coarse orbit, $q=0$; the normalized source-free lifted body is positive and the full real connected local action has the [native complete compact bound](../complement/native_real_compact_restoration.md). At zero original sources denote its degree-two and degree-four polynomials by $S_2=\chi^T C\bar D\chi/2$ and $S_4$. The complete second-degree part of (2), divided by $Z$, is
$$
\frac12\chi^T C\big(\{\gamma_5,\bar D\}-\bar D\gamma_5\bar D\big)\chi
 -\frac12(\gamma_5 C^{-1})^{ij}\partial_i\partial_j S_4
=2m\,\partial_p S_2 .
\tag{3}
$$
Indeed one Grassmann derivative of the exponential gives the first-degree vector $\gamma_5(1-\bar D/2)\chi$. Its contraction with the quadratic gradient gives the displayed anticommutator and quadratic product; the divergence of its degree-three part gives minus one half of the contracted quartic. Scalar terms of (2) cancel in degree two upon division by $Z$. No degree above four can enter this coefficient because $\mathcal A$ has order two. At all orders (2) still holds with the complete non-Gaussian action. The term $S_4$ is the actual alternating connected four-gluino vertex. The bare mass cannot be inferred from the raw coefficient of $S_2$ alone here.

On constant retained spinors at the identity coarse orbit of a cubic torus the scalar zero-momentum coefficient of $\bar D$ is the [actual C13 parameter](../extraction/native_full_real_extraction.md); by the transpose and permutation symmetries the whole constant block equals $s I$. Let $c_4$ be the $\gamma_5$ spin/color projection of the skew quadratic matrix of $(\gamma_5 C^{-1})^{ij}\partial_i\partial_jS_4$, **without** a prefactor $1/2$ in its representation $\chi^TC(\cdot)\chi$. Let $p_2$ denote the same projection of $\partial_p\bar D(0)$ at zero coarse momentum. The trace pairing is the existing normalized spin/color trace divided by twelve. Then (3) reads exactly
$$
                   2s-s^2-c_4=2m p_2.
\tag{4}
$$
All three measured coefficients belong to this *same complete gauge-integrated local output*. In particular the source-free massless running coefficient $s$ can be positive. At $m=0$ its exact necessary counterterm comes from $c_4$, with $s=1-\sqrt{1-c_4}$ on the small branch. Every contact and higher fermion term was included before taking the degree-two projection. The matching against the normalized pseudoscalar insertion furnishes the renormalization condition $(2s-s^2-c_4)/(2p_2)=0$ on the local action; it does not postulate $s=0$.

Here the normalization $p_2$ is genuinely invertible on a nonempty common chart. In fine mass units at flat links the coarse constant spinor is mapped to the normalized constant continuum spinor by the adjoint of the coarse row: the scalar weights sum to one, and the continuum-to-coarse dilation is the project's unitary one. Thus $B^\dagger B$ is identity on that subspace and the exact flat constant-mode Schur matrix is $2I-\tfrac43[(2/3+m)I+p\gamma_5]^{-1}$. Its scalar coefficient and pseudoscalar derivative are
$$
s_{\rm flat}(m)=\frac{3m}{1+3m/2},\qquad
p_{2,\rm flat}(m)=\frac{3}{(1+3m/2)^2}.
$$
The uniform weak-coupling comparison for $p_2$ can be made on a fixed complex two-mass polydisc around zero. The lifted operator changes by bounded multiplication $m+p\gamma_5$; choose its radius smaller than a quarter of the inverse lifted-gap bound. The positive-real squared operator admits the same sectorial continued form estimate as in [the proper-time coefficient proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/full_native_determinant.md). The extra heat coefficients are local polynomials in the bounded masses and curvature derived from the same scalar-principal-symbol heat parametrix; their mixed variation in two separated link slots vanishes. The reference inverse and every finite-range link perturbation, the separated response trace, and the local one-link proper-time comparison are therefore uniformly bounded on a smaller mass polydisc by the same estimates. Hence the support-cardinality construction and rough restoration retain their convergent bounds uniformly there. The gauge saddle and hard faces do not depend on either mass. On the complete identity fiber with no original source rows the entire quadratic correction to its flat value is $O(g^{5/8})$ in the rooted norm from the C11 GOOD integral, plus $O(e^{-c g^{-1/4}})$ from restoration; the gauge saddle at $v=0$ is zero. One can choose the approximate C12 saddle with zero value there by grouping its constant Taylor terms per output link before truncation. Any residual $O(e^{-cL})$ has the same absorbed effect. This comparison is for external $\chi$ coefficients, so every extensive field-independent mass-dependent scalar cancels. Cauchy's formula in the uniform $p$ disc gives the same order for the correction to the projected derivative on a smaller real $m$ interval. Thus $p_2$ is bounded below by a strictly positive constant independently of volume and weak positive $g$. The condition (4) distinguishes both signs of a small nonzero mass and has precisely its zero at $m=0$ on this interacting output.

## Fixed physical resolution with all original gauge fields integrated

Use physical mass units in this paragraph. The same linear identity holds after the full remaining gauge and Berezin integrations. One may project to the physical $q=0$ sector, or retain the anomaly term explicitly. To fix a nonzero physical matching response take the [native shell test](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/66f61922cbfe62278a5fe8db52358d8f3b21ca0a/n1/research/october_ym_majorana_20261124/native/band/physical_shell_legendre_mass.md) in the charge-zero sector. Let $F=B h(|\not D|)$ include both chiralities, with $B$ the fixed physical spin-independent local row having nonzero overlap at an allowed frequency $\mu$ and $h$ supported in $0<\mu_-<|\not D|<\mu_+$. Take the $\gamma_5$ spin/color trace of its two-source covariance. At $p=0$ the pseudoscalar derivative of the vacuum weight in this sector is zero. Charge and chirality intertwining of $F$ and $\gamma_5G\gamma_5=G^\dagger$ therefore give the derivative of this trace as
$$
-\left\langle\operatorname{Tr}
 F(m^2+|\not D|^2)^{-1}F^\dagger\right\rangle_{q=0,m}.
\tag{5}
$$
It is strictly negative. For $m=0$ the rows kill the kernel and the contraction on their shell is bounded. At each finite physical cutoff an open, positive-weight charge-zero set of arbitrarily small noncommuting periodic perturbations of identity lifts its constant Dirac kernel and preserves the nonzero shell overlap. The normalized interacting denominator in (5) is thus nonzero in both native actions including at zero mass. There is also a uniformly nondegenerate physical kinetic normalization. Use the sum over the two chiralities of the actual mixed shell responses in the cited source calculation, obtained by inserting $\not D/|\not D|$ on the opposite row and the indicated $\gamma_0$ pairing. Their traced positive size is
$$
\left\langle\operatorname{Tr} F|\not D|(m^2+|\not D|^2)^{-1}
F^\dagger\right\rangle_{q=0,m}.
$$
The absolute derivative in (5) divided by this kinetic coefficient lies in $[1/\mu_+,1/\mu_-]$ at every cutoff, by spectral order on the support of $F$. The two coefficients share their *actual* physical normalization, and no cutoff-uniform lower bound on the probability of an arbitrarily small flat neighborhood is invoked. Equation (1) says the ratio of the same two-source Ward response to minus twice the nonzero pseudoscalar response is exactly $m$ in physical units, with or without this common kinetic normalization, at every cutoff and after every physical blocking depth. Consequently its zero is identical at fixed physical resolution under refinement. The observable uses the original gauge-covariant Dirac spectral row with its fixed physical localization bound by finite wave propagation; it does not identify a UV lattice displacement with a fixed physical distance.

The unnormalized polynomial transport (1)–(2), the fixed-resolution full physical ratio (5), and the actual local first-step mass subtraction (3)–(4) have different existence hypotheses. A fiber with identically vanishing Grassmann body has no normalized logarithm and hence no coefficient $s$ of such a logarithm. Equations (1)–(2) remain valid there, including its nonzero saturated coefficients. On a later nonzero-body output (3) holds algebraically in its complete action when the logarithm is defined. Uniform locality of every actual later logarithm on a fixed physical RG trajectory is a separate C15/C17 statement and does not follow from these identities.
