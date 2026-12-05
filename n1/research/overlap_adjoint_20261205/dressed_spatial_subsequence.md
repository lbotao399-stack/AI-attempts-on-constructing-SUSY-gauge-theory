# Fixed-spacing massless source subsequences on two restricted algebras

Independent deduction for task #305. Checkout evidence through eb897e4b. The finite-volume normalizations, Berezin ordering, original half-normalized overlap D and charge conjugation C are those of sources20_temporal_forms.md. No score award.

## The original dressed fields

Fix the temporal period, lattice spacing and bare gauge coupling, and let all spatial periods tend to infinity. Use a bounded continuous local gauge function $B$. Each coefficient of each source row $f$ is a bounded continuous cylinder function on the fixed compact local link product, or its restriction to one common closed admitted support. Extend these rows by the spatial convention of [the finite source forms, §5](sources20_temporal_forms.md). Use the original complete massless functional, at zero external center field. For a stack F of 2k ordered rows, one has pointwise in every admitted gauge background

$$
\int d\lambda\ e^{\lambda^TCD\lambda/2}\prod_{i=1}^{2k}(f_iD\lambda)
 =\operatorname{Pf}(CD)\operatorname{Pf}\big[F(-DC^{-1})F^T\big].
$$

In the stated even temporal period the ordered reference factor Pf(C) is one. On invertible fields the covariance is precisely
$$
D[-(CD)^{-1}]D^T=-C^{-1}D^T=-DC^{-1},
$$
using the original identity $D^TC=CD$. On singular fields all rows on the left annihilate every zero mode, so integrating any zero-mode Grassmann coordinate yields zero. The right side vanishes there, including accidental zeroes. Since $\|D\|\le1$, the Gram estimate gives a bound by $\operatorname{Pf}(CD)\prod_i\|f_i\|_2$. Odd words vanish. No cutoffs or positive mass regulator enter this calculation.

Periodically extend the finite gauge fields to the countable infinite spatial link product on the thermal lattice. It is a compact metrizable space. Positive normalized massless vacuum gauge probabilities have a common weakly convergent spatial subsequence. For each fixed approximation order, the entries of $F(-D^{[p]}C^{-1})F^T$ are cylinder functions of fixed range once the torus is sufficiently large. Sources20_temporal_forms.md (33)–(34) gives
$$
\|D-D^{[p]}\|\le512(1023/1024)^p .
$$
In the fixed $2k$-row Pfaffian expansion, replacing a single factor at a time bounds the scalar Pfaffian difference by
$$
(2k-1)!!\, k [1+512(1023/1024)^p]^{k-1}
 512(1023/1024)^p\prod_i\|f_i\|_2
$$
for $k\ge1$. Thus every such reading with a bounded continuous local spectator converges along this same subsequence. Continuous coefficients defined only on the local admitted support can be extended to the compact local link product componentwise. The positivity of the gauge marginal yields convergence of all its local readings on the same subsequence.

The represented words form a graded algebra. Finite-box identities pass to the common limit for linear combinations and products of these generators, at all integer times and with their actual contacts. Gauge invariance, thermal translations and reflection covariance pass in the same way. For reflection write $M=C\gamma_4 r_\theta$ as in (10)–(16) of sources20_temporal_forms.md. The original identities give
$$
\overline{D(U^\theta)}M
  =C D(U^\theta)^\dagger\gamma_4r_\theta
  =M D(U).
$$
The reflected generators are once again dressed generators. No positive-time operator algebra or B02 reflection lower bound for the full source dictionary follows.

One may append up to three original undressed rows of a single chirality to any of these dressed words, in any order. On every singular configuration the number of independent null coordinates is a positive multiple of four (both chiral kernel dimensions are even and their difference is divisible by four). At most three insertion rows see the kernel; integration again gives zero. On every invertible configuration $D^{-1}=1+K$, with $K$ chirality odd. The raw–raw same-chirality contraction is $-C^{-1}$ on the chosen chirality, the raw–dressed and dressed–raw contractions are both $-C^{-1}$ and the dressed–dressed one is $-DC^{-1}$. Each is evaluated on its actual ordered rows. All remaining entries are bounded local functions or limits of such functions as above. The full Wick sum is bounded by $(2k-1)!!\prod_i\|f_i\|_2$. This gives simultaneous convergence for this vector space of words. Its mixed raw sector is not closed under multiplication. Four equally chiral raw rows first allow an index-four null-space saturation. The exact projected contribution is computed in chiral_terminal_zero_modes.md; no positive measure of that specific index-four stratum is asserted.

## A sharp spectral threshold

For a real exponent $\alpha>0$, test the original fine field with rows $f|D|^\alpha$, where $|D|=(D^\dagger D)^{1/2}$. These are spectral source insertions. No modification of the action or mass is involved. By normality, charge covariance of $|D|$ as in terminal_spectral_sources.md, and the same singular-field zero-mode count, every fixed-gauge word again equals its vacuum Pfaffian times the Wick Pfaffian with ordered covariance
$$
-|D|^{2\alpha}D^+C^{-1},
$$
where $D^+$ is the inverse on the orthogonal complement of the kernel and zero on it. On each singular block with singular value $s>0$ the covariance singular value is $s^{2\alpha-1}$; the value on the kernel is zero. For $\alpha\ge1/2$ the covariance thus has norm at most one. The full massless all-degree Gram bound holds with constant one in every box. Reflection of $|D|^\alpha$ follows by normality and the displayed reflection identity for $D$, since conjugation by the real orthogonal $M$ commutes with continuous positive functional calculus after the applied complex conjugation. This gives reflection covariance, without a lower bound on the physical reflected form.

For $\alpha>1/2$ the covariance multiplier $|z|^{2\alpha}/z$ extends continuously at $z=0$ by zero. Uniform polynomial approximation in $z,\bar z$ on the compact spectral circle, followed by the hopping approximation for D, therefore expresses all this algebra's readings on the same weak limit of gauge probabilities as above. At $\alpha=1/2$ this continuity need not hold. For that endpoint, first diagonally extract for a countable dense family of local gauge-coefficient polynomials and coordinate rows on all finite supports and for every finite ordered word, refining the previous gauge subsequence. Rational complex polynomials in the real and imaginary parts of link entries are uniformly dense on local link products. The Gram bound and multilinearity yield convergence for every continuous local test along the refined subsequence. Finite products, adjoints and translations of the input words remain within the test algebra. This endpoint result is stated for these dressed source insertions only, and does not identify the limiting endpoint multiplier with a continuous function of an infinite gauge history.

Sharpness for pointwise norm bounds comes from the thermal flat family in terminal_thermal_holonomy.md. With $0<\theta<\pi$, there is an invertible admitted field and a charged momentum $q=\theta/N$ with $D(q)=(1-\cos q+i\gamma_4\sin q)/2$. Its singular value is $s=\sin(\theta/(2N))$. For $0<\alpha<1/2$ the covariance norm is bounded below by
$$
[\sin(\theta/(2N))]^{-(1-2\alpha)} ,
$$
which is unbounded as $\theta$ decreases to zero at fixed N. The covariance is continuous at each chosen invertible field, its gauge weight and vacuum Pfaffian are strictly positive, and the strict inequalities therefore hold on positive-vacuum-probability open neighborhoods. This proves the threshold for a background-uniform (or essential-supremum) bound over all unrestricted unit source rows. No divergence of a normalized integral follows.

The full B07 test includes undressed opposite-chirality rows, their arbitrary products and the original B02 bound on the same spatial subsequence. Those conditions remain open. All deductions here use only the original finite source law.

OpenAI Codex ward_calibration_audit, derivation under Li Botao. The continuous-cylinder hypothesis was clarified during independent internal review.
