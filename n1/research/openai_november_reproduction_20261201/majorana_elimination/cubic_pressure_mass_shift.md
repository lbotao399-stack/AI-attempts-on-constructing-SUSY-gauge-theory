# The additive Wilson mass in four signed vacuum pressures

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14/C18, [Issue 107][issue]. Input `e715e8e0e6d7454dd1d20c1d1c8f2a8b97fe363d`. The November [massive-QCD integrated norm][qcd] and [chiral SU(5) normalized insertion][su5] are implemented here through the [previous signed Majorana pressure estimates][running]. The result uses the original untwisted action, periodic spatial axes and antiperiodic spin time seam.

Let $c(m)$ be the first curvature coefficient of the pressure at bare mass $m$, given by [the spin trace integral (2)][pressure]. Let $F(m)$ be the infinite-volume flat log Pfaffian per site and $\alpha_*=2G_0+4I_W$ the [thermal Wilson Schur coefficient][schur]. The same $\alpha_*$ occurs in the [ordered Ward mass][ward]. We obtain

$$
 c'''(m)=-\frac{18\alpha_*}{\pi^2}\log(1/|m|)+O(1),\qquad
 c-4\alpha_* F'\ \in C^3\text{ across }m=0.                              \tag{1}
$$

In particular $c$ is twice continuously differentiable at zero and its third derivative there does not exist as a finite number. The factor four agrees with $g^2=4/\beta$ in the thermal mass convention.

## Extracting the singular term

Use $dp=d^4p/(2\pi)^4$ on the periodic momentum cube. In the free Wilson symbol let $W(k)$ be the sum of $1-\cos k_\mu$ over the four axes, $\widehat k^2=2W(k)$ and $\Delta=W(k)^2+\sum_{\mu\;\mathrm{axes}}\sin^2k_\mu$. Thus $G_0=\int dk/\widehat k^2$ and $I_W=\int dk/\Delta$. For the free inverse $S(p)$, second hopping vertex $H_\mu(p)$ and midpoint vertex $X_\mu(p+k/2)$ use the matrices of [equation (2)][pressure]. At $m\ne0$, $\partial_m^j S=(-1)^jj!S^{j+1}$. In $c'''$, place the three derivatives on each propagator in turn. Exchanging $(p,k)$ with $(p+k,-k)$ and cycling the spin trace gives the same integral for the two single-leg placements of the bubble. Their sum and the differentiated tadpole give

$$
 -36\int dp\,\operatorname{Re}\operatorname{tr}_{\rm spin}\!\left\{S(p)^4
 \left[ G_0\sum_{\mu\;\mathrm{axes}}H_\mu(p)
 +2\int\frac{dk}{\widehat k^2}\sum_{\mu\;\mathrm{axes}}
 X_\mu(p+k/2)S(p+k)X_\mu(p+k/2)\right]\right\}.                                 \tag{2}
$$

The other two derivative placements contain $S^3,S^2$. With $|p|$ the periodic distance to zero, $\|S(p)\|\le C/(|p|+|m|)$ near zero. The mixed terms have an integrable majorant proportional to $|p|^{-3}|p+k|^{-2}|k|^{-2}$ and its exchanged form. Indeed the three factors belong on their respective tori to $L^{5/4},L^{5/3},L^{5/3}$, and the sum of reciprocal exponents is two.

At $m=p=0$ the first term of the bracket is $4G_0I$. For the second, $X_\mu(k/2)=\gamma_\mu\cos(k_\mu/2)-iI\sin(k_\mu/2)$, where the $\gamma_\mu$ are the four Euclidean Clifford matrices. Reflection $k\mapsto-k$ cancels the terms odd in $k$. The even part of $X_\mu S(k)X_\mu$ is the scalar $(W\cos k_\mu-\sin^2 k_\mu)/\Delta$ times $I$, by the Clifford anticommutator. Its sum over axes is $(4W/\Delta-1)I$. The entire bracket at zero equals

$$
 \left[4G_0+2\int\frac{dk}{2W}\left(\frac{4W}{\Delta}-1\right)\right]I
 =(2G_0+4I_W)I=\alpha_* I.                                               \tag{3}
$$

For $r=|p|+|m|\le1/2$, the bracket in (2) differs from (3) in operator norm by at most $Cr(1+|\log r|)$. On $|k|\le2r$, apply Hölder with exponents $3/2,3$ to $|k|^{-2}$ and $|p+k|^{-1}+|k|^{-1}$. Their norms are at most $Cr^{2/3}$ and $Cr^{1/3}$. On the complement the resolvent identity bounds the inverse difference by $Cr|k|^{-2}$ since the symbols differ by $Cr$ and $|p+k|\ge|k|/2$. Both vertex differences cost $C|p|$. The radial integral with the gauge denominator then costs $Cr(1+|\log r|)$. The tadpole is smooth in $p$.

The flat pressure derivative is $F'(m)=(3/2)\int dp\,\operatorname{Re}\operatorname{tr}_{\rm spin}S(p)$, from three colors and the Majorana half determinant. Hence $4\alpha_* F^{(4)}(m)=-36\alpha_*\int dp\,\operatorname{Re}\operatorname{tr}_{\rm spin} S(p)^4$. Subtract it in (2). The resulting integrand near zero is bounded by $Cr^{-3}(1+|\log r|)\le C|p|^{-7/2}$. This and the mixed-term majorant give a common finite two-sided limit by dominated convergence. Lower derivatives through order two are continuous by the corresponding integrable resolvent bounds. Applying the fundamental theorem of calculus across zero gives the $C^3$ assertion.

On $2|m|<|p|<1$ the difference between the lattice inverse and the massless continuum inverse is bounded by $C(1+|m|/|p|^2)$, by the resolvent identity and the quadratic Wilson remainder. The fourth power of the continuum inverse is $I/|p|^4$. The fourth-power difference integrates to $O(1)$ by telescoping the four factors. The inner ball $|p|\le2|m|$ costs $C|m|^4/|m|^4$, and the region $|p|\ge1$ costs a constant. The area of the unit three-sphere is $2\pi^2$, so

$$
 \int dp\,\operatorname{Re}\operatorname{tr}_{\rm spin} S(p)^4
 =\frac{4\cdot2\pi^2}{(2\pi)^4}\log(1/|m|)+O(1).
$$

Equations (2)–(3) now give (1). Three integrations yield

$$
 c(m)=c(0)+mc'(0)+\tfrac12m^2c''(0)
       +\frac{3\alpha_*}{\pi^2}m^3\log|m|+O(|m|^3).                     \tag{4}
$$

## Four full dynamical pressures on the original thermal lattice

Let $N$ be the period, $3\mid N$, $V=N^4$ and $\beta=4\log N$. At each mass $m$, let $Z_m$ be its original signed partition, $p_m(I)$ its own flat Pfaffian and $Z_{\rm g}$ the pure Wilson partition. Fix the first mass $m$ to be either zero or $-12/(25\beta)$. For every $u\to0$ with $u\ge\beta^{-1/360}$ and $3u\le1/2592$ eventually,

$$
 \lim_{N\to\infty}\frac{\beta}{Vu^3\log(1/u)}
 \log\left[
 \frac{Z_{3u}}{p_{3u}(I)Z_{\rm g}}
 \left(\frac{Z_{2u}}{p_{2u}(I)Z_{\rm g}}\right)^{-3}
 \left(\frac{Z_u}{p_u(I)Z_{\rm g}}\right)^3
 \left(\frac{Z_m}{p_m(I)Z_{\rm g}}\right)^{-1}
 \right]=-\frac{18\alpha_*}{\pi^2}.                                     \tag{5}
$$

The scaled logarithm $\beta V^{-1}\log[Z_m/(p_m(I)Z_{\rm g})]$ equals $c(0)$ with error at most $C_b\beta^{-1/120}$ at the first mass by [the running signed bound (1)][running], taking $12/25<b<77/100$. At $u,2u,3u$ the two Jensen bounds in [the simultaneous estimate (1)][sim] give the respective $c$ values with errors at most $C_b\beta^{-1/60}\log^{14}\beta$. Since $u^3\ge\beta^{-1/120}$, their combined error divided by $u^3\log(1/u)$ tends to zero. The weights $(-1,3,-3,1)$ annihilate the degree-two Taylor polynomial at $0,u,2u,3u$. Applied to $m^3\log |m|$ with value zero at zero they give $6u^3\log u+(27\log3-24\log2)u^3$. Equation (4) proves (5) for either first mass.

## Three valence insertions on a fixed signed sea

For $0<b<77/100$ and any nonnegative $\rho_N\to0$, take a signed sea mass $-b/\beta\le m\le\rho_N$ inside the bare cap. For positive valence mass $\beta^{-1/80}\le u\le1/2592$, the original normalized sea expectation obeys

$$
 \frac{\beta}{V}\left\langle\partial_u^3\log\frac{p_u(U)}{p_u(I)}\right\rangle_m
 =c'''(u)+O_b(\beta^{-1/16}\log^{15}\beta).
$$

Indeed the third derivative of the hop-length $n$ log coefficient costs $C n^2 e^{-un/5}$. Take $L=\lceil200\beta^{1/80}\log\beta\rceil$. The interacting tail after multiplication by $\beta$ costs $C_b\beta(1+u^{-3})e^{-uL/10}$, and the stationary Gaussian Hessian tail costs $C(1+u^{-9})e^{-uL/10}$. The three link derivatives in the Taylor estimate are unchanged. In [the local covariance and Taylor bound (4)][sim] the three mass derivatives give $C_b[\beta^{-1/4}L^{15}+\beta^{-1/2}L^{17}\log(2+\beta)+\beta^{-1/2}L^{13}]$. The largest power is $-1/4+15/80=-1/16$. Local uniform convergence at each $u>0$ differentiates the infinite Gaussian hop series three times. Dividing by $\log(1/u)$ as $u\to0$ recovers the same coefficient as (5), with all three insertions on one fermion loop. Equation (5) also retains the change of the sea between its four evaluations.

## The full three-insertion response on a positive sea

Take $u\to0$, $u\ge\beta^{-1/80}$ and eventually $4u\le1/2592$. On the positive sea at mass $v$, write $A=\log p_v(U)$, with primes denoting derivatives in $v$ at fixed links. The Wilson inverse has singular floor $v>0$. Differentiating the full finite-volume partition gives

$$
 \partial_v^3\log Z_v=\langle A'''\rangle_v
 +3\operatorname{Cov}_v(A',A'')+\langle(A'-\langle A'\rangle_v)^3\rangle_v .
$$

In the next integral $v=u+t_1+t_2+t_3$, so all sea and valence masses coincide. Integrating a third derivative over $[0,u]^3$ gives its third forward difference at $u$. Apply [the local covariance and Taylor estimate (4)][sim] at order zero with the same $L=\lceil200\beta^{1/80}\log\beta\rceil$ and $\rho_N=4u$. Its largest power is $-1/4+12/80=-1/10$. Jensen under the pure and positive seas therefore bounds the error of each of the four scaled log pressures by $C_b\beta^{-1/10}\log^{12}\beta$. Their third difference costs at most $8/u^3$ after averaging. For the one-loop insertion $A'''$, the preceding signed-source estimate at $m=v$ gives pointwise error $C_b\beta^{-1/16}\log^{15}\beta$ after the same flat subtraction. Subtracting the two comparisons gives

$$
 \left|\frac{\beta}{Vu^3}\int_{[0,u]^3}\!
 \left[3\operatorname{Cov}_v(A',A'')
       +\langle(A'-\langle A'\rangle_v)^3\rangle_v\right]d^3t\right|
 \le C_b\beta^{-1/16}\log^{15}\beta .
$$

This controls the signed sum of the connected terms with two and three fermion loops. By continuity at positive mass the cubical mean of the full derivative is attained at some $v\in[u,4u]$. Since $|\log(1/v)-\log(1/u)|\le\log4$, (1) gives at those masses
$$
 \frac{\beta}{V\log(1/u)}\partial_v^3\log\frac{Z_v}{p_v(I)Z_{\rm g}}
 \longrightarrow -\frac{18\alpha_*}{\pi^2}.
$$

The outstanding B08 estimate is the sign of the original integrated negative-endpoint Ward numerator with its current insertions. Equations (1)–(5) determine a vacuum and scalar-source response. Internal OpenAI Codex reviewer `scope_review` independently verified the two propagator placements, uniform momentum bounds, flat counterterm and the signed limits, and supplied the order-zero estimate on the full three-insertion window. [Exact Clifford and mass-difference checks](check_cubic_pressure.py)

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[pressure]: endpoint_pressure_curvature_coefficient.md
[running]: running_signed_pressure_curvature.md
[sim]: simultaneous_pressure_curvature.md
[schur]: ../../stage45_20261128/thermal_schur_mass.md
[ward]: ordered_compact_one_loop_mass.md
