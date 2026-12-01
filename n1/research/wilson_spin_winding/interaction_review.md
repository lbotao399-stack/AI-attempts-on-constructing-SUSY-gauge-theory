# The first logarithmic correction to the compact Wilson spin free energy

Independent derivation by OpenAI Codex, November 24, 2026. Use the signed thermal Wilson–Majorana gauge integrals, period $N\ge3$, spin choices $A,P$, and signed bare mass $|m|\le1/2592$ of the [flat winding calculation](flat_review.md). The two spin four-vectors $\theta_A,\theta_P\in\{0,\pi\}^4$ differ in one direction, with a common antiperiodic direction transverse to it. Write $R_N(m)=\lim_{g\downarrow0}Z_A/Z_P$.

## The coefficient in the original compact integral

For commuting fundamental holonomies with eigenvalues $e^{\pm i\alpha_\mu/2}$ in direction $\mu$, let $P_{m,\theta}(U_\alpha)$ be the full Wilson Pfaffian at those holonomies and spin $\theta$. Put

$$
X_\theta(\alpha)=\frac{P_{m,\theta}(U_\alpha)}{P_{m,\theta}(1)},\qquad
G_N(\alpha)=\frac{N^2\det\Delta_N(\alpha)}{\det'\Delta_N(0)} .
$$

Here $\det\Delta_N(\alpha)$ is the scalar gauge Laplacian product of the eigenvalues $\sum_{\mu\ \mathrm{axes}}(2-2\cos k_\mu)$ over the shifted momenta $k=(2\pi n+\alpha)/N$; the prime omits the periodic zero eigenvalue. Angles are represented in $[-\pi,\pi)^4$ since these adjoint quantities are $2\pi$ periodic. Equations (2) and (3) of the [central and regular flat integral](../wilson_thermal_mass_root/README.md) give the exact identity

$$
\lim_{g\downarrow0}\log(1/g)
\log\frac{Z_A}{R_N(m)Z_P}
=\frac1{\pi^2}\int_{[-\pi,\pi)^4}
\frac{X_{\theta_A}(\alpha)-X_{\theta_P}(\alpha)}{G_N(\alpha)^2}\,d^4\alpha .
$$

Indeed $X_\theta-1$ vanishes at all centers, so its gauge integral divided by $C_{\rm reg}g^{d+6}$ has the regular-flat limit (2) there, with $d=9(N^4-1)$ and $C_{\rm reg}$ the Gaussian normalization. The common pure-gauge term cancels upon subtraction. If $s(k)$ denotes the periodic scalar eigenvalue, the regular weight $h_N(\alpha)$ of (2) divided by the pure residue $16\pi^2N^4\prod_{k\ne0}s(k)^{-3}$ of (3) equals $1/(16\pi^2 G_N(\alpha)^2)$. This uses $\det\Delta_N(\alpha)=\det\Delta_N(-\alpha)$. The original domain $[0,4\pi)^4$ contains sixteen fundamental angle cells. Since both ratios tend to one after the central values have been removed multiplicatively, replacing their difference by the log difference gives the same first coefficient.

## Uniform integrability over all periods and signed masses

Choose an axis $j$ maximizing $|\alpha_j|$ in the centered cell. Starting at zero twist, first change this angle. For transverse lattice momenta $k$, the gauge dispersion $E_\Delta$ satisfies $\cosh E_\Delta=1+\sum_{i\ \mathrm{transverse\ axes}}(1-\cos k_i)$. In the transverse zero row the untwisted, zero-deleted product is $\prod_{n=1}^{N-1}4\sin^2(\pi n/N)=N^2$, by differentiating $u^N-1$ at $u=1$. The row product with the twist is $2(1-\cos\alpha_j)$. Thus

$$
G_N(\alpha_j e_j)=2(1-\cos\alpha_j)
\prod_{\substack{k\ne0\\\mathrm{periodic\ transverse\ momenta}}}
\left(1+\frac{1-\cos\alpha_j}{\cosh(NE_\Delta)-1}\right).
$$

Here $e_j$ is the $j$th coordinate vector in angle space. Every subsequent one-axis shift from a periodic angle $0$ to its target $\alpha_i$ multiplies the determinant by row factors of the same form with that numerator $1-\cos\alpha_i$ and the transverse twists already inserted. All factors are at least one. Consequently

$$
G_N(\alpha)\ge 2(1-\cos\alpha_j)\ge |\alpha|^2/\pi^2 .
$$

For a single adjoint color eigenline, consider the positive scalar product entering the Majorana Pfaffian,

$$
\prod_{\ell\ \mathrm{four\!-\!momentum\ modes}}
\left[\left(m+\sum_{\mu\ \mathrm{axes}}(1-\cos\ell_\mu)\right)^2
          +\sum_{\mu\ \mathrm{axes}}\sin^2\ell_\mu\right].
$$

The full oriented relative Pfaffian $X_\theta$ is the product of the two eigenline ratios for $\theta\to\theta\pm\alpha$; the neutral line cancels. Reflection of all four momenta makes these two ratios identical. The formula holds through zeros and at either mass sign since both the Pfaffian and this scalar product are polynomials in $m$ agreeing at every positive $m$.

Keep one axis whose original spin is antiperiodic until the last step. Change each spin angle $\theta_i$ to $\theta_i+\alpha_i$ in this order. With $E$ the Wilson transverse dispersion in the flat winding calculation, each step multiplies the scalar product by

$$
\prod_{k\ \mathrm{current\ transverse\ momenta}}
\left(1+\frac{\cos\theta_i-\cos(\theta_i+\alpha_i)}
{\cosh(NE)-\cos\theta_i}\right).
$$

For each step with $\theta_i=0$, the retained transverse antiperiodicity gives $N|k|\ge\pi$. If $\theta_i=\pi$, the denominator is at least two. In both cases its reciprocal is bounded by $C\exp[-c(N|k|+N|m|)]$, using $E\ge c'(|k|+|m|)$ uniformly on the Brillouin zone. Extending the sum in $Nk$ to the full shifted lattice gives a uniform finite bound on its exponential tail, including arbitrary transverse shifts. Since $|\cos\theta_i-\cos(\theta_i+\alpha_i)|=1-\cos\alpha_i\le|\alpha_i|^2/2$, the inequality $|\prod_l(1+u_l)-1|\le \exp(\sum_l|u_l|)-1$ yields

$$
|X_\theta(\alpha)-1|\le C|\alpha|^2 e^{-cN|m|},\qquad
\left|\frac{X_{\theta_A}(\alpha)-X_{\theta_P}(\alpha)}{G_N(\alpha)^2}\right|
\le C|\alpha|^{-2}e^{-cN|m|}.
$$

The last bound is integrable in four dimensions. In particular the absolute first-logarithm coefficient is at most $C e^{-cN|m|}$, uniformly for all periods and both signs of the indicated mass.

## Continuum integral of the coefficient

Fix $m=z/N$. Define $G(\alpha)$ by the gauge row products above with each $NE_\Delta$ replaced by $|x|$, extending each transverse product to $x=2\pi n+\phi$, $n\in\mathbb Z^3$, where $\phi$ contains the twists already present on those three axes. The first product still omits $x=0$ and has the prefactor $2(1-\cos\alpha_j)$. Subsequent products use all rows. Define $X_\theta(\alpha;z)$ by the same spin row products and the two charged lines, with $NE$ replaced by $\sqrt{|x|^2+z^2}$. For fixed $\alpha\ne0$, the gauge denominators after the first step have the largest nonzero twist retained on a transverse axis. The spin denominators have the retained antiperiodicity or the positive old antiperiodic denominator. The only vanishing numerators can therefore produce ordinary zero factors. For each fixed row $NE_\Delta\to |x|$ and $NE\to\sqrt{|x|^2+z^2}$ from the respective dispersions. The tails of the row product increments are bounded by convergent sums of decaying exponentials, uniformly in $N$ for this $\alpha$. The products thus converge even in the presence of a zero factor. The preceding integrable majorant yields

$$
\lim_{N\to\infty}\lim_{g\downarrow0}\log(1/g)
\log\frac{Z_A(g,z/N)}{R_N(z/N)Z_P(g,z/N)}
=\frac1{\pi^2}\int_{[-\pi,\pi)^4}
\frac{X_{\theta_A}(\alpha;z)-X_{\theta_P}(\alpha;z)}{G(\alpha)^2}\,d^4\alpha .
$$

At $z=0$ the gluino and gauge row dispersions agree in the continuum products. Taking the gauge ratio from the nonzero angle vector $\theta$ by the same retained-antiperiodicity path gives $X_\theta(\alpha;0)=G(\theta+\alpha)^2/G(\theta)^2$, with $G(0)=0$ by continuous extension. For that extension take the largest angle first as above. The subsequent rows with transverse gap tending to zero can each have one low mode: its numerator divided by the denominator is bounded by a constant since the new angle is at most the retained largest angle, and the remaining rows have a uniform exponential tail. The first product is bounded uniformly by the same tail. Hence $G(\alpha)\le C|\alpha|^2$ near zero. This identifies the massless first coefficient entirely in terms of the four-angle scalar determinant.

The two ordered limits fix the central value and its first interaction correction. Uniform control of the remainder of the compact integral at $g^2=K/\log N$ remains necessary to apply them on that trajectory.
