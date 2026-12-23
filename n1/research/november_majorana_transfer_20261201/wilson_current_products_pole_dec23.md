# A positive inverse-cube current contact at zero Wilson bare mass

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana E13
at D03. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. Use [the cube, conventions and pins](wilson_current_products_target_dec23.md)
at $m=0$. Bare zero is an actual point of this normalized
family, without an identification with the critical mass.

## 1. A quadratic inequality before taking the vacuum expectation

Write $D=D_W(0)$ and $W=(D+D^\dagger)/2$. The dagger uses
the given counting, spin and color metrics. The signed adjoint
shifts $T_\mu$ and Euclidean gamma matrices are those of
[Wilson (2)–(5)](../stage30_20261124/wilson/ward/current_and_ward.md).
For each of the four coordinate axes $\mu$ the orthogonal
spin projections $(1\pm\gamma_\mu)/2$ commute with $T_\mu$.
Writing $D$ as a sum of its four increments gives
$$
 \begin{aligned}
 A_\mu&=\tfrac12(1-\gamma_\mu)(1-T_\mu)
                 +\tfrac12(1+\gamma_\mu)(1-T_\mu^\dagger),\\
 A_\mu^\dagger A_\mu&=(1-T_\mu)^\dagger(1-T_\mu)
                         =A_\mu+A_\mu^\dagger,\\
 \|D v\|^2&\le4\sum_{\mu\ {\rm axes}}\|A_\mu v\|^2
                       =8(v,Wv).
 \end{aligned}                                                       \tag{1}
$$
The middle identity uses equality of the two difference squares
by unitarity, also at the thermal seam. For an invertible field,
conjugate (1) by $D^{-1}$. With $\operatorname{Re}$ denoting
Hermitian part on matrices,
$$
         \operatorname{Re}D^{-1}=D^{-\dagger}WD^{-1}\ \ge\ 1/8.     \tag{2}
$$
The spin and site identity on the right is implicit.

The original oriented vacuum weight is nonnegative at $m=0$.
Indeed for added real mass $m>0$ the Hermitian part is bounded
below by $m$. The real Pfaffian ratio of [signed §1](wilson_orbit_signed_dec22.md)
has no zeros there and has positive leading coefficient at
large $m$, since the half-dimension is $6N^4$. Take the
polynomial limit at zero. In this argument the reality also
follows from gamma-five Hermiticity, since the square of the
ratio is a real nonzero determinant positive at large $m$.
Invertibility holds almost everywhere for each finite lattice.
The squared modulus of the determinant is real analytic on
the connected product of link groups and nonzero at identity
by the antiperiodic time momentum. Its zero set has Haar
measure zero. Every integrated contraction below is understood
as the original **undivided** coefficient. At nonsingular
fields only we write it using the inverse. The finite
coefficients extend through singularities by Berezin expansion.

## 2. Ordering and the physical test

For a fixed coordinate component $\mu$ let $M_\mu$ be the
site-diagonal row from color spinors to spinors in the original
current $S_\mu=M_\mu\lambda$, with block
$\gamma(F^i)\gamma_\mu$ on orthonormal color $i$.
Take a nonzero smooth real scalar test $f$ of compact support.
Denote the four-component tested spinor by
$$
                  S_\mu(f)=\frac{a^{1/2}}g
                      \sum_{x\ {\rm sites}} f(ax)S_\mu(x).
$$
With $C$ the original charge form, define the matrix in
the two external vector and spinor slots by
$$
            -\left\langle S_\mu(f) S_\nu(f)^T\right\rangle_0 C .
$$
Brackets use the original $Z_1$ at zero bare mass and field
order as written. The final $C$ acts only on the second spinor.
For an increasing plane $p=\rho\sigma$, the bivector is
$\gamma^p=\gamma_\rho\gamma_\sigma$. As in
[the ordered two-current computation §3](wilson_two_current_contact_dec12.md),
$$
 C^{-1}(\gamma^p\gamma_\nu)^T C
       =\gamma_\nu\gamma^p=-(\gamma^p\gamma_\nu)^\dagger .
$$
The adjoint curvature components are real. Thus the minus
in the reading removes the minus from this charge transpose.
Using the positive field contraction $D^{-1}C^{-1}$ of the
negative-exponent Gaussian, the matrix is exactly
$$
 \frac{a}{g^2}\sum_{x,y\ {\rm sites}}
      f(ax)f(ay)
      \left\langle M_\mu(x)D^{-1}(x,y)M_\nu(y)^\dagger\right\rangle_0 .
$$
Apply (2) to the entire collection of rows at once, including
the factors $f$. This proves the matrix inequality
$$
 a^3\operatorname{Re}
       \big[-\langle S_\mu(f) S_\nu(f)^T\rangle_0 C\big]
 \ \ge\ \frac{a^4}{8}\sum_{x\ {\rm sites}} f(ax)^2
           \left\langle M_\mu(x)M_\nu(x)^\dagger/g^2\right\rangle_0 .
                                                                    \tag{3}
$$
Here the adjoint in the Hermitian part interchanges the two
vector slots as well. The positive comparison uses no
restriction on the gauge configurations or on low energies.

## 3. Limiting lower bound in all transverse spinor components

Use [the signed patch theorem (1)](../joint65_20261211/wilson_patch_limit_dec12.md),
blob **626607a1cbf3dc60934ca61aba658e8ec6a4ce16**.
The right hand side of (3) contains only gauge-invariant
same-site color dots. Each factor $F/g$ is an allowed linear
combination of scaled face differences. In the Pauli frame
of that theorem $\sqrt\beta(U_f-1)$ has linear part
$-\mathrm i x_f^i\sigma_i$. Since $g\sqrt\beta=2$ and
$T_i=-\mathrm i\sigma_i/2$, the clover divided by $g$
is the **average** of the four linear curls in these colors.
Each color has the orthogonal curl projection as covariance.
For a positive plane $p=\rho\sigma$ write
$d_\mu=1-\cos k_\mu$ at momentum $k$ and put
$$
  I=\int_{[-\pi,\pi]^4}
    \frac{d_\rho+d_\sigma}{\sum_{\mu\ {\rm axes}}d_\mu}
        \cos^2(k_\rho/2)\cos^2(k_\sigma/2)\,
                      \frac{d^4 k}{(2\pi)^4}.                     \tag{4}
$$
In the Fourier transform the curl row has squared norm
$2(d_\rho+d_\sigma)$, annihilates the longitudinal mode,
and is divided in the covariance by the scalar Laplacian
$2\sum_{\mu\ {\rm axes}}d_\mu$. Averaging the four offsets
$0,-\hat\rho,-\hat\sigma,-\hat\rho-\hat\sigma$ supplies the
two squared cosines. The bounded symbol away from its sole
point discontinuity yields (4) by Riemann sums. Different
planes have zero covariance by a reflection in a direction
belonging to precisely one plane. The color dot therefore
has limit $3 I$ on equal planes and zero otherwise.

The two one-axis averages of $\cos^2(k_\mu/2)d_\mu$ and
$\cos^2(k_\mu/2)d_\mu^2$ are each $1/4$, and that of
$\cos^2(k_\mu/2)$ is $1/2$. The numerator including the
filters in (4) has mean $1/4$ and mean after multiplication
by the denominator $2(1/4)(1/2)+2(1/4)^2+2(1/4)=7/8$.
Strict Cauchy–Schwarz gives $I>(1/4)^2/(7/8)=1/14$.

For $\mu=\nu$ the six terms of
$-\sum_{p\ {\rm planes}}\gamma^p\gamma_\mu\gamma_\nu\gamma^p$
give $6\,1$. At $\mu\ne\nu$ two bivectors commute and four
anticommute with $\gamma_\mu\gamma_\nu$, giving
$-2\gamma_\mu\gamma_\nu$. In the orthonormal vector frame
these are the entries of eight times the projection
$\delta_{\mu\nu}1-\gamma_\mu\gamma_\nu/4$ onto the kernel
of the gamma trace. Its square equals itself by the four
Clifford squares. The patch limit in (3) is uniform in $x$.
Consequently in quadratic forms
$$
 \boxed{\displaystyle
 a^3\operatorname{Re}
       \big[-\langle S_\mu(f) S_\nu(f)^T\rangle_0 C\big]
 \ \ge\
   3 I\,(\delta_{\mu\nu}1-\gamma_\mu\gamma_\nu/4)
                   \int_{\mathbb R^4} f(X)^2\,d^4X-o(1)\,1 .}       \tag{5}
$$
The final identity operator acts on the full vector-spinor.
In particular for a fixed $\mu=\nu$ the spin trace on the
left has lower limit at least $9 I\int f^2$, strictly above
$(9/14)\int f^2$. This tests an unmodified observable before
any extension. It gives a lower bound on its singularity,
without assigning an exact value to the full residue or
claiming a nonzero separated limit.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
