# The full conditional logarithm and reciprocal in the vacuum norm

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint_overlap C14.2, C17 and C18.
Operator Li Botao. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [products (1)](overlap_connected_products_dec24.md) through
**1fd840b95ca341f696fc4d4677edac8d1b512cfb**
and the same filtration. Take $\epsilon=10^{-8}$ and a
deterministic $u=u(\ell)\ge1$ with
$$
               u\log(2+u)=o(\ell),\qquad a/u\le m\le a .
$$
This includes $u=\sqrt\ell$. Another choice is
$u=\max(1,\ell/\log^2(2+\ell))$. Write $T=1+a/m$.
We keep the original joint marks, or forget them by integration.
For each of the three functions
$$
              f(z)=z,\qquad z^{-1},\qquad \log z
$$
at unit body use the series terminating in every finite exterior
algebra. Let $p\ge2$ be fixed. We obtain for all $R<\infty$
$$
 \boxed{\begin{aligned}
 \left\|\max_k\|f(H^{(k)}_\theta)\|_{r,\mathrm{var}}\right\|_{L^p}
   &\le C_{p,R},\\
 \left\|\max_k\left\|\partial_\theta f(H^{(k)}_\theta)
                      \right\|_{r,\mathrm{var}}\right\|_{L^p}
   &\le C_{p,R}\beta^{-\epsilon/(128p)},\\
 \left\|\max_k\|f(H^{(k)}_1)-f(H^{(k)}_0)\|_{r,\mathrm{var}}
                                            \right\|_{L^p}
   &\le C_{p,R}\beta^{-\epsilon/(128p)} .
 \end{aligned}}                                                       \tag{1}
$$
The first two bounds hold uniformly for $0\le\theta\le1$.
Projections onto degrees $\ge n$ gain $2^{-n}$ at radius
$2R$ in the constants. The second and third bounds concern
terms with at least one fine ordinary pair. If $H_0$ varies
on the fibers the comparison logarithm includes its whole
conditional interaction.

## 1. A majorant before differentiation

For $x\ge1$, splitting at $\lceil C x\log(2+x)\rceil$ gives
$$
 \sum_{\substack{d\ge1\\\mathrm{pair\ counts}}}
        \left(\frac{x(1+\log d)}d\right)^d
                    \le e^{C'x\log(2+x)} .
$$
For sufficiently large absolute $C$, the base above the split
is at most $1/2$ by monotonicity. Below it, replace $1+\log d$
by $C''\log(2+x)$ and $d^{-d}$ by $1/d!$.
Also the sum of $(x/d^{5/4})^d$ is bounded by
$\exp(5x^{4/5}/4)$ by raising the exponential series at
$x^{4/5}$ to the power $5/4$. Thus products (1), with
$(v+w)^d\le2^{d-1}(v^d+w^d)$ on nonnegative arguments, gives
$$
 \left\|\max_k\|f(H^{(k)}_\theta)\|_{r,\mathrm{var}}\right\|_{L^p}
       \le C_{p,R}\exp(C_{p,R}T\log(2+T)).                         \tag{2}
$$
Indeed the exceptional exponential term is bounded by
$C_{p,R}\exp(-c_p\beta+C_{p,R}(T\beta)^{4/5})$, bounded
uniformly since $T\le1+u$. The absolute coefficients of
the three series in powers of $z-1$ are at most one.
For $\theta=0$ use $T=1$ here. For general $\theta$ the
right side of (2) is smaller than $\beta^\delta$ eventually
for each fixed $\delta>0$.

## 2. A marked derivative

The mass interval lies in
$[e^{-B\beta},e^{-b_0\beta}]$ for $0<b_0<\pi^2/3<B$ fixed.
[Coherent columns (1)](overlap_joint_roots_dec24.md)
therefore apply. The same clover, polar and ray estimates as
in [joint series §2](overlap_joint_series_dec24.md) hold,
since their high multiplier uses just $m\le a$. In that
proof the variation of an ordinary pair in $L^{4/3}$ costs
at most $C (a/m)\ell\beta^{-\epsilon/16}$. With a derivative
in $\theta$ there is one such pair outside the remaining
coefficient. Use joint series (5) in $L^4$ on that coefficient,
then its factorial sum in §4, before any cancellation of the
spectral lists. At the fine links this gives
$$
      \mathbb E_m\|\partial_\theta H_\theta\|_{r,\mathrm{var}}
       \le C_R T\ell e^{C_R T}\beta^{-\epsilon/16}.                 \tag{3}
$$
For the $L^{2p}$ bound use instead the complex $\theta$ disk
of radius one about the given point. Joint series (4)–(5)
hold there with $1+2a/m$ in place of $T$, by putting a
complex square root on each of the two skew slots. Cauchy
and the same factorial sum bound this derivative by
$C_{p,R}e^{C_{p,R}T}$ in $L^{2p}$. All estimates of the
coefficient masses also hold after pushing the lists onto
their observed values. The bounds include the original
noise at each level. In particular the step is not a Wick
estimate without the common noise births.

Interpolate the two bounds with weight $1/(2p-1)$ on (3).
The conditional derivative norm is at most the conditional
expectation of its fine norm by variation domination.
Reverse Doob gives
$$
 \left\|\max_k\|\partial_\theta H_\theta^{(k)}\|_{r,\mathrm{var}}
                                            \right\|_{L^p}
 \le C_{p,R} T\ell e^{C_{p,R}T}
                         \beta^{-\epsilon/[16(2p-1)]}.             \tag{4}
$$
The left side concerns regular conditional measures, so it
does not require norm continuity of a moving Dirac mass.

For $f=\log$ multiply the derivative by $(H^{(k)}_\theta)^{-1}$,
and for the reciprocal by $-(H^{(k)}_\theta)^{-2}$.
These identities hold in the commutative even algebra.
Use (4) at $2p$ and (2) at $4p$ for each inverse with Hölder.
All prefactors grow more slowly than every positive power of
$\beta$, and $1/[16(4p-1)]>1/(128p)$. This proves the second
line of (1). Integrate from zero to the required point,
using (2) with $T=1$ at zero. This proves all of (1).
Doubling every radius proves the tail. Finite exhaustion
at each degree and these summable bounds prove the countable
version.

## 3. Scalar and top terms

The inverse in (1) has constant coefficient one. It inverts
the normalized **source** polynomial on a gauge fiber. The
constant in the retained **field** density is instead read by
the top source word. For a lattice of growing rank the latter
reading at unit radii per coordinate would require growing
$R$. In particular (1) does not reverse the Jensen inequality
in [the running scalar (4)–(5)](overlap_joint_body_dec24.md)
for the full terminal top. Nor does the proof at $m>0$ bound
a saturated source on the vacuum-null set at zero mass.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
