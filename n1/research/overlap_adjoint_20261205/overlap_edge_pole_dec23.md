# Unsubtracted equation, breaking and curvature diagonal

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap E07.1. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. [Target and conventions](overlap_edge_target_dec23.md),
[breaking (1)](overlap_edge_defect_dec23.md), [clover symbol (1)](overlap_edge_clovers_dec23.md).
Use the unsubtracted ordered reading $H_p^{i\alpha,\gamma,j}$ of
$$
       a^{3/2}(R_yD_m\lambda(y))^{i\alpha},\qquad
       a^{-1/2}B^\gamma(x)/g,\qquad a^2(R_z F_p(z))^j/g            \tag{1}
$$
summed against $\Phi(ay,ax,az)$ with external $h(W)$.
Here $i,j$ label orthonormal colors and $\alpha,\gamma$ denote
spin components. For $p=\rho\sigma$ fixed, $\rho<\sigma$, write
$d_\mu=1-\cos k_\mu$ at momentum $k$. The scalar part of
[the free half overlap (12)](ward20_current_and_defect.md) is
$$
     D_{\rm sc}(k)=
       \frac12\left(1+\frac{-1+\sum_{\mu\ {\rm axes}}d_\mu}
             {\sqrt{1+2\sum_{\mu<\nu\ {\rm axis\ pairs}}d_\mu d_\nu}}
            \right).
$$
Keeping $u_\mu,u$ from the clover calculation put
$$
 K_m(p)=\int_{[-\pi,\pi]^4}
    [m+(1-m)D_{\rm sc}(k)]
    \frac{u_\rho+u_\sigma}{u}
      \cos^2(k_\rho/2)\cos^2(k_\sigma/2)\frac{d^4k}{(2\pi)^4}.
$$
The ordered result is
$$
 \boxed{\begin{aligned}
 &\left|a C_{\delta\alpha}H_p^{i\alpha,\gamma,j}
      +2\delta^{ij}(\gamma^{\rho\sigma})^\gamma{}_\delta
            K_m(p)\left(\int h\,dg\right)
                    \int_{\mathbb R^4}\Phi(X,X,X)\,d^4X\right|\\
 &\hspace{38mm}\le o(1)\|h\|_\infty\|\Phi\|_{C^M}.
 \end{aligned}}                                                      \tag{2}
$$
There is no sum over the fixed plane. Since
$1+2\sum_{\mu<\nu\ {\rm axis\ pairs}}d_\mu d_\nu
 -(-1+\sum_{\mu\ {\rm axes}}d_\mu)^2
 =\sum_{\mu\ {\rm axes}}\sin^2 k_\mu$,
$0\le D_{\rm sc}\le1$ and it is strictly positive on the open
set with a nonzero sine. Thus $0<K_0(p)\le K_m(p)\le K(p,p;0)$.
The notation $K_0$ is the value of the **free integral** at zero.
In particular the inverse-spacing coefficient does not disappear
along the positive sequence with bare $m\to0$.

An explicit bound, uniform in the plane, is
$$
                K_m(p)>\frac{1-m}{18}+\frac{m}{14}.                \tag{4}
$$
Indeed $u/2$ is the sum of the four $d_\mu$. When $u/2\le1$,
the square root in $D_{\rm sc}$ is at least one, so
$D_{\rm sc}\ge u/4$. When $u/2\ge1$ it is at most $1+u/2$,
so $D_{\rm sc}\ge (u/2)/(1+u/2)$. In both regions
$$
       \frac{D_{\rm sc}}{u/2}\ge\frac{32-2u}{81}
          \quad(u>0),\qquad
       \frac1{1+u/2}-\frac{32-2u}{81}
          =\frac{(u-7)^2}{81(1+u/2)} .
$$
In the normalized momentum integral the one-axis averages of
$\cos^2(k_\mu/2)$ times $1,d_\mu,d_\mu^2$ are respectively
$1/2,1/4,1/4$. Hence the weight
$(d_\rho+d_\sigma)\cos^2(k_\rho/2)\cos^2(k_\sigma/2)$ has
integral $1/4$ and first moment in $u/2$ equal to
$2(1/4)(1/2)+2(1/4)^2+2(1/4)=7/8$. Its integral against the
affine lower bound is $(32/4-4\cdot7/8)/81=1/18$, strictly
below $K_0(p)$. Against $1/(u/2)$ strict Cauchy–Schwarz gives
$K(p,p;0)>(1/4)^2/(7/8)=1/14$. The affine mass dependence
then proves (4). This uses no finite momentum quadrature.

## 1. Reduction to one local tensor at each site

Use the field-order equation rule of breaking §1. Multiplication
by $a$ makes the joint power in (1) exactly $a^4$, leaving the
two factors $1/g$. The equation must hit the breaking. A hit
at $y$ leaves an adjoint at that site, including the contraction
of the two residual rows in the cubic. Localize as in
[segments §1](overlap_edge_segments_dec23.md), leaving the exact
terms outside the truncations at negligible cost. At fixed $y$
there are only polynomially many choices of $x$ and local indices.
Apply [placements §§1–2](overlap_edge_placements_dec23.md) to $y,z$,
without any Taylor operation. One lost power of $b$ suffices
now. Thus the only surviving contribution has $z=y$, the two
paths project to the inverse metric times the local color dot
divided by three, and the grid test integrates to its Haar
mean. Restore the removed near-face sites in this expression
at polynomial cost times $1/b$. Replace all physical positions
in the test by $ay$, at cost $C a\beta^D\|\Phi\|_{C^M}$ by
localization. The factors after projection are in a common
local frame. We can undo the truncations.

For clarity, perform the divergence calculation **before** replacing
the test. In $-\partial^{c\mu}S_\mu(x)$ both the current clover
and the current gluino are at $x\pm\hat\mu$. The equation at $y$
sets $y=x\pm\hat\mu$ in the respective terms. For fixed $\mu$,
reindexing at $y$ leaves the following multiplier of this current
in $a H_p$, with the equation still ordered first:
$$
 \frac{\Phi(ay,a(y+\hat\mu),az)-\Phi(ay,a(y-\hat\mu),az)}{2}
    =a\,\partial_{X_x^\mu}\Phi(ay,ay,az)
       +\text{error},\qquad
 |\text{error}|\le\frac{a^3}{6}\|\Phi\|_{C^3}.
$$
The denominator is two because the difference in the breaking
is in fine steps. At $z=y$ the two clovers are at zero relative
offset. The two terms therefore cancel at order one in $a H_p$.
The discarded finite term in $H_p$ need not vanish. Indeed, for
$H_p$ itself the divergence contribution is exactly the current
reading with the above multiplier divided by $a$. By
[the current limit (3)](overlap_edge_defect_dec23.md), after
contracting with $C_{\delta\alpha}$ its limit is
$$
 -\delta^{ij}K(p,p;0)
  (\gamma^{\rho\sigma}\gamma_\mu)^\gamma{}_\delta
     \left(\int h\,dg\right)
     \int_{\mathbb R^4}
        (\partial_{X_x}^{\mu}\Phi)(X,X,X)\,d^4X .
$$
Here the derivative in the second argument precedes diagonal
restriction and the Euclidean metric raises its index. This
identifies just the divergence term at finite order. Formula (2)
concerns only the residue of the complete insertion.

In the gauge force $x=y$
and the gauge contribution has the dot of $E_\mu(y)$ and
$F_p(y)$. It vanishes by inversion about $y$: the outgoing
and transported incoming derivatives interchange with a minus
sign by differentiating the inverted link. The four clover
leaves permute with no sign. The thermal spin lift by $\Gamma$
intertwines the Wilson kernel and its sign, preserves the mass
term and has determinant one including the compensating seam
signs, as in [inversion (1)](mixed_ghost_mass_pair_inversion.md).
This applies to the Wilson and convolution forces separately.

For a cubic hit the $g^2/4$ cancels the inverse coupling powers
up to a constant. The two remaining slots cost at most $1/m$.
Summing over $x$ and residual positions at fixed $y$ costs a
constant in absolute derivative kernel by segments (1):
if $y$ is in the bilinear, the incident marked bond at $x$
must be visited on a connecting path from $y$, and if $y=x$
use its two-site sum. From $\mathbb E_m E_f\le C/\beta$,
$\mathbb E_m|F_p(y)|\le Cg$. Thus the full cubic costs at most
$C g/m\le C'\beta^{-1/4}$ on the test ball. The three hit
signs are retained before taking this absolute estimate.

## 2. The linear kernel and its sign

For the remaining $2\gamma(F)\cdot D_m\lambda$ the ordered
equation is **first**. Its pairing with a gluino at $y$ is
$-(C^{-1})^{\alpha\eta}$ times the inverse color metric, so
contracting by $C_{\delta\alpha}$ gives minus the spin column
$\delta$. In the color dot the unintegrated term is therefore
$$
 -\frac{2}{3g^2}
   \sum_{\substack{q\ {\rm positive\ planes}\\
                        I,J\ {\rm orthonormal\ colors}}}
   F_{q,I}(x) F_p^J(y)
       (\gamma^{q})^\gamma{}_\nu
                 D_m(x,y)^{I\nu}{}_{J\delta}.                     \tag{3}
$$
Here $F_{q,I}$ uses the color metric, and $\gamma^q$ is the
ordered bivector for plane $q$. This preserves the matrix
order. Its displacement tail beyond any fixed distance $L$
is at most $C e^{-c'L}$ after summing in $x$, by segments (1),
Cauchy–Schwarz and the uniform second moment of $F/g$.

For fixed displacement use any fixed path from $x$ to $y$
in the transport convention of the clover calculation.
In the weighted expectation of (3) one can replace $D_m(x,y)$
by this transport times the infinite-volume free kernel at
$x-y$, with error tending to zero. Here are details controlling
the two unbounded clovers. First truncate the uniformly
convergent Wilson polynomial at a fixed degree. In a fixed
box containing its paths, the chosen transport and the leaves,
fix a tree. Each link is within $C_L\sqrt{\tau}$ of identity
if the finitely many box deficits are below $\tau$, by an
elementary square filling of each tree loop. Thus the polynomial
differs from its free value in the transported frame by at most
$C_L\sqrt{\tau}$, including the return transport. Large periods
allow no wrap in the polynomial except a removable seam sign.
The complement has probability at most $C_L e^{-c_\tau\beta}$
by [inverse margin (1)](overlap_exponential_collar_dec23.md)
at every fixed $\tau>0$ sufficiently small, since
$\log(1/m)\le(\log\beta)/4$. The crude clover product costs
$C\beta$ there. On the good set the mean absolute product
costs a constant. First take the cutoff limit, then $\tau$
to zero, then the polynomial degree to infinity using the
uniform tail on both kernels. The same proof works uniformly
in the positions. The fixed truncation degree and displacement
may enter $C_L$.

Now use [clovers (1)–(3)](overlap_edge_clovers_dec23.md) for the
finite list of offsets and then remove the displacement cutoff
by the summable tail. The free kernel is absolutely summable
by the same polynomial estimate. Its spin-vector part has
an odd sine and integrates to zero against the real even
clover multiplier. In the remaining scalar part each off-diagonal
plane pair vanishes by the two separate odd coordinates,
since $D_{\rm sc}$ is even in every coordinate. The surviving
sum is exactly $-2\gamma^{\rho\sigma} K_m(p)$.
The $a^4$ sum of the diagonal test gives its four-volume
integral. This proves (2) with the physical weights unchanged.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
