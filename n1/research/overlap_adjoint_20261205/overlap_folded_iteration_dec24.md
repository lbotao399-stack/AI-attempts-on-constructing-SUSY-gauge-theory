# Iteration of the divergence and density terms

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. C14.1 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC. Use
[the full shorter force (1)–(5)](overlap_folded_force_dec24.md)
at **3401b09f2c5c21797049de14bd1dbda28231a684** and
the polynomial auxiliary torus of [heat §1](overlap_folded_heat_dec24.md).
The derivative estimates in this note are local in field space.

## 1. The gauges and the operator

For $1\le a\le R$ use the logarithms in heat (1) with
$q=c_0/(\sqrt R\,\ell^P)$, $P\ge 3$ fixed. Write $\|X\|_a$
for the least permissible right hand parameter in its segment
and difference inequalities at this fixed $R$. Allow
an arbitrary fixed number of nested sizes by decreasing $c_0$
between estimates. Cost factors $C\ell^C$ can depend on $P$ and
this fixed number. Put
$$
             w_R(a)=1+\sqrt R/a .
$$
Let $G$ be any analytic, gauge invariant scalar on these domains
having bounds
$$
    |G|\le A_0 w_R(a),\qquad
    \max_e|\partial_e G|\le A_1 R^{-3}w_R(a) .                       \tag{1}
$$
Here $e$ ranges over bonds and $\partial_e$ denotes a single
unit translated Lie derivative. An absolute bound is used
for each component. These are two independent estimates.
The scalar calculation below uses only $A_0$, and the
gradient calculation only $A_1$.

For a time interval $I$ of length at most $Cr^2$ with
$1+t$ comparable to $r^2$ for $t\in I$, $1\le r\le C R$,
let
$$
 \mathcal K_I G=\int_I G\circ\Phi_t\,dt,\qquad
 \mathcal L_I G=D_{\rm H}\mathcal K_I G,\qquad
                   D_{\rm H}=\Delta_{\rm Haar}+B\cdot\nabla .
$$
The force $B$ uses (1) of the force estimate. It may vary
between applications of $\mathcal L_I$ with the indicated
fixed choices of coefficients. Write $r_0=\min(R,r)$.
At each input smoothing $a$ we have
$$
 \boxed{\begin{aligned}
  |\mathcal L_I G|&\le C\ell^C A_0 D(r,a)w_R(r_0),\\
  \|\nabla\mathcal L_I G\|_\infty
                 &\le C\ell^C R^{-3} A_1 (D(r,a)+\sqrt{Rr})w_R(r_0),\\
  \|\nabla\mathcal K_I G\|_\infty
                 &\le C\ell^C R^{-3} A_1 r^2 w_R(r_0),\\
  D(r,a)&= R/r+r^2/a .
 \end{aligned}}                                                     \tag{2}
$$
In particular the two respective sizes in (1) after
$\mathcal L_I$ are at most $C\ell^C R^{3/2}$ times their
initial values. We will improve the scalar exponent for
successive applications.

## 2. Derivatives in the translated chart

For $\bar U=\exp X$ in a smaller concentric domain, the map
$Y\mapsto\log(\exp Y\bar U)$ sends a ball of radius $c q$
in $\|\cdot\|_a$ into the larger domain. Indeed the nonlinear
terms in the convergent local series have size at most
$C q^2/a$ and their first and second differences are bounded by
$C_j q^2 a^{-1-j}$ by the shifted product rule. The segment
bound on these terms divided by $\sqrt{|I'|}$ on an axial run
$I'$ costs at most $C\sqrt R q^2/a$. This also bounds the
effect of using the chart on several directions simultaneously.
Cauchy's integral in each scalar increment therefore gives
$$
 \begin{aligned}
 |G^{(j)}[Y_1,\ldots,Y_j]|
       &\le C_j A_0 w_R(a)
                   \prod_{i=1}^j(\|Y_i\|_a/q),\\
 |G^{(j+1)}[Z,Y_1,\ldots,Y_j]|
       &\le C_j A_1 R^{-3}w_R(a)\|Z\|_1
                    \prod_{i=1}^j(\|Y_i\|_a/q).
 \end{aligned}                                                       \tag{3}
$$
The second line uses the analytic first derivative in the
arbitrary direction $Z$ at the varied field. The differential
of the translated chart acts sitewise with uniformly bounded
entries. Hence the sum norm of this direction suffices and
there is no factor $q^{-1}$ on it. The same second estimate
applies when one differentiates the base field of the chart
in direction $Z$ while holding the other chart directions
fixed. This follows by differentiating
$G(\exp Y\exp(z Z)\bar U)$ first in $z$ at zero and applying
Cauchy in the other variables.

The reference logarithms at time $t\in I$ are in these
domains at $r_0$ with fixed enlarged constant by heat (2).
For the standard Gaussian $Z$ of heat §4, write $Y=K_t Z$.
By heat (7) and force (5),
$$
 \begin{aligned}
    \mathbb E_Z(\|Y\|_{r_0}/q)^2&\le C\ell^C R/r^3,\\
    \|\widehat M_t\|_{r_0}/q
       &\le C\ell^C R(q r^{-5/2}+q^2/a)
                          \le C\ell^C(R/r^3+1/a).
 \end{aligned}                                                       \tag{4}
$$
For the second line, summation on a segment and the two
difference bounds cost at most $C\sqrt R$ times the corresponding
undifferentiated majorant. Use $r\le CR$ and $q\sqrt R\le1$.
Inserting the bounds in force (4) and integrating over time
proves the first line of (2).

For the gradient take an initial logarithm variation of sum
norm one. Its propagated reference has sum norm at most $C$
by heat (6). The translated variation satisfies the same
estimate by the chart bound. Differentiating the base field
thus uses only the second line of (3), with (4). The two
terms varying $Y$ are bounded with one sum-norm direction
$\delta K_t Z$, whose sum norm in probability second mean
is at most $C$ by contracted (10) and Minkowski. The other
direction costs the square root of the first bound of (4).
The corresponding time integral costs the extra term
$C\ell^C\sqrt{Rr}$ in the second line of (2). Indeed
$$
 \begin{aligned}
 r^2\,(R/r^3)^{1/2}&=\sqrt{Rr}\le C R,\\
 r^2(r^{-2}+q/\sqrt a+r q^2/a)&\le C(1+r^2/a).
 \end{aligned}                                                       \tag{5}
$$
The second estimate uses $a\le R$ and $r\le CR$. Apply it
to the varied $\widehat M_t$ in force (5). This proves
the second line of (2). The last bound on $\mathcal K_I$ in (2) follows directly
from the reference variation. Dividing the right sides by
$w_R(a)$ gives at most $C\ell^C R^{3/2}$ in the two respective
sizes. Indeed
$$
 \begin{aligned}
 (R/r)w_R(r_0)&\le C(R+R^{3/2}),\\
 (r^2/a)w_R(r_0)/w_R(a)&\le C(r^2+\sqrt R r)/\sqrt R,\\
 \sqrt{Rr}\,w_R(r_0)&\le C(\sqrt{Rr}+R/\sqrt r)\le C'R .
 \end{aligned}
$$
Both estimates therefore use the same uniform power.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
