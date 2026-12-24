# The soft current on one good box

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2 and D01.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [local moments (1)–(5)](overlap_current_flow_moments_dec24.md),
[drift (1)–(5)](overlap_current_flow_drift_dec24.md) and
[the current resolvent (1)–(7)](overlap_current_flow_resolvent_dec24.md)
at **81b1a70251feb7c3400d21b31e27465f702081bd**.
The probability here is still pure, including the true collar.
Use the same $D_0,q_0,q,\ell,\chi,p,b,\epsilon_p$ as in those
estimates. Take $p=\lceil\ell\rceil$, $h$ dyadic,
$2\le h\le\sqrt\beta$, $h\le R\le h^{4/3}$.
On the folded auxiliary torus fix the spin array of
resolvent §1 and one clover plane. At a site $x$ in the
inner cube use $Y$ of resolvent (1). We claim
$$
 \boxed{\displaystyle
 \|Y(x;\bar U(0))\|_{p,\chi}
             \le C\ell^C q R^{-3/2}+\epsilon_p .}                   \tag{1}
$$
In particular at $R=h^{4/3}$ the power is $h^{-2}$.
No spinor mass or contraction of physical fermions is
used in this calculation.

## 1. The interval beyond the inverse height

Take $r=\sqrt{1+t}$ in $[h,R]$. In the frame of
[heat (2),(6)](overlap_folded_heat_dec24.md),
$\|\partial^jX\|_\infty\le Cq r^{-1/2-j}$ for $j=0,1$.
For a translated increment $W$ we have
$$
 \begin{aligned}
 \|F\|_\infty &\le C(q r^{-3/2}+q^2/r)\le C' q r^{-3/2},\\
 \|F'[W]\|_\infty &\le C(\|\partial W\|_\infty+
                                      q r^{-1/2}\|W\|_\infty),\\
 \|Y\|_\infty &\le C\ell^C q r^{-3/2},\\
 \|Y'[W]\|_\infty &\le C\ell^C
            (\|\partial W\|_\infty+r^{-1}\|W\|_\infty).
 \end{aligned}                                                       \tag{2}
$$
The finite leaf expansion at identity starts with the
curl, so in the first two lines the difference acts
before multiplication by the spin array. Use the row
one-norm of each $L_i$ of resolvent (2), valid by the same
segment test at any later time. The cost of varying an
inverse is $C\ell^C h q r^{-3/2}\|W\|_\infty$. Both
$h q r^{-3/2}$ and $q r^{-1/2}$ are at most $C/r$ since
$h\le r$ and $q\sqrt R=o(1)$.

For $P=K_t Z$, the second norms in the Gaussians of the
maxima of $P,\partial P$ are at most
$C\ell r^{-2},C\ell r^{-3}$ by heat (6) and the polynomial
auxiliary side. Thus the root $d_t$ of moments (1)
and the second contraction satisfy
$$
       d_t\le C\ell^C r^{-3},\qquad
       |\mathbb E_Z Y''[P,P]|\le C\ell^C r^{-4}.                    \tag{3}
$$
For the second bound, after the common outside row sum
of $h^{-1} L_i$, the four placements in resolvent §3
cost at most $C\ell^C$ times
$$
 \begin{aligned}
 &r^{-4},\quad h q r^{-3/2} r^{-4},\quad
 h^2 q r^{-3/2}r^{-4},\quad h r^{-2}r^{-3},
 \end{aligned}
$$
respectively. These are the twice varied leaf, the twice
varied $A$, two varied inverses and the mixed leaf and
inverse. Use $h^2 q r^{-3/2}\le q\sqrt r$.

For the part of $b_t$ linear in the drift, take (2) at
the single output with maxima over bonds within $D_0/16$
of that output, plus an error $e^{-c\ell^6}$. Indeed each
coefficient joining a varied bond to this output passes
through a chain of at most seven resolvents and fixed
Wilson contours or leaf shifts. At real fields the inverse
bound after conjugation by an exponential of rate $c/h$
is $Ch$ by [local bands §1](overlap_folded_bands_dec24.md).
All factors in this tail estimate apart from the
exponential cost at most polynomial powers on the auxiliary
torus. For the near part use the proof of (2) on an
increment cut to the indicated ball, with a cutoff equal
to one through $D_0/32$ and differences $C/D_0$.
Apply drift (4) to the resulting maxima. In the
subprobability norm a maximum costs at most the number
of terms to power $1/(2p)$ times the largest individual
norm. This factor is bounded here. Consequently
$$
 \|b_t\|_{p,\chi}\le
 C\ell^C\big(r^{-4}+r^{-1}(q r^{-5/2}+D(r))\big)+\epsilon_p.         \tag{4}
$$
The $D(r)$ here is the minimum of the two drift errors
in drift §3. Its integral is bounded in drift (5).
This step uses no independence between the kernel and
the drift.

## 2. Integrating both intervals

The norm of $Y(x)$ is gauge invariant by covariance of
the overlap and of all four leaves. The first two
derivatives required in moments (2) satisfy that estimate.
For the derivatives in the evolved field use the chains
above, including the second variations of $A$ and $F$.
For derivatives of this field use the relative kernels
in heat (6) and one variation of constants with the local
quadratic source in heat (3). With the spin array fixed,
every varied bond belongs to a connected chain to the output.
The number of factors on each path is bounded, times and
index counts cost polynomial powers, and the largest
length in an exponential is $C R$. This also proves the
estimate for the squared norm, by the product rule. The
translated comparison on the scalar can be done at the
frame chosen for each reference field.

In moments (3) take $s=R^2-1$. For $1\le r\le h$
use resolvent (5)–(7) and the deterministic drift estimate
including the true collar. For $h\le r\le R$ use (2)–(4).
With $dt=2r\,dr$ these give
$$
 \begin{aligned}
 \int_0^s\|d_t\|_{p,\chi}^2\,dt
 &\le C\ell^C\left(h^{-4}+
           q^2 h^{-2}\log h+\int_h^R r^{-5}\,dr\right)
         \le C'\ell^{C'}h^{-4},\\
 \int_0^{h^2-1}\|b_t\|_{p,\chi}\,dt
 &\le C\ell^C\left(q\log h+q/h+q^2 h\right)\le C'\ell^{C'}q,\\
 \int_{h^2-1}^s\|b_t\|_{p,\chi}\,dt
 &\le C\ell^C\left(h^{-2}+q h^{-3/2}+
                            \sqrt\beta\,h^{-2}\right)+\epsilon_p .
 \end{aligned}
$$
Here $qh\le C\ell^{32}$, $q/\beta\le q h^{-2}$.
The endpoint costs $C\ell^C q R^{-3/2}$ by (2).
Since $h^{-2}\le R^{-3/2}$, the moment inequality proves (1).

## 3. Initial readings and the original period

Take bounded deterministic spin profiles on the original
lift, with signed differences at most $C/h$. Transfer to
the auxiliary lift with the appropriate site signs and
multiply by a cutoff equal to one on the middle cube,
zero near the outer boundary with differences at most
$C/D_0$. This only changes the fixed constants. On
$u\le1$ the physical $Y$ on the inner cube and this
folded reading at time zero agree, after identification
of the axes, to $C_L\beta^{-L}$ for every fixed $L$.

Indeed telescope the six inverses through the partial
identification of [patches §2](overlap_folded_patches_dec24.md).
The Wilson and spin transport agree in the common interior.
The error of intertwining $A$ is exponentially small
when restricted on the left well inside that interior.
All remaining terms have a path from the inner cube across
a distance at least $cD_0$. For clarity even with an
unbounded original period, each resolvent block has bound
$Ch e^{-c\operatorname{dist}/h}$. Summing its absolute
values, retaining half the exponent, costs at most $Ch^5$
per row by the four-dimensional ball count. The fixed
contours obey the same rule at unit length. This pays
also for the unrestricted end of the vector and the
difference of the two clovers outside the middle cube.
There is no factor of the original period.

Allow any list of at most $\beta^{C_1}$ such profiles,
planes and inner sites in a box. Define failure using
only the original links internal to the outer cube by
$$
 \{u>1\}\ \cup\
 \left\{u\le1,\ \text{some initial folded reading
                   exceeds }\ell^D q R^{-3/2}\text{ in norm}\right\}.
                                                                    \tag{5}
$$
For any fixed $P_0$ one fixed $D$ suffices that, in
any $k$ separated boxes as in moments §3,
$$
          \mathbb P_{\rm g}\{\text{all }k\text{ fail}\}
                           \le \beta^{-P_0 k}.                     \tag{6}
$$
Use (1), the union bound in moments (4) with exponent
increased by $C_1+2$ and the same iteration as for
moments (5). With only the rectangle test, on a passing
box at $R=h$ the initial bound is $C\ell^C q/h$ by
resolvent (4), independently of the reading test.
Both bounds pass to the original $Y$ by the comparison
just proved. At $h=1$ the rectangle test alone gives
$Cq$ by exponential decay and the clover definition.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
