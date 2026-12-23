# Local physical source control independent of the ambient overlap volume

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14, C18, D01, D02, D04 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the positive masses and arbitrary volumes (1)](overlap_thermal_boxes_pressure_dec23.md)
and [the uniform interval theorem (1)](overlap_thermal_boxes_slabs_dec23.md)
through **81fac1a38453ccf57bf1fcd44690306d4ee7f340**.
Fix one compact physical box for all tests. Constants may depend
on the box. A simultaneous translation with its chosen lift is
allowed, at the same cost.

## 1. A single event for the box

Allow the four- or six-run columns $v(x)=a^2R_x^T f(ax)$ of
[transverse §1](overlap_thermal_rows_transverse_dec23.md)
with either conjugation, any allowed width and origin and
tests supported in the fixed box. With $t=\beta^{-1/10}$
and $\Pi_t=\mathbf1_{[0,t]}(|D|)$, on an event of
$\mathbb P_m$ probability at least $1-C a\beta^5$,
$$
 \boxed{\displaystyle
                 \sup_v\|\Pi_t v\|_2\le C\beta^{-3/50}.}             \tag{1}
$$
The projection is on the **whole** ambient thermal lattice.
There is no factor of its physical volume. The statement
allows all the tests in the indicated box on the same event.
It does not assert a common event over translations of an
unbounded number of boxes.

Choose the fixed $c_0$ in pressure §1 large enough that a
tile $Q$ of side $n=16\cdot3^{j+c_0}$ contains the support
and a margin of at least two physical units on each side.
For $i\ge j+c_0$ translate the tiling so this holds. All
paths to the test sites, the spatial shifts in $K_h$ with
$h=\lfloor\beta^{1/25}\rfloor$, and a further
$\lceil\beta^{1/10}\rceil+10$ lattice steps about the
support lie strictly inside the tile. Take the spin seam
outside this region. If $i<j+c_0$ there are only finitely
many possible physical periods $3^{i-j}$. Use transverse
and [projection §§1–2](overlap_thermal_rows_projection_dec23.md)
on the whole torus for them, with a bounded constant.
Their proofs use $d$ only through $aN=d$, the grid
divisibilities, the fixed bounds on $\beta/\log N$ and
$d\le C\ell$. At fixed small physical period use a torus
test or fixed lifts, with constants for the finite cover.

On $Q$ consider the following two failures, using the
original $L=\lceil\beta\ell^2\rceil$:
$$
 \sum_{p\ {\rm internal\ faces}}E_p>C n^4\ell/\beta,\qquad
   \sup_v\|K_h v\|_2^2>C(an)^4(h^{-3}+\beta^{-1/6}).
$$
Both tests only use internal links. For the first, the
open pure integral with the shifted weights is at least
$e^{-C n^4\ell}$ by restricting every internal link
to a ball of radius $c/\sqrt\beta$ about one. The collar
is then bounded below and the shifted Wilson weight is
at least a constant per face. Since each shifted factor is
at most $e^{-\beta E_p}$, a large choice of the displayed
constant gives a failure probability at most $e^{-c n^4\ell}$.

For the second repeat [the conditional reveal §§2–3](overlap_thermal_rows_transverse_dec23.md)
on the **open pure** probability. For clarity:

* Free only the time bonds on lines of the indicated parity
  that have all six incident faces internal. This includes
  every bond of the windows in use. At most one bond is free
  per face. The good-bond rule uses just the conditioned
  links. Failure of the energy test being excluded only
  in the deterministic count, discarded windows charge
  at most $C n^4\ell/\beta$ terms. The initial strip of each
  cell charges at most $C n^4 L/u$ terms at fine width
  $u\ge\beta^2$, including the two partial cell layers
  by counting in the enlarged tile.
* Reveal windows in the ordinary lifted time order. For one
  residue and one offset pair there are at most $1+n/L$
  windows of times and $n^3$ lines each. All earlier time
  bonds of the two paths precede the new window. A newly
  revealed line changes either component of the time sum by
  at most four. The martingale estimate gives failure at
  threshold $n^4\beta^{-1/6}/L$ at most
  $4\exp(-c n^4\beta^{-1/3}/L)$. Unused bonds outside the
  window can be revealed before the next time step. The
  mean of a good surviving term costs $e^{-cL/(2\beta)}$.
* The net in transverse §3 now costs
  $C\ell(n^4/u^4+(an)^4\beta^{2/3})$ in the logarithm.
  Only cells reaching the box are needed. Translated origins
  give at most $u^4$ grids per width, since only the offset
  modulo the width matters in this lift. Thus no factor
  depending on the outside period enters even the union bound.

Both open pure probabilities together are at most
$e^{-A_0 n^4s}$ for any fixed $A_0$ eventually, since
$\beta^{-1/3}/(Ls)\to\infty$. By (5) of pressure and
Cauchy–Schwarz, the union has $\mathbb P_{\rm box}$
probability at most $e^{-n^4 s}$. Denote the union by
$\mathcal B$. The binary entropy inequality and pressure
(4) now yield on the original torus
$$
 \mathbb P_m(\mathcal B)\le
      \frac{C n^3\beta^3+\log 2}{n^4s}
                 \le C a\beta^5 .                                    \tag{2}
$$
In fact for probabilities $\mu,\nu$ the two-set divergence
bounds $\mu(\mathcal B)\log[1/\nu(\mathcal B)]-\log 2$
from above. This use of a **surface** entropy relative to
the open sea law is necessary here. A volume entropy
relative to the pure law would not give (2).

To conclude use the same cutoff $\chi$ about $\{W>t^2\}$
as in projection §1, on the full torus. Only bad sites at
distance at most $r=\lceil1/t\rceil$ from the support can
contribute to $(1-\chi)v$. All the needed plaquettes are
among the internal ones. Their squared $W$ sum there is
at most $C n^4\ell/\beta$. Thus off $\mathcal B$,
$$
    \|(1-\chi)v\|_2\le
           C(an)^2 r^2\ell^{1/2}/(\sqrt\beta\,t^2)
                   \le C'\ell^{1/2}\beta^{-1/10}.
$$
The full-space commutator and localized Wilson form give
the other two terms $C h t$ and $C(h^{-3/2}+\beta^{-1/12})$
without a volume factor since $\|v\|_2\le C$. All three
are bounded by $C\beta^{-3/50}$. This proves (1) including
cutoff fields with an exact kernel.

## 2. Exterior series and the common physical limit

Use the corrected exponential $H$, mixed part $H_{\rm mix}$
and exterior norm at total radius at most $R$ from
[series (1)–(3)](overlap_thermal_rows_series_dec23.md).
Use these paths for ordinary tags and also allow the
actual ternary equation paths. Then uniformly for (1)
of pressure,
$$
 \boxed{\displaystyle
 \mathbb E_m\sup\|H-H_{\rm mix}\|_r\le C_R\beta^{-1/50}.}             \tag{3}
$$
Indeed (1) at both ends gives the ordinary entry bound
$C[(a/m)\beta^{-3/25}+a\beta^{1/10}]$. The complement
in (2) costs in the full exponential at most
$C a\beta^5\exp(C_R(1+\beta^{1/10}))$, smaller than every
inverse power of $\beta$ since $\log(1/a)$ grows linearly
in $\beta$. This proves (3) by the same exponential
difference estimate. In particular four ordinary tags,
including the term with two exact-kernel propagators, have
absolute first moment at most $C\beta^{-1/25}$ by the
three-pairing calculation of series §2. At most one
ordinary ternary tag is allowed in (3) with right side
$C_R\beta^{-1/100}$ if $m\ge a\beta^{-1/20}$, by projecting
one end of a pair with that tag. The supremum concerns the
ordinary error only, on the fixed support.

For the three families on nested physical grids of
[frames §§1–4](overlap_thermal_rows_frames_dec23.md)
use deterministic labels and its table of shared connectors.
Take either the fixed physical torus or any sequence of
periods tending to infinity, with the fixed enlarged box
inside eventually in the latter case. Uniformly for all
periods containing that box with the above margin, the
sum of coefficient variation errors for a fixed list of
$q$ subdivided physical gauge edges is bounded by
$$
 C_R\left[
      \beta^{-1/50}
     +(aP+P^{-1}+\beta^{-1/16}\ell^{21})^{1/2}
     +q^{3/2}\beta^{-1/16}\ell^{20}\right],\qquad P=\lceil\beta^{14}\rceil .
                                                                         \tag{4}
$$
For the one extra ordinary tag replace the first power as
above. For balanced degrees alone that power is unnecessary
and both lists may use the ternary paths. Indeed the moving
line calculation in frames §§2–3 now uses [slabs (1) and
§4](overlap_thermal_boxes_slabs_dec23.md). Its exceptional
position estimates concern only the fixed box. The number
of ternary places in a test path is at most $j$, independently
of $i$. All other costs in frames §4 are support and grid
constants. This proves (4) and its $C^{6n'+2}$ distributional
version at any fixed total degree $n'$ by series §3.

Every error in (4) tends to zero along (1) of pressure,
independently of the rate of volume growth. This extends
the simultaneous limit on this family. It makes no claim
at strictly zero sea mass on unrestricted volumes.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
