# Simultaneous failure counts in one physical lift

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C18 and D01.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Take [one good box (1)–(6)](overlap_current_flow_patch_dec24.md)
and [mass transfer (1)](overlap_current_flow_sea_dec24.md)
at **8a9ff3e9f73a1704ee4dfa34227c07a10bea0b48**.
Use the data of [the target](overlap_current_flow_target_dec24.md)
at **every** $0\le m\le1$ including the original massless
vacuum. We write $\eta=1/10^8$ in the estimates below.

## 1. A count on a torus of comparable logarithmic size

First suppose $\beta/\log N$ stays in a compact positive
interval. At each pair $h,R$ in one good box, partition
the torus into cubes of side $D_0$ and use their concentric
outer cubes. Take a deterministic list as in that note
for each cube (the lists may differ). Call a cube bad if
$$
 \{u>2\}\ \cup\
 \left\{u\le2,\ \text{some initial folded reading
            exceeds }2\ell^D q R^{-3/2}\text{ in norm}\right\}.       \tag{1}
$$
We may also use only the first test, in particular at $h=R=1$.
Let $L$ denote the number of bad cubes of this specification.
For any fixed rank $k$,
$$
 \boxed{\displaystyle
   Z_m^{-1}\int_{\{L>V\beta^{-3-\eta}\}}p_m^{[k]}d\mu_\beta
                       \le e^{-c V\ell\beta^{-3-\eta}} .}           \tag{2}
$$
One may impose this count simultaneously for polynomially
many choices of $h,R$, origins and tests. Constants in the
threshold for a reading can be chosen once for all these choices.

Indeed a cube passing [the pure test (5)](overlap_current_flow_patch_dec24.md)
at $U$ passes (1) at $\Psi_m U$. For rectangles the maximum
increase in $u$ is at most
$$
     C\sqrt{D_0}\,\|\Psi_m U-U\|_\infty/q_0=o(1)
$$
by telescoping. Work on both folds in the same frame chosen
for the first. Each link changes by at most the original
maximum, including reversed links and repeated vertices.
Join by the straight line in the framed logarithms. At
every intermediate point the segment bounds through $h$
hold with a fixed enlargement, since $\sqrt h$ times
the displacement is $o(q)$. The chart speed is bounded
by a constant times the displacement. By
[resolvent (7)](overlap_current_flow_resolvent_dec24.md)
the current changes at most by
$$
         C\ell^C h^{-1}\beta^{-3/2+9/50000}
                       =o(q R^{-3/2}),
$$
using $R^{3/2}/h\le h\le\sqrt\beta$.

Color the cubes by their four indices modulo $81$. In
each color center a grid of side $81D_0$ on them.
Twice this side divides $N$ eventually. The outer cube
and every required short-side neighborhood are strictly
inside its cell. For $j$ specified cubes in one color
the pure probability of simultaneous failure is at most
$\beta^{-P_0 j}$ by one good box (6). If the total exceeds
$V\beta^{-3-\eta}$, some color has at least
$j=\lceil V\beta^{-3-\eta}/81^4\rceil$ failures. Either
that is impossible or the union costs at most
$$
     81^4(eV/j)^j\beta^{-P_0 j}\le e^{-c V\ell\beta^{-3-\eta}}
$$
for $P_0=10$ and sufficiently large $\beta$. Take the
preimage under $\Psi_m$ and apply mass transfer (1).
The cost $C k\ell+C V\beta^{-3-2\eta}$ is absorbed even
after halving the rate. This proves (2).

## 2. An event on a single tile with no upper period condition

Take $n=16\cdot3^{j+c_0}$, $N=32\cdot3^i$ with
$i\ge j+c_0$, $c_0$ fixed as in the target. For a specified
tile $Q$ of side $n$ consider an event $E$ of its internal
links. Suppose on $2n$ at $v=\max(m,e^{-n^{1/3}})$ the event
on the first tile satisfies
$$
             \mathbb P_{v,2n}(E)\le e^{-c n^4\beta^{-B}}
                                                                    \tag{3}
$$
for some fixed $B>0$. Repeated reflections impose no
invariance condition on $E$. On every such $N$ we claim
$$
       \mathbb P_{m,N}(E)
          \le C\beta^B(1+\log n)n^{-1/3}.                          \tag{4}
$$
Use [massless boxes (3),(5)](overlap_massless_boxes_dec23.md)
on main **ecbd69174f58de0c81351b4601b8668d4b899e75**,
with the shifted weights, truncation length
$\lceil C_1 n^{1/3}\rceil$ and open comparison law at
$v$ there. Inside $E$ keep the heaviest joint boundary
bin of [the joining proof §2](overlap_thermal_boxes_pressure_dec23.md).
Its probability in the open law is at least
$e^{-C n^3}\mathbb P_{{\rm box},v}(E)$. Take sixteen
independent copies of that restriction, reflecting alternate
tiles in each of the four axes. The first is unreflected
and realizes $E$. The spin conjugation and sign change
leave the open weight invariant since its logarithm on
the compressed Hermitian matrix is even. Facing tangential
links agree within the bin diameter. The seam links in a
fixed small ball put the crossing plaquettes in the
positive collar. Including the log cost $C(1+\beta)n^3$
of this restriction, the trace error of massless boxes (3)
and the upper bound there on $Z_{v,2n}$, we have
$$
       \mathbb P_{v,2n}(E)
            \ge e^{-C n^{4-1/3}}
                         \mathbb P_{{\rm box},v}(E)^{16} .
$$
Thus (3) gives a bound by $e^{-c' n^4\beta^{-B}}$
on the open probability for large $j$. With
$P=\mathbb P_{m,N}|_Q$ and $Q'=\mathbb P_{{\rm box},v}$
the binary relative entropy inequality gives
$$
 P(E)\log(1/Q'(E))\le D_{\rm KL}(P\Vert Q')+\log2
          \le C n^4(1+\log n)n^{-1/3}+\log2 .
$$
The zero open probability case follows from absolute
continuity. This proves (4), also for a translated tile.
The upper bound is smaller than $\beta^{-M}$ for every
fixed $M$. It is a vacuum probability statement.

In particular count all cubes of (1) whose outer cubes
are contained in $Q$. Extend their lists to the $2n$
torus with the same origins, using the same deterministic
arrays on the given lifts. No continuation of an array
between different cubes is necessary. For failure of the bound
$$
        L_Q\le 16 n^4\beta^{-3-\eta}                                \tag{5}
$$
use (2) with $k=0$, $V=(2n)^4$ and then (4), for example
with $B=4$. This holds simultaneously for polynomially
many specifications with exceptional probability bounded
by $C_M\beta^{-M}$ for every fixed $M$. In particular
for each fixed $h$ test the lengths
$$
          h,2h,4h,\ldots \ \text{through }h^{4/3},
                          \quad\text{and }h^{4/3}\text{ itself}.
$$
Also impose the rectangle tests separately at $R=h$.
In applying (5) only cubes meeting a fixed interior physical
subbox and its polynomial enlargements in lattice units
will be needed. Their outer cubes are all contained in $Q$
eventually. No statement about a deleted weight on arbitrarily
large tori follows by applying relative entropy to the
vacuum alone.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
