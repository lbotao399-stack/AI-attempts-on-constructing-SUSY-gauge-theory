# All orders of the signed Wilson series with independently routed sources

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18 and D01–D04. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Keep the [original tests and signs](wilson_thermal_rows_target_dec23.md)
and [paths (1)–(2)](wilson_thermal_rows_paths_dec23.md) at
**33245280cdcf981ca7021e83eaf15924e821d547**.

## 1. A norm before smearing the individual sites

Let $H$ be the physical density of the corrected exterior
exponential, with the observations and normalization of paths
§2. Write $H_{k,p}$ for the part with $k$ equation and $k+p$
ordinary tags. Negative or odd $p$ gives zero. For $p=0$ write
$H_{\rm mix}=\sum_{k\ge0}H_{k,0}$. This is the **integrated**
exponential of the actual mixed entries (1) of the target.
In particular $H_{0,0}=H_\emptyset$.

For nonnegative radii $r_i$ sum the $\mathcal A_s$ norms of the
ordered exterior coefficients with weight the product of their
tag radii. Denote this norm by $\|\cdot\|_r$. At each site
require
$$
 \sum_{i\ {\rm equation\ tags\ here}} r_i\le R_1,\qquad
 \sum_{i\ {\rm ordinary\ tags\ here}} r_i\le R_2 .
$$
Both lists, their radii and their individual paths are
deterministic. There is no bound on the total number of tags.
For constants $C,D$ independent of $k,p$ and with
$B=\lceil\beta^6\rceil$ we obtain
$$
 \boxed{\displaystyle
 \|H_{k,p}\|_r
   \le C\,\frac{(C R_1 R_2)^k}{k!}
                   (C R_2 B^4\sqrt a)^p .}                         \tag{1}
$$
In particular, uniformly for $R_1,R_2\le R$ with any fixed
$R<\infty$, for all sufficiently large cutoffs,
$$
 \boxed{\displaystyle
 \|H_{\rm mix}\|_r+\|H\|_r\le C_R,\qquad
 \|H-H_{\rm mix}\|_r\le C_R a B^8 .}                                \tag{2}
$$
The same assertions hold with each density divided by
$H_\emptyset$ by the inversion estimate of paths §2.
More generally (1) sums for bounded $R_1R_2$ and
$C R_2 B^4\sqrt a<1$, with the even geometric sum.
These estimates include all collisions, without imposing
any regularity on the dependence of a row or its path on its
site. They apply by exhaustion to summable countable lists
at each site.

## 2. Placement count with constants independent of degree

Use the equation identity before estimating. Each mixed pair
has one common site and carries two paths. There are $k$ such
sites with weights $a^4$ each. Hold them and all their chosen
tags fixed initially. There are $p$ surplus endpoints with
weights $a^{5/2}$, carrying one path each. Spin and color
components cost at most $C^{2k+p}$ upon expansion. Put
$n=2k+p$. The Fourier cost for any one assignment of tags
and positions is bounded by
$$
          C^{1+n}(1+n)^D e^{-c\beta^2 h}
$$
by paths (2), if $h$ surplus endpoints have private final
intervals of $B$ bonds away from the observed edges.

Build a directed graph on the $p$ surplus positions.
For each one choose a single destination by the following
rules, breaking ties in fixed order. Distances are fine
maximum distances in the common lift.

1. If the position is within $2B$ of a grid edge or corner
   of the finest grid in the enlarged box, direct it to the
   fixed set of these edges and corners.
2. Otherwise, if it is within $2B$ of another path, including
   an endpoint, direct it to that path. This can be a mixed
   path or a different surplus path.
3. Otherwise leave it without an outgoing arrow.

The last kind has length at least $B$ available on its path
since its corner belongs to the first set. Every one of its
last $B$ bonds is within distance $B$ of its endpoint. They
avoid the other paths and all observed edges. Thus (2) of
paths applies to **all** such positions simultaneously, with
$h$ their number. The graph has at most $(n+2)^p$ choices.
We now bound the weighted placements for a fixed graph.
Sum over the allowed tags at each position at cost $R_2$
per surplus endpoint. The following counts remain valid
with this summation since the path of a placed target is
known once its site and tag are specified.

* A position without an arrow has at most $C a^{-4}$ choices.
  Including its suppression and site weight costs at most
  $C a^{-3/2}e^{-c\beta^2}\le C\sqrt a$ since $\log(1/a)\le C\beta$.
* Once the target of an arrow is placed, the source has at
  most $C a^{-1}B^4$ choices, as each target path and the
  fixed grid set have length at most $C/a$ in the box.
  Thus it costs at most $C a^{3/2} B^4$.
* On a two-cycle, coordinatewise monotonicity and the two
  arrows force each endpoint to be within $2B$ of the other:
  each coordinate is at most the corresponding target
  coordinate plus $2B$ in both directions. The two placements
  together cost at most $C a^5 a^{-4}B^4=C a B^4$.
* On a cycle of length $v\ge3$ place one endpoint freely
  and use the second rule along the other $v-1$ arrows
  in reverse order, dropping the closing condition. The cost
  is at most
  $$
      C^v a^{5v/2}a^{-4}(a^{-1}B^4)^{v-1}
        =C^v a^{3v/2-3}B^{4(v-1)}
        \le (C\sqrt a B^4)^v .
  $$
  This avoids a volume factor growing as a power of $v$
  for **each** cycle member.

Process every remaining incoming tree in reverse arrow order.
Mixed sites cost at most $C R_1 R_2$ each since their two
radii are summed at one position and
$a^4$ times the number of sites in the box stays bounded.
No suppression at a mixed site has been used.

## 3. The factorials

Label the $k$ pairs and the $p$ surplus tags temporarily.
Every term with distinct tags occurs $k!p!$ times, by
permuting whole pairs and separately permuting surplus labels.
The signs have modulus one. Counting ordered placements and
dropping distinctness after this division gives
$$
 \|H_{k,p}\|_r\le
       C^{1+n}(1+n)^D
       \frac{(R_1R_2)^k}{k!}
       \frac{(n+2)^p}{p!}
       (R_2\sqrt a B^4)^p .
$$
The two extra factors are at most $C_D^{1+n}$ and $e^{n+2}$
respectively. This proves (1), then (2) by summing the
exponential and the even geometric series beginning at $p=2$.

A smeared tag can be used at all sites by the exterior
homomorphism from the local tags to that common tag, multiplying
by its site test values. The triangle inequality charges their
moduli through the site radii. At fixed order this proof also
bounds arbitrary bounded **joint** position tests: pair the
distinct labeled slots with the test after position expansion,
and use its supremum. In particular the estimate of the surplus
applies to ordered fields by their usual permutation sign. With
arbitrary paths the mixed integral itself has not yet been
identified by (1)–(2).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
