# The signed Wilson series on a polygonal graph and independent rays

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, D01, D04, D06 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Keep [the two domains, charges and lifts](wilson_radial_target_dec23.md)
and [the two path prescriptions](wilson_radial_geometry_dec23.md)
at **c0582af7e68f402a713bd7153aed1f82ac9fcfb0**.
Take finitely many fixed anchors in a compact box, the fine
sites there and a fixed polygonal graph with $q$ distinct
elementary segments. A tag at a site can use any one of those
anchors, independently of the other tags even at the same site.

Use the exterior sum of [the series §1](wilson_thermal_rows_series_dec23.md),
blob **d4fe2ead98e2f08865ea925a43ded540934328d9**.
Each coefficient is a density on the $q$ products $W$ relative
to product probability Haar, in units of $Z_1$. Its norm
$\mathcal A_s$ is the sum of absolute Fourier entries with
weight $(1+l)^{1+s}$ for each edge of doubled spin $l$ as
in [paths §2](wilson_thermal_rows_paths_dec23.md),
blob **82e9a2f3cfd7444cc2e1dcd41d68686df658fa56**.
Here $s$ is any fixed nonnegative integer. Multiply this norm
by the product of the radii of the occurring tags and sum to
obtain $\|\cdot\|_r$. At **each** site the sum of equation
radii is at most $R_1$ and that of ordinary radii at most $R_2$.

## 1. Uniform Fourier estimates on the graph

Write $\mathcal I[\mathcal O]$ for this signed density for a
product of $p$ unit site rows and $n$ adjoint entries of the
moving paths, before the powers of $a$. Allow reversed and
complex conjugate readings. If $h$ of those paths have each
a straight interval of at least $B/4$ bonds used just once
and avoided by all other paths and all graph edges, then
$$
 \boxed{\displaystyle
  \mathcal A_s(\mathcal I[\mathcal O])
        \le C^{1+n+p}(1+n)^D e^{-c B h/\beta}.}                     \tag{1}
$$
The constants may depend on the fixed graph, box and $s$.
No cost is charged per tick. This statement also holds
with a fixed number of extra paths, split into $w$
coordinate-monotone pieces in total, increasing $n$ by
$w$ and paying $C^w$ for the end indices. The selected
intervals must avoid the added pieces.

Use [the simultaneous strip estimate (1)–(3)](wilson_cell_strips_dec22.md),
blob **8b1b08810f3ba71ff450245649eeb9fdb91e2af6**.
Here is why the sign choices along the axes cost nothing.
For either of the two real transfers, reverse each carrier
separately if it is decreasing in the transfer coordinate,
conjugating the corresponding entry. Then it crosses every
cut at most once. The other coordinates have no restriction
in that real estimate. In the continued estimate use only
the selected **straight** pieces in the remaining directions.
For a negative run use the conjugate transpose of its positive
product with the endpoints exchanged. The continuation therefore
uses the same positive bonds, independent of the orientations
of the undeformed carriers. Splitting out a selected adjoint
piece costs at most nine in endpoint sums. The cylinder version
of the strip estimate uses just the two original length bounds
and the ratio of spin traces once. It applies on the present
sequence by the length checks of paths §1.

For the Fourier coefficient with labels $l_e$, each observed
product uses at most three monotone carriers by geometry §1.
Each extra cut costs a fixed power of the dimension. On the
isolated axial run of length at least $\eta/(2a)$ supplied
there, every moving path meets the bonds in at most one
consecutive portion by monotonicity. Cut at all such endpoints.
There is a piece of length
$$
                     J\ge\frac{\eta}{2a(2n+1)}
$$
used fully or not at all by each moving path. No other graph
representative uses it. Use the strip Fourier expansion on
that piece, with one common fresh variable for all carriers
and inverses. Conditional on the remaining fine links the
actual product on the piece can be solved for by one of
its links in reference Haar. Thus the densities exist
also at finite cutoff. For the nonconstant terms the actual
piece enters as a separate doubled spin $v$. The tensor rule
requires $v\ge(l_e-2n)_+$, also allowing the constant term
at $v=0$. A fixed additional number of cuts in the observed
carrier changes only the fixed dimension exponent $D_s$.
Consequently each edge costs at most
$$
       C_s\sum_{\substack{v\ge0\\{\rm spins}}}(1+v)^5 e^{-c vJ/\beta}
                  \sum_{\substack{0\le l\le v+2n\\{\rm spins}}}
                          (1+l)^{D_s}
                        \le C_s'(1+n)^{D_s'} .
$$
For $J\ge\beta$ this follows by exponential summation.
Otherwise $\eta/(2a)>\beta^2$ eventually forces
$\beta\le C(1+n)$, and use $J\ge1$. The fresh matrices
in any other carrier may occupy one bond of the piece,
with identities on the rest. No new dimensions per meeting
are needed. Applying the simultaneous estimate on all
selected intervals and Fourier pieces proves (1).

In particular the vacuum density $H_\emptyset$ obeys
$$
       \mathcal A_s(H_\emptyset-1)
                        \le C_s e^{-c\eta/(a\beta)} .                \tag{2}
$$
Indeed for a nonzero graph label use the full isolated run,
with no other insertion. The constant coefficient is exactly
one. The same estimate with possibly smaller $c$ holds for
$H_\emptyset^{-1}-1$ by submultiplication and the geometric
series. Inversion here concerns the integrated vacuum on
the graph, never a Pfaffian at a single configuration.

## 2. Opposite orientations in the full exterior sum

Let $H_{k,p}$ be the term with $k$ equations and $k+p$
ordinary tags, $p\ge0$ even, and $H$ their sum. All other
terms vanish by the undivided equation identity. Put
$$
                        \epsilon=B^4\eta^{1/4}.
$$
For every sufficiently small spacing, simultaneously in $k,p$,
$$
 \boxed{\displaystyle
   \|H_{k,p}\|_r\le
            C\frac{(C R_1 R_2)^k}{k!}(C R_2\epsilon)^p .}            \tag{3}
$$
Use the directed placements in series §§2–3 with the following
changes. First fix all $k$ mixed positions and tags. Each gives
$a^4$ and two carriers. For a surplus endpoint allow these
possibilities in order.

* It lies within $10MB$ fine units in maximum distance of
  its anchor, or within $2B$ fine units of the observed
  graph. Its weighted count is bounded by
  $C a^{5/2}((MB)^4+a^{-1}B^4)\le C a^{3/2}B^4$.
* It lies within $2B$ fine units of any other path, including
  a mixed one. Draw one arrow to such a path, choosing
  deterministically in case of ties.
* Otherwise the last $B$ bonds supply a straight interval
  as in geometry §2. It is disjoint from all other insertions
  of links. Use (1) on all such ends together. Each of them
  then costs $C a^{-3/2} e^{-c B/\beta}\le C\epsilon$.

The norm convention for the fine neighborhoods can be taken
to be maximum distance throughout, enlarging Euclidean radii
by a factor two in the geometric counts. There are at most
$(2k+p+2)^p$ directed choices. With the destination placed,
one incoming arrow costs at most $C a^{3/2}B^4$. On a
directed two-cycle apply geometry (1), paying
$C B^4\sqrt\eta\le C\epsilon^2$ including both positions.
This is where using only the count for a path neighborhood
would fail. On a cycle of length $v\ge3$ use one unrestricted
position and $v-1$ arrows in reverse order. Their cost is
at most
$$
     C^v a^{3v/2-3}B^{4(v-1)}\le (C\epsilon)^v .
$$
Then place all incoming trees. Anchor choices in counting
cycles can be summed first at a fixed exponential cost per
tag. At every position the allowed tag sums cost at most
their original radius sums. Divide by $k!p!$ for labeling
whole mixed pairs and the separate surplus endpoints.
For $p>0$,
$$
       (2k+p+2)^p/p!\le e^p(1+(2k+2)/p)^p\le e^{p+2k+2}.
$$
The fixed polynomial in (1) is bounded by a constant to
power $1+2k+p$. With the bounded physical volume for each
mixed position this proves (3).

## 3. Joint limit and the ordinary directions

In source order let $E$ be the exterior exponential with only
the following mixed contractions. At the same fine position
and the same anchor use $-a^4 C^{-1}$ with the identity
on color. At distinct positions or distinct anchors use zero.
Its density on the graph is constant. For $R_1,R_2\le R$
and fixed finite $R$,
$$
 \boxed{\displaystyle
 \|H-E\|_r+\|H/H_\emptyset-E\|_r
                 \le C_R\left(B^8\sqrt\eta+\eta^3+
                                             e^{-cB/\beta}\right).} \tag{4}
$$
In fact (3) sums over $p\ge2$ with cost $C_R\epsilon^2$.
For $p=0$ with equal anchors in every pair the two paths
cancel exactly at every pair. This part gives $H_\emptyset E$.
Otherwise label one mixed pair with unequal anchors. For
fixed other positions apply geometry (2) to both paths of
every other pair and to the observed graph, costing
$C(1+k)\eta^3$ in the marked position. On the exceptional
set apply (1) with $h=0$. Off it take $h=1$ since
$c\eta^2/a>B$. The possible choice of a marked pair costs
at most $k$. These fixed polynomials in $k$ sum against
$(C R^2)^k/k!$. Equations (1)–(2) and submultiplication
prove (4).

All assertions allow countable lists with summable radii by
exhaustion. Equal-site repeated tags are included. The nonzero
mixed contractions are signed contacts. The estimate gives
no nonzero separated fermion propagation.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
