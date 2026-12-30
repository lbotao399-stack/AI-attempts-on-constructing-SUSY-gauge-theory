# Paying for repeated curvature patterns in the actual low deletion

Throughout [Rough](Rough.md)'s setting, let
$$
 G_0=\int g_0\,dU,\quad z_0=\int g_0 c_0\,dU,\quad
 \mathcal L_j(E)=w^j\int_{E,\ s\le w} H_j\,d\mu_0,\qquad j=1,2 .
$$
Here $dU$ is product probability Haar, $d\mu_0=g_0 dU$,
$g_0=\prod_f W_\beta(U_f)$ and $c_0=H_0$.
The domain is the untwisted gauge field space, with all admitted
components and possible excess zero modes. O, T refer to the exact
precedents in [Rough](Rough.md). We prove a bound for $\mathcal L_j$
on events depending on potentially far fewer than $V$ plaquettes.
The events can lie entirely outside T (T13). The constants are
uniform along the fixed physical logarithmic fit in the range
of the pressure input below.

## 1. A transfer inequality

Write $\mathbb P_{\rm g}(E)=G_0^{-1}\int_E g_0\,dU$.
For the side sequence $N=32\cdot3^i$, $\beta/\log N$ in a compact
positive interval, put $u=1/\beta\le1$ and
$\mathfrak s=(1+\log\beta)^{33}\beta^{-3/2}$. Use the massless
$p=2$ case of [AP pressure (3)](../../overlap_adjoint_20261205/overlap_spin_pressure_dec25.md#L69-L101)
including its dependencies. With $C_0(u)=\prod_i\max(u,\sigma_i)$
once per skew pair this gives
$$
 \int g_0 C_0(u)^2 dU\le (z_0^2/G_0)\exp(C V\mathfrak s).
$$
In particular, with a fixed pressure constant $C_*$,
$$
 \boxed{\quad
 \mathcal L_j(E)\le (w\beta)^j z_0
              e^{C_* V\mathfrak s}\sqrt{\mathbb P_{\rm g}(E)} .
 \quad}                                                           \tag{P1}
$$
Indeed $H_j\le u^{-j}C_0(u)$ also at zeros. Use Cauchy–Schwarz
in the **same** law with the event indicator on one side.
Restricting the first application to $s\le w$ only improves the
bound. There is no factorization of a joint fermion expectation.
The clipped product is used only in an upper bound. No mass deformation
enters any integrand defining $\mathcal L_j$. The original vacuum
is positive here by the tree estimate in T §3.1. Without any pressure
assumption (P1) holds with $z_0 e^{C_* V\mathfrak s}$ replaced by
$\sqrt{G_0\int g_0 C_0(u)^2 dU}$.

Also, exactly,
$$
 \mathcal L_1(E)^2\le\mathcal L_2(E)
                    \int_{E,\ s\le w} c_0\,d\mu_0,                 \tag{P2}
$$
since $H_1^2=H_0H_2$ by O (O1). No cancellation of a vacuum
factor at rank loss is needed. Thus a constant-cost second
deletion bound suffices for both, including on any leftover set.

## 2. Joint tails without a global entropy loss

For a unit four-cube $K$ set
$E_K=\frac14\sum_{f\subset K}(1-\operatorname{Tr}(U_f)/2)$,
so each plaquette contributes in four cubes. The deficit is half
the squared chord. If $S$ is any fixed set of unit cubes,
$$
 \mathbb E_{\rm g}\exp\!\left(\tfrac12\beta\sum_{K\in S}E_K\right)
                           \le e^{C |S|}.                          \tag{P3}
$$
Compare the [one-block reflection bound](../../overlap_adjoint_20261205/pure_charge_susceptibility_reflection.md#L22-L40).
Here one needs multimark control including odd slab widths on
an even torus. A direct proof follows.

Let $Z(S)$ be the unnormalized marked integral and $\Lambda$
the set of all cubes. Normalize the score
$$
      F(S)= Z(S)/(Z(\varnothing)^{1-|S|/V}Z(\Lambda)^{|S|/V}).
$$
Across any pair of antipodal **site** planes each plaquette lies
in a closed half. Split tangential weights on the planes equally,
and put the factors for marked cubes wholly in their respective
halves. Conditional on the tangential plane links, integration
in the two open halves and their incident edges factors. Reflection
fixes the conditioned variables, preserves Haar and sends every
face weight to its counterpart by centrality and inversion symmetry.
Cauchy–Schwarz on the conditioned arrays yields
$F(S)^2\le F(S_+)F(S_-)$, where $S_\pm$ doubles one of the two
marked patterns by reflection. The number of marks adds correctly
across the two copies. Among maximizers of $F$ choose one with the
fewest unlike adjacent pairs of cubes. A nonconstant pattern has
a plane through one such interface. Both reflected copies would
be maximizers, with all cut interfaces removed and all others
doubled in the combined count. This contradicts minimality.
Constant patterns score one.

Finally $Z(\Lambda)/Z(\varnothing)\le e^{CV}$. For the numerator
use $W_*^{6V}$ times the Wilson deficit suppression at $\beta/2$,
keeping the $3V-3N^3$ triangular Haar faces from T (T12).
For the denominator use the tree with $3V+1$ chords of radius
$c/\sqrt\beta$. The remaining loss $O(N^3\log\beta)$ is $O(V)$.
This proves (P3) using only finite pure gauge integration.

For a fixed set $I$ of $m$ marked positive links with no common
incident face, call a mark hot if **any** of its six incident
chords exceeds $A/\sqrt\beta$. Choose one adjacent cube for
each incident face, taking their union. This deterministic set
has size at most $6m$. If all marks in $I$ are hot, at least
$m$ distinct faces contribute. Hence
$$
 \mathbb P_{\rm g}(\text{all marks hot})
     \le \exp[(C_1-A^2/16)m].                                     \tag{P4}
$$
It holds for every subset with its own cardinality. This local
cost is needed below even for subextensive arrays.

## 3. Link tests and arbitrary untouched scenery

Condition on every unmarked link. Under $g_0\,dU$ the marked links
are conditionally independent, each with its own six incident
factors. This assertion concerns only the gauge integral used in
(P1). Fix $A$ large, independent of $N$. For a mark $i$ choose
one incident plaquette $P_i$ and a Borel target set $\mathcal T_i$
of fundamental matrices depending on any unmarked links, with
$$
 {\rm Haar}\{\mathcal T_i\cap\{\|P-1\|\le A/\sqrt\beta\}\}
                     \le \delta\,\beta^{-3/2}.                     \tag{P5}
$$
The test may also be chosen using **earlier** revealed marked
links in a fixed order if the bound is uniform over the past.
All unmarked links may be used jointly, including for transports.
On the cold set for this mark, the conditional probability
of hitting the target **and** being cold is at most $C_A\delta$.
Indeed (P5) measures marked link Haar since the plaquette contains
that link once. The numerator is at most $W_*^6\delta\beta^{-3/2}$.
If there is any cold candidate, varying its link in a ball of
radius $1/\sqrt\beta$ keeps the six chords below
$(A+1)/\sqrt\beta$. Smooth positivity near the maximum of the bump
correlation gives a denominator at least
$c_A W_*^6\beta^{-3/2}$. If no candidate exists the numerator
vanishes. Exterior arrays with zero conditional normalizer make
no contribution.

Call a hit either hot or in the target. For every $J\subset I$,
$$
 \mathbb P_{\rm g}(\text{every }i\in J\text{ hits})\le p^{|J|},
 \qquad p=C_A\delta+\exp(C_1-A^2/16).                             \tag{P6}
$$
Expand by the exact hot subset $K\subset J$. Given unmarked links
and the values of all the hot-subset links, integrate the remaining
tests in reverse order. Each cold test costs $C_A\delta$. Earlier
tests can depend only on the past, and hotness at a fixed mark
depends on that single link and the unmarked array. Integrate the
requirement that all of $K$ be hot using (P4) and sum over $K$.
The same argument allows additional failure types controlled by
small conditional Haar volumes, adding their costs.

For $0<\gamma<1$ and $x>0$, multiplying out
$\prod_{i\in I}(1+x\mathbf1_{\rm hit,i})$ and using (P6) yields
$$
 \mathbb P_{\rm g}(\#\text{hits}\ge\gamma m)
       \le \left(\frac{1+px}{(1+x)^\gamma}\right)^m.               \tag{P7}
$$
Choose a desired rate $D>0$ first. Take $x$ so large that
$\gamma\log(1+x)>D+1$, then $A$ so large and $\delta$ so small
that $px\le1$. For a collection of at most $e^{H m}$ fixed
array and test rules, let $\mathcal E$ be the event of reaching
this fraction by **any** rule. Taking $D>H$ gives
$$
 \mathcal L_j(\mathcal E)
    \le z_0 (w\beta)^j \exp[C_* V\mathfrak s-(D-H)m/2].
                                                                    \tag{P8}
$$
In particular this costs $e^{-c m} z_0$ whenever
$m\ge K V\mathfrak s$ with $K$ sufficiently large. This scale is
$o(V)$ but can be ineffective at practical sizes. It is a cost
of the available pressure error. A data-chosen subset among
$\binom{4V}m$ possibilities is not free. A fixed starting point
with bounded branching at every step and finitely many local
test choices per step is affordable, even allowing all starting
sites at this scale. For example connected sets of $m$ cells on
a bounded-degree lattice are encoded by walks of length $2(m-1)$
traversing a spanning tree, with the starting site specified.

## 4. Two concrete removals from the complement

Take marked links in direction 1 at sites of a spacing-four grid.
Use $P_i=U_{12}(x_i)$. Distinct marks share no plaquette.
The following events use actual local loops and no spectral input.

* **Repetitions.** Require the deficit of $P_i$ to agree with
  that of $U_{12}(x_i+\hat3)$ to within $\xi/\beta$.
  The latter never uses a marked link. Normalized Haar at chord
  $r$ has density $(2/\pi)r^2\sqrt{1-r^2/4}$, so in the variable
  $r^2/2$ the density on the cold range is at most
  $2 A/(\pi\sqrt\beta)$. Thus one may take
  $\delta=4A\xi/\pi$. The same proof works for any predicted
  deficit chosen as in §3. On (R1), (R2) gives
  $\beta(1-\operatorname{Tr}(P_i)/2)=A_0^2/2+o(1)$ and the
  same for its neighbor. Every mark repeats eventually for any
  fixed $\xi>0$. One can choose $A$ large enough to keep those
  configurations cold. More generally (P8) pays even for a
  fixed fraction of such agreements among $m\ge K V\mathfrak s$
  selected sites. No other agreement with a Bloch ansatz or a
  flat field is required. In particular the test can use constant
  target $A_0^2/(2\beta)$ and exclude a positive fraction of faces
  in a thin **nonzero** annulus above the T (T13) cutoff.

* **Near-commutation.** At the same sites use
  $Q_i=U_{34}(x_i)$ and two separate lists of marks, first the
  direction-1 array and separately the direction-3 array at the
  same sites. Within each list the separation condition holds.
  Apply (P8) to direction 3 to pay a fraction of $Q_i$ outside
  $[b/\sqrt\beta,A/\sqrt\beta]$ in chord. The low end costs
  $\delta\le C b^3$ by radial integration. For the direction-1
  tests take $Q_i$ in that range, now known from the unmarked
  scenery. In quaternion coordinates $P=p_0+i p\cdot\sigma$,
  $Q=q_0+i q\cdot\sigma$, the additive commutator norm is
  $2|p\times q|$. The target $\|P_i Q_i-Q_i P_i\|\le\xi/\beta$
  on the cold range for $P_i$ restricts $p$ to a cylinder of
  radius $C\xi/(b\sqrt\beta)$ and length $\le2A/\sqrt\beta$,
  since $|q|\ge b/(2\sqrt\beta)$. The local Haar density in $p$
  is bounded there. Use $\delta=C A\xi^2/b^2$ in (P5).
  Take the target empty when $Q_i$ is outside its required range.
  A union bound with fraction $\gamma/2$ in each of the two
  applications pays, at any fixed $0<\gamma<1$, for
  a fraction $\gamma$ of sites failing the joint requirements
  of a cold $P_i$, a $Q_i$ in range and a commutator larger than
  $\xi/\beta$. First choose $A$, then $b$, then $\xi$.
  The two lists are never treated as jointly independent.

For sites passing the second test the two loops already give
$\sum_{L=P_i,Q_i}|(\operatorname{Ad}L-1)v|^2\ge c\beta^{-1}|v|^2$.
Indeed the left side is $4\sum_{u=p,q}|u\times v|^2$, and the
small eigenvalue of the two-vector Gram matrix is bounded below
by $|p\times q|^2/(|p|^2+|q|^2)$. The same identity applies to
complex $v$. For other distinct planes choose the first marked link
outside the second loop and mark a link of that loop in its own
separate array.
This estimate concerns the number of good sites. It supplies no
control of the **mode-weighted** number without a further argument.

## 5. The corrected coverage target

For $j=1,2$ remove T (T13), the two events of §4, and any additional
union allowed by (P8). Remove also any set paid by
[Collective](Collective.md) (K1). Intersections with the low region commute
with these removals. Next remove a set where $F_*$ of
[Coercivity](Coercivity.md) (C7)–(C8) is bounded below by a fixed
positive number, with $M,L'$ fixed and actual band competition.
Call the residual low region $D_j$. Write $B_{M,L'}$ for O's score,
with its actual right weights and competitor counts. A sufficient
remaining input is
$$
 \int_{D_j} H_j B_{M,L'}(w)\,d\mu_0
    \ge \eta\,\frac{1+M}{(L')^2}\int_{D_j} H_j\,d\mu_0              \tag{P9}
$$
for fixed $\eta>0$ and choices allowed by O (O8). This follows
as a sufficiency statement by using (O8) on the full law, adding
the controlled pieces and using $w^j H_j\le c_0$ when $s>w$.
One may instead bound the $j=2$ residual and use (P2) on the
same set. The cap on competition cannot be discarded.

The actual estimates do not prove (P9). The unremoved set can
contain spatially spread modes without a low-complexity prediction
of neighboring deficits, large hard inverse norms, concentrations
on exceptional cells and low-band crowding. No uniform probability
lower bound for these possibilities or for the missed example is
asserted. In particular (P8) cannot pay for one exceptional cell
from the stated pressure error.
