# The thermal scale of a physical plaquette

[Guide](README.md) · [Bulk pressure](BULK.md) · [Action](ACTION.md) · [Signed applications](LOCALCOST.md) · [Verification](VERIFY.md)

Use the massless vacuum with the four antiperiodic cuts and the original
fine links. Denote the normalized real gauge measure by
$d\mu_0=Z_0^{-1}w_\beta p\,dU$ as in the [pressure calculation](BULK.md).
Let $V=N^4$. Write $P$ for the oriented product along a forward square
of side one or two fine spacings, based at **any** fine site, in either
order of distinct axes. Write $d(g,h)=\|g-h\|_{\rm op}$ in the fundamental
representation. The size-two product has eight factors. At `fineSite`
it is exactly the plaquette of `fermionLinks`, by
[`coarse`](ChargeLimit/Plaquettes/Wide.lean).

## Local theorem

Fix any `Paper.IsCutoff` and $R\ge0$. There are $\beta_0\ge1$ and
$0<l,u<\infty$ depending only on these data such that for $N\ge2$,
$\beta\ge\beta_0$ and $\log\beta\le RV$,

\[
 l\le\beta\,\mathbb E_0 d(P,z)^2\quad(z\in SU(2)),\qquad
 \beta\,\mathbb E_0 d(P,1)^2\le u .
\]

The center can vary with every parameter. See
[`fluctuations`](ChargeLimit/Plaquettes/Fluctuation.lean) in
`ChargeLimit.Plaquettes`. Without the growth assumption,
[`collapse`](ChargeLimit/Plaquettes/Fluctuation.lean) still gives
$\mathbb E_0 d(P,1)^2\to0$ for any $\beta\to+\infty$, any periods,
any such moving sites and planes and either size.

Two refinements hold. First, with possibly different constants
$\beta_0,K$ depending only on the cutoff, for $N\ge2$ and
$\beta\ge\beta_0$ one has for every $t\ge1$,

\[
 2t\,\mu_0\{d(P,z)\le e^{-t}/\sqrt\beta\}
 \le K+12\log\beta/V .
\]

The event in [`anti`](ChargeLimit/Plaquettes/Anti.lean) is written
$\beta e^{2t}d(P,z)^2\le1$. Second, restore $\log\beta\le RV$ and
put $d\nu_\beta(g)\propto\exp(-\beta d(g,1)^2/2)\,dg$ with total
mass one. A **single** finite $C$ works simultaneously for every
continuous real $f$ on $SU(2)$,

\[
 \mathbb E_0 f(P) - \log\int e^f\,d\nu_\beta\le C .
\]

[`variational`](ChargeLimit/Plaquettes/Variational.lean) states
this continuous-test form of the relative entropy bound directly.
The tests can depend on $\beta$ and $N$. This allows considerable
freedom in the marginal and supplies no identification of its scaled
limit with a Gaussian.

## Recovering a one-site estimate from an extensive estimate

The oriented massless density is invariant under shifts by **two**
fine lattice units. [`shifted`](ChargeLimit/Plaquettes/Vacuum.lean)
moves one antiperiodic seam by signed transport of the gluino variables,
using the [pinned finite translations](DIAGONAL.md).
[`density`](ChargeLimit/Plaquettes/Sites.lean) and
[`orbit`](ChargeLimit/Plaquettes/Orbit.lean) extend the equality to
the coarse translation group and the normalized integral. Multiplying
by the fixed nonzero reference Pfaffian permits this calculation also
when the field-dependent vacuum vanishes. No invariance of the massless
law under one fine shift, reflection or change of axes is required.

Every fine site has $V$ distinct two-step translates. Summing the
squared distances at these sites costs at most $2S$ for a side-one
loop and $8S$ for a side-two loop, where $S$ is the full sum of
$1-\operatorname{Re}\operatorname{tr}(P)/2$ over the fine faces.
[`pack_small` and `pack_large`](ChargeLimit/Plaquettes/Pack.lean)
and [`doubled_pack`](ChargeLimit/Plaquettes/Doubled.lean) include the
offsets. The [mean action bound](ChargeLimit/Bulk/Action.lean) then
gives the upper estimates, retaining the term $\log\beta/V$.

## Haar cost of extra local tests

Put $r=\beta^{-1/2}$. For any fixed $A\ge0$ there are $\beta_0,K$
depending only on the cutoff and $A$ such that for every continuous
$w\ge0$ on the group with $\int w\,dg\le Ar^3$,

\[
 \mathbb E_0\log(1+w(P))\le K+12\log\beta/V
 \qquad(N\ge2,\ \beta\ge\beta_0).
\]

This is [`entropy`](ChargeLimit/Plaquettes/Entropy.lean). A small
one-link integral is the only size hypothesis on $w$. The proof
needs an extensive family of extra tests while retaining the leading
power $r^{144V}$ in the numerator. Here are the main steps.

1. In the [triangular Haar calculation](BULK.md) select the
   $3(16V-1)$ pivots $e$ and their ordinary squares $Q_e$. Mark
   $e=(2x,i)$ for $i\ne0$ and all coarse $x$ with $x_0+1<N$ in
   standard representatives. There are at least $V/2$ marks by
   [`rows_card`](ChargeLimit/Plaquettes/Rows.lean).
2. Write $P_e=Q_e$ off the marks. At a mark use either $Q_e$ or
   the side-two loop in the $(i,0)$ plane. Both loops start with
   the marked link. Even when they differ, both acquire the same
   fresh left multiplier and neither depends on any earlier pivot.
   The extra transverse links are later in the ordering, and the
   axial links used here are tree edges. The omitted slice avoids
   a wrap at the far end. See [`wide_move`](ChargeLimit/Plaquettes/WidePivot.lean)
   and [`select_fixed`](ChargeLimit/Plaquettes/Peeling.lean).
3. With $k(g)=\exp(-\beta d(g,1)^2/2)$, integrate the factors
   $k(Q_e)+w(P_e)$ successively. Although the two summands can
   depend on the same fresh multiplier, each has a constant Haar
   integral. Thus [`integral_mixed`](ChargeLimit/Plaquettes/Mixed.lean)
   gives the exact product integral
   $(\int k+\int w)^{3(16V-1)}$ under **unweighted** product Haar.
4. Apply $k(Q_e)(1+w(P_e))\le k(Q_e)+w(P_e)$ at marks. Drop the
   remaining unselected Wilson penalties, bound the cutoffs by a
   constant per face, and use $0\le p\le1$ on the support. A shift
   and permutation of coordinates take the selected plane and origin
   to the requested ones. This reindexing applies only on the Haar
   side of the upper comparison. See [`compare`](ChargeLimit/Plaquettes/Aggregate.lean)
   and [`mean_exp`](ChargeLimit/Plaquettes/Compare.lean).
5. Since $\int k\le C r^3$, the resulting upper bound has the factor
   $r^{144V-9}$. The [massless lower bound](BULK.md) has
   $r^{144V+3}$. After division the cost is at most $e^{C' V}\beta^6$.
   Jensen's inequality followed by two-step translation invariance
   gives one copy of the same local expectation per mark. Division
   by the number of marks yields the stated $12\log\beta/V$.
   See [the ratio](ChargeLimit/Plaquettes/Ratio.lean),
   [the tangent estimate](ChargeLimit/Plaquettes/Jensen.lean) and
   [the division](ChargeLimit/Plaquettes/Local.lean).

For anti-concentration use
$w(g)=\exp(3t-\beta e^{2t}d(g,z)^2/2)$. Its Haar integral is at most
$Cr^3$ uniformly in $z\in SU(2)$ and $t\ge0$, by
[`spike_mass`](ChargeLimit/Plaquettes/Spot.lean) and
[`resolution`](ChargeLimit/Plaquettes/Resolution.lean).
On the indicated ball $\log(1+w)\ge2t$. Also
$\log(1+w)\ge3t-\beta e^{2t}d(g,z)^2/2$ everywhere.
Choosing $t=K+12R+1$ gives
[the positive lower bound](ChargeLimit/Plaquettes/Lower.lean).
For the variational inequality instead take
$w=k e^f/\int e^f\,d\nu_\beta$. Its Haar integral is $\int k$.
Apply $\log(1+w)\ge\log w$ and use the upper moment bound to pay
for $-\log k$. See [normalization](ChargeLimit/Plaquettes/Relative.lean)
and [the integrated comparison](ChargeLimit/Plaquettes/Difference.lean).
