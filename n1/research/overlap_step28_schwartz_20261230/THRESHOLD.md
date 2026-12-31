# A common cutoff threshold for every ordered test

[Guide](README.md) · [Signed arrays](ASSEMBLY.md) · [Separated products](PACKETS.md) · [Joint period selection](PERIODS.md)

Write $Z$ for the [two-index lattice grid](ChargeLimit/StageGrid.lean).
The first index $i$ enumerates the physical periods under consideration.
The second index $j$ raises the cutoff at that period. Each lattice
observation uses the actual signed correlation at $(i,j)$ with the
given 26-coordinate matrix expanded to the target labels. Let
$F_{ij}(\ell,\phi)$ denote the result. A **nested** statement means
that for all sufficiently large $i$ it holds for all sufficiently
large $j$, with a threshold allowed to depend on $i$.

## Sharp form of the estimate

Assume grid scaling and a locally continuous linear ordered table $D$.
[`Mesh.joint_iff`](ChargeLimit/TrackOrdered.lean) and
[`Mesh.robust_iff`](ChargeLimit/TrackCriterion.lean) identify three
equivalent conditions.

1. [`Compared`](ChargeLimit/TrackOrdered.lean) holds. For each fixed
   arity, label list and compact support panel in the strict time
   chamber choose a finite sum $p$ of Schwartz seminorms and a
   constant $C$. Require, nestedly, **simultaneously** on every
   chosen separated product $\phi$ of this panel,
   \[
        |F_{ij}(\ell,\phi)|\le C p(\phi).
   \]
   Also $F_{ij}(\ell,\phi)$ tends to $D(\ell,\phi)$ in the nested
   filter separately on each such product. Two successive limits
   [suffice for the convergence clause](ChargeLimit/TrackHeat.lean).
   They need not share a rate. The chosen product families are
   countable. This includes arity zero.
2. The same assertion with the bound on **all** joint tests of the
   panel and convergence on **all** compact strictly time-ordered
   joint tests. The seminorms and constant can change. In fact
   [the equivalence of the two bounds alone](ChargeLimit/TrackGrid.lean)
   needs neither scaling nor convergence.
3. There is a single $b:\mathbb N\to\mathbb N$ such that for **every**
   sequence $(i_k,j_k)$ with $i_k\to\infty$ and
   $j_k\ge b(i_k)$ eventually, the signed lattice readings converge
   to $D$ on every ordered test. The bound $b$ is common to every
   order, label list, compact panel and test.

Condition 3 is stronger than existence of a good diagonal. This is
an equivalence for a theorem robust under taking any finer cutoffs.
The function $b$ need not be computable. If the candidate is the
heat table, [`robust_heat_iff`](ChargeLimit/TrackCriterion.lean)
gives the equivalent condition with `AllProducts` on a tail.

## Proof details

[`Track`](ChargeLimit/Track.lean) says that a countably generated
filter coarser than the nested filter forces the prescribed property
of sequences. It is closed under countable conjunctions. Given a
decreasing basis $U_m$, at period $i$ impose each of the first $i+1$
conditions $U_m$ for which this row has an inner tail. Their finite
maximum gives the threshold $b(i)$. Each fixed $U_m$ then holds
eventually on every sequence in item 3. Conversely the outer tail
condition and the single region $j\ge b(i)$ give such a filter.
This is [`Track.threshold_iff`](ChargeLimit/TrackThreshold.lean).
The nested filter itself need not be countably generated.

To pass from products to joint estimates, first force the countably
many simultaneous product bounds. On every resulting sequence use
continuity at each finite index to pass from the chosen products to a
given product on the panel. The bound holds on a tail and the finite
prefix has a finite maximum for this test. [The Schwartz kernel
argument](PACKETS.md) now bounds the sequence on every joint test.

Conversely, suppose all sequences following one such filter are
pointwise bounded. If a fixed test had no bound on any filter set,
one could choose a point of $U_m$ with reading of modulus greater
than $m$ for every $m$. This contradicts boundedness along the
resulting sequence. For each panel the closed sets
\[
 \left\{\phi:\ \forall (i,j)\in U_m,\
      |F_{ij}(\ell,\phi)|\le r\right\},\qquad m,r\in\mathbb N ,
\]
therefore cover its Fréchet space of joint tests. One has interior by
Baire. Translation and scaling give pointwise boundedness on that
common set of indices. The [seminorm bound](ChargeLimit/ChamberBound.lean)
on it is a nested bound. See [`panel_bound`](ChargeLimit/TrackPanel.lean).

For convergence combine the same filter with the countably many
scalar limits and the scaling limits. The [sampled product
theorem](ChargeLimit/PacketSamples.lean) gives convergence on all
orders after discarding an invalid finite prefix if needed. Uniqueness
of the locally linear extension identifies the table. For each fixed
test this gives genuine nested convergence by [the sequence criterion
on the coarser filter](ChargeLimit/TrackBack.lean).

## Why the uniformity needs proof

[`Coordinates.Example`](ChargeLimit/TrackExample.lean) is a formal
counterexample to an inference from iterated convergence alone. On
rapidly decreasing real sequences $u$, let
\[
       T_{ij}u=(j+1)^i u_j .
\]
These are continuous linear functionals even for the topology of
coordinatewise convergence. Each row has limit zero on **every**
rapidly decreasing test. Every increasing diagonal is eventually zero
on each finitely supported test. Yet on any diagonal with both indices
strictly increasing, put
\[
    m(j)=\min\{n:j\le j_n\},\qquad
    u_j=(j+1)^{-\lfloor m(j)/2\rfloor}.
\]
The rank $m(j)$ tends to infinity and $m(j_n)=n$. Thus $u$ is rapidly
decreasing but $T_{i_n j_n}u\to+\infty$. The issue is the order of
the required weight growing with the period. This example concerns
the functional-analytic inference. It says nothing about whether the
physical lattice grid satisfies the stated bounds.

## Adding the short-distance measurements

[`Mesh.Wick`](ChargeLimit/TrackShort.lean) uses the two-point error
and one-sided reflected four-point bound with the prescribed scale
sequence and normalization. Replace only the last regulator tail
by a nested tail. The [selection argument](ChargeLimit/TrackOrder.lean)
takes countably many tolerances and retains the order of quantifiers.
[`Signed.each_period`](ChargeLimit/TrackCriterion.lean) allows a
strictly increasing choice of inner index at **every** outer period.
A finite prefix may be discarded for positivity of the spacing and
grading of the matrix. These results retain the estimates under
selection. They do not prove the required uniform lattice estimates.
