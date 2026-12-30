# The compensated magnetic source in the selected application

The [earlier U18 client](../mass_gap_u18_actual_selected_E4_application_dec29/ActualCommonRNU18Terminal.lean)
has two entry points. One takes a nonzero point reading. The other
requires the physical, compensated ratio data on the same registry.
This note identifies what the programme supplies to the second entry
point and the exact residual condition on a prescribed subtraction.
The [finite-moment construction](plaquette-moments.md) provides
one such subtraction without further assumptions at any geometry.

## 1. Keep the regulator and the path

Use the actual auxiliary geometry $X$ of physical side $d>0$ and
the positive numbers $u=\int X.f$ and $v=\int X.g$. Write

$$
 Z_{iN}=\Re\,\mathrm{Magnetic.vacuum}(X.\mathrm{size}(N),\beta_{iN},0),
 \qquad B_{iN}=\Re\,\mathrm{pairInt}(X,i,N).
$$

The bare coupling here is that of the large antiperiodic box.
The magnetic boundary condition, geometry, mass zero, marked
insertions and their renormalization are fixed by $X$.
[Magnetic](SectorGap/Magnetic.lean) imports
`PhysicalSector.magnetic_positive` from [#2057](../mass_gap_u19_physical_sector_20261230/Positive.lean).
Thus $Z_{iN}>0$ in every finite box. [PeriodicRules](SectorGap/PeriodicRules.lean)
uses this fact to normalize the empty word in the periodic functional.
No bound on the marked pair is used in that construction.

### One finite set in each period sequence

The open hypothesis `WordInputs.pair` is the signed test
`MomentTest.Moments` at reference gauge parameter zero. By
`MomentTest.iff_covered` it is equivalent to the following condition
at the target coupling.
There is one $c>0$ such that, for **every** strictly increasing
sequence $p$ of period indices, some $k$ satisfies

$$
 \forall N\gg1,\qquad \max_{j\le k}
 (B_{p(j),N}-c Z_{p(j),N})\ge0.
$$

The index $j$ can vary with $N$. The coefficient $c$ precedes the choice
of $p$. A sufficient test on that finite set is a bound on a weighted
sum of the signed numerators,

$$
 \sum_{j\in J} w_j B_{p(j),N}
 \ \ge\ c\sum_{j\in J} w_j Z_{p(j),N},
 \qquad \varnothing\ne J\subseteq\{0,\ldots,k\},\quad w_j>0 .
$$

Both $J$ and the weights may depend on $N$. One may for example
weight by the exponential of a prescribed subtraction. The one-line
contradiction if all terms fail is `Window.of_sum` in
[FiniteCover](SectorGap/FiniteCover.lean).

Why this particular quantifier order? The finite set condition is
**equivalent** to having arbitrarily late good rows, each with
arbitrarily many good columns, on every rectangular subsequence.
To prove necessity, suppose no initial segment works for some $p$.
Choose strictly increasing cutoffs $e(k)$ such that at cutoff
$e(k)$ every row through $k$ fails. Then along $p,e$ each fixed row
eventually fails. Conversely, if after some row each remaining row
eventually fails along $e$, apply the finite set condition to that
tail. Intersect the finitely many cutoff tails for its first $k+1$
rows. This contradicts the condition.

The earlier `TwistedPair` implies this test. The converse fails for
general arrays. Take $Z=1$, $B=1$ except that $B_{iN}=0$ when the
first coordinate of the inverse natural-number pairing at $N$ is
$i$. Every row fails infinitely often, and any two distinct rows
cover all columns. `Window.strict` proves this separation of predicates.
Whether there can be such behavior on a given magnetic family is a
separate question.

For a convergent periodic reading, intersect the recurring rows with
the cofinite set admitting the inner limits. A closed inequality valid
arbitrarily far along a convergent sequence holds at its limit. Apply
this first at the good rows and then at the outer limit. This proves
`lower_re` in [Calibration](SectorGap/Calibration.lean) and gives
$\delta=c/(uv)$.

### The selected pair

Fix a convergent selection $s$ and the common field name. The
[response](SectorGap/Response.lean) gives $t=b^2\xi\in\mathbb R$,
$t\ge\delta>0$, and [PairPath](SectorGap/PairPath.lean) records
a **single** further pair of strictly increasing maps $q,e$. Use

$$
 (i,N)=(s.p(q(m)),s.c(e(n)))
$$

throughout, with $n$ tending to infinity first. On this path the
physical integrals satisfy

$$
 B\ge (\delta/2)uvZ\quad\text{eventually},\qquad
 B/Z\ \longrightarrow\ t u v.
$$

The slack of one half converts the closed inequality at the limit
to an eventual inequality on the path. The marked test in the original theorem has a singleton index and
masses $u/d^4,v/d^4$ on the unit torus. Thus its expected limit
$t d^8(u/d^4)(v/d^4)$ is exactly the ratio above. There is no
residual volume factor. The same maps give the two limiting formulas
for the antiperiodic and periodic profiles. In fact
[FullResponse](SectorGap/FullResponse.lean) removes $q,e$ from
the antiperiodic reading by uniqueness on the unrefined selection.
It also identifies that reading across agreeing mass prescriptions.
The periodic limit still uses $q,e$.

## 2. A necessary and sufficient comparison

Let $w_{iN}$ be **any prescribed subtraction**, and $C$ a proposed
upper bound. Under the response just obtained,
[PriceFloor](SectorGap/PriceFloor.lean) proves an equivalence on
the same path.

| Required estimate, eventually | Consequence in the other column |
|---|---|
| $0<a\le e^{-w}Z\le C$ | $0<e^{-w}Z\le C$ and $e^{-w}B\ge(\delta/2)uva>0$ |
| $0<e^{-w}Z\le C$ and $e^{-w}B\ge h>0$ | $h/(1+\lvert tuv\rvert)\le e^{-w}Z\le C$ |

For the reverse direction the finite ratio limit gives the eventual
upper bound $B/Z<1+|tuv|$. The upper vacuum constant is unchanged.
Pointwise positivity alone would be insufficient. For example,
$Z=B=e^{-m}$ and $w=0$ have constant ratio one and no uniform
floor. This example concerns the inference between scalar estimates.

[`PairPath.nonzero` and `PairPath.priced_gap`](SectorGap/RegistryScalar.lean)
use these very integrals, masses, subtraction and cofinal maps in
`G.nonzero` and `actualRNU18TerminalFromSource`. Both scalar parameters
of that client are $t$. Equality with the actual measured square in
each sector follows from the calibrated response and the real sign
law. `AtRegistry` applies the result to the physical tags and returns
the new threshold on the same space. The theorem quantifies over the
subtraction. It does not set $w=\log Z$ to force a bound.

## 3. Evaluating the family subtraction on this box

The [family estimates](energy-grid.md) refer to a disk $S$ of
couplings with subtraction $S.w$. Even in a common spacing scheme
there is a subtle point. The family box of size $d$ at parameter
$a$ can have a different bare coupling from the selected large box
at $a$. A vacuum estimate at the wrong coupling cannot be substituted
in §2.

[MatchBox](SectorGap/MatchBox.lean) extracts from `Fitted` maps $D,k$
such that $P.\mathrm{tr}.a_N$ is the family spacing at $k(N)$ and
$\beta_{iN}=\beta_{D(i),k(N)}(a)$. Suppose $d=3^r$ with $r<lK$,
and for all sufficiently large periods and then cutoffs,

$$
 \beta_{r,k(N)}(\mathrm{lo})
 \le\beta_{iN}\le
 \beta_{r,k(N)}(\mathrm{hi}).
$$

This is `Bracket`. Continuity and strict monotonicity give a **unique**
$y_{iN}\in I$ with $\beta_{r,k(N)}(y_{iN})=\beta_{iN}$.
Equality of the physical side and spacing gives equality of the
integer sizes. Thus the family magnetic vacuum at $y_{iN},r,k(N)$
is literally $Z_{iN}$. Evaluate

$$
 w_{iN}= S.w(y_{iN},r,k(N)).
$$

The family bound and the small-box comparison supply a uniform upper
bound $\exp(M S.L(r)^4)$ and lower bound $\exp(-A)$, independent of
$i,N,y_{iN}$. The proof first reconstructs the uniform comparison
from `SmallEach` and the partition size bound. It then restricts it
to the same cofinal maps. This pays the vacuum condition of §2
without another estimate on that path.

There is a useful equivalent way to state the remaining pair input
in this case. Before any selection, `MatchBox.cover_iff` reduces
it to the finite set condition for an absolute lower bound on
$e^{-w}B$. For the stronger all-late-rows condition one has
`MatchBox.marked_iff`. Both equivalences use only the two vacuum
bounds. Neither presupposes the ratio limit obtained later.

## 4. What does and does not imply the endpoint comparison

For $a$ in the interior, `bracket_of_limit` suffices if, for each
sufficiently large **fixed** period, the difference
$\beta_{D(i),k(N)}(a)-\beta_{r,k(N)}(a)$ tends to zero with $N$.
The lower parameter slope gives a fixed positive distance to each
endpoint. Uniform convergence in $i$ is unnecessary.

The one-loop slope, even supplemented by an exact coupling shift,
does not by itself imply this. For an illustration with $l>0$, set

$$
 a_N=(32\cdot3^j\cdot3^{lN})^{-1},\qquad
 \beta_{iN}(x)=\frac{3\log3}{\pi^2}(j+lN+i)+x .
$$

For every fixed $i$ the ratio to $\log(1/a_N)$ tends to $3/\pi^2$.
The function of $x$ is entire with derivative one, and
$\beta_{i+lK,N}(x)=\beta_{i,N+K}(x)$ exactly. Yet for a fixed $r$
the difference from the upper endpoint is
$3\log(3)(i-r)/\pi^2+x-\mathrm{hi}$, positive for all large $i$
at every cutoff. This is a counterexample only to an inference
from these coupling clauses. It is not a construction of the
partition functions of the physical family.

Thus both the measured-point application and a compensated application
are available from the same programme. Using the particular family
subtraction of §3 still needs the vacuum comparison or the small-box
size and endpoint conditions above. The [polynomial price](plaquette-moments.md)
has no identification with that subtraction. Neither argument constructs
the original shared interacting RG estimates or removes the finite set
test at a fixed margin.
