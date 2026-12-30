# What a later read may forget

[Overview](README.md) · [Law](law.md) · [Source rows](rows.md) · [Scope](scope.md)

## 1. The measure before the next instruction

Fix one lattice regulator $r$, a history $H=(S,\mu,U)$, an ordered
paired list $Y$ already chosen on $S$ and one measurable record
$p:S\to V$. Use the same choices at each test mass $0\le t\le 1$.
With the full positive reading in [the law](law.md), put

$$
 \Lambda_t(ds)=\mathrm{fullRead}(r,H,Y,t,s)\,\mu(ds),
 \qquad \eta_t=p_*\Lambda_t .
$$

Both measures are finite and positive. They need not be probabilities.
For an empty list they are precisely the physical sea probability
and its retained marginal. Define $d(\alpha,\beta)$ by testing the
difference against all Borel complex scalars of modulus at most one
and taking the supremum of the absolute value of the integrals.
[DualBound](ForwardSuffix.lean) uses the equivalent family of
inequalities with a nonnegative test bound $M$ and right side
$M\varepsilon$. A bound on just the empty read need not work on
a nonempty list.

A suffix $K$ on finite measures lets each bounded measurable output
test be integrated by a single bounded measurable input test of the
same bound, simultaneously for all finite positive inputs. This
quantifier supplies contraction. [Factor](ForwardFactor.lean) records
one such $K$ taking the seed to the retained law simultaneously at all
$t$. The initial construction uses the identity. Composition with a
measurable projection, product with a fresh probability, and the
[actual repair draw](ForwardRecorded.lean) preserve this statement.
The product rule does not justify resampling an instruction that has
already been read.

For a new raw draw let $D$ be the policy on $S$ and $D'$ the proposed
policy on $V$. A sufficient check compares the actual site, bond
and tree factors at $s$ to those at $p(s)$, then checks the predicted
links for the joined tag. With all predictions equal,
[Factor.raw](ForwardRecorded.lean) carries the new joint record
$(p(s),z)$ by the raw suffix on $V$. The proof identifies the full
conditional laws of the tag and the array. Equating the unconditional
output distributions at one mass would not give this identity.
Under the weaker [SameAt](ForwardPrimitives.lean) check it suffices
to compare predictions on tags of nonzero weight.

## 2. A flag charged at one mass

Suppose the comparison in §1 gives $d(\eta_m,\eta_0)\le\varepsilon$.
Let $E\subset V$ be measurable. At each $s$ with $p(s)\notin E$
check `SameAt`. The new record consists of $p(s)$ and **all** new
tag and link data, subsequently subject to any common measurable
readout. [Comparison.factors](ForwardPrimitives.lean) gives

$$
 d(\eta'_m,\eta'_0)\le
 \varepsilon + 2\eta_0(E)
 = \varepsilon + 2\int_{p^{-1}E}\mathrm{fullRead}(r,H,Y,0,s)\,\mu(ds).
 \tag{1}
$$

Here is the proof of the one-sided charge. For an output test
$|f|\le M$, integrate the actual new draw first to get $g(s)$
and the reduced draw to get $v(p(s))$. Both are bounded by $M$.
The [point laws](ForwardFlagged.lean) give $g(s)=v(p(s))$ off
$p^{-1}E$. Replace $v$ on $E$ by the constant

$$
 c=\begin{cases}
 \displaystyle\frac{\int_{p^{-1}E}g\,d\Lambda_m}{\eta_m(E)},
       &\eta_m(E)>0,\\[4pt]
 0,&\eta_m(E)=0 .
 \end{cases}
$$

The [extended test](ForwardAverage.lean) $w$ is measurable,
$|w|\le M$ and $\int w\,d\eta_m=\int g\,d\Lambda_m$ exactly,
even if the exceptional set is null. It can depend on $m$ and on
$f$, since the hypothesis compares **all** bounded tests. Apply
the projected comparison to $w$, then pay at most $2M\eta_0(E)$
to go from $w\circ p$ back to $g$ at mass zero. This proves
[Suffix.one_side](ForwardBudget.lean). The full integral in (1)
comes from [tilting before the draw](ForwardCost.lean). A bound on
a flag in the forgotten space alone need not bound the mass of
a flag measurable on $V$ that covers it.

Iterate (1) with the current record and the same prefix list pulled
back at every step. Starting with $\varepsilon_0$, a finite sequence
of exceptional steps $j$ costs at most
$\varepsilon_0+2\sum_j\eta_{0,j}(E_j)$, where the reference measure
at $j$ includes every preceding actual draw. Exact draws,
deterministic projections and independent repair instructions add
zero. This iteration permits changing record spaces and links
between steps. It does not make a new row chosen later into a
prefix row.

The constant two cannot decrease for general finite measures and
measurable suffixes. In [the extremal example](ForwardSharp.lean)
the inputs are the point masses at $0,1$, with the same constant
record. Take the flag to be the entire record and observe the
original point. A test equal to $1$ at zero and $-1$ at one has
difference two, equal to twice the reference flag mass. This checks
the general estimate without asserting that a particular lattice
history attains equality.

## 3. Events and physical readings

Write $\alpha,\beta$ for the final positive measures and $b$ for
the accumulated bound. The signed test $1_A-1_{A^c}$ gives

$$
 |2(\alpha(A)-\beta(A))-(\alpha(V)-\beta(V))|\le b .
$$

Here $V$ denotes the final space. In particular the [empty list
bound](ForwardHalf.lean) on event probabilities is $b/2$.
For general lists use the total term or the direct bound
$\alpha(A)\le\beta(A)+b$. [Comparison.rare](ForwardCompare.lean)
places the physical probability and the physical and inserted
occupation norms below this last upper bound on the same event.

At fixed observing level and period, the
[retained sea estimate](../mass_gap_actual_prelog_owner_rank_penalty_sources_20261230/B1-suffix/D01-851-sharp-normalized-fixed-retained-sea-event-TV-dec30.md)
and [raw suffix argument](../mass_gap_actual_prelog_owner_rank_penalty_sources_20261230/B1-suffix/U05-U06-851-actual-fixed-retained-coarser-raw-suffix-sea-transfer-dec30.md)
motivate the input $\varepsilon_0=C_{s,d}\beta_N\rho$. To use
that estimate, identify the retained measure, coefficient read,
massless fit and original partition denominator. A vector variation
bound gives `DualBound` by the norm of the finite linear read.
The displayed Lean statements begin with that comparison. No
uniformity in $s,d$ or the number of external lines is inferred.
