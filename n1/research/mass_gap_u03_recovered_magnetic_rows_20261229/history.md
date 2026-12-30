# Registering the physical stationary graph

The input problem is the stationary graph in
[the native magnetic argument, §2](../overlap_adjoint_20261205/overlap_magnetic_native_dec28.md).
The recursion and the labels of the two matched orders follow
[the occupied stationary calculation, §§1–5](../overlap_adjoint_20261205/overlap_occupied_stationary_dec24.md).
The distinct starting indices, rates and winding costs are retained
from [the schedule, §§1–3](../overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md).
The conclusion here is a sufficient registration test for an actual
history, conditional on the row and occurrence estimates specified
below. We do not assume a sampled magnetic graph as a primitive input.

## 1. One generated update

Use the slot order of `Slot n`. [Chart](Chart.lean) records a
nonnegative endpoint distance $d$, the nonnegative root-to-mark
costs $\rho$ and the actual `LoopSlot` attached to each mark. A
long mark costs at least the side $n$. A word from $i$ to $j$
has cost $d(i,j)+\sum_m\rho(i,m)$ including multiplicities. Its
coefficient bounds use both row and column sums with weight
$w_a(l)=(1+l)e^{al}$. The magnetic patch has radius $n^{-4}$.
Write $D=\max(\mathrm{chartPrice},1)$ and $q=D/n^2$.

[Word](Word.lean) and [Family](Family.lean) evaluate the actual loop
reads. Every factor has norm at most one. One local factor suffices
to gain $q$. If all $k$ marks wind, the hypothesis of `charged` is
that the complete radius is at least $kn$. Thus $w_a(kn)\ge n^2$
also suffices. [Winding](Winding.lean) gives the exact threshold

$$
 akn\ge 2\log n-\log(1+kn).
$$

This first estimate charges only one gain to a nonempty word. The
two-gain bound used for the extensive scalar is given in §3.

For a matrix write `edges X b` when both absolute Schur sums are at
most $b$. For a jet $X$ of orders $0,1,2$, a price $b$ means
there are nonnegative $b_0+b_1+b_2\le b$ with edge bounds
$b_0,q b_1,q b_2$. At $q\le1$ prices multiply by convolution and
the triangle inequality. The countable sum is taken after absolute
summability of the sampled terms has been proved. See
[Estimate](Estimate.lean), [Read](Read.lean), [Schur](Schur.lean)
and [Product](Product.lean).

The [Gram comparison](Gram.lean) takes the three actual input bounds
with a transported matrix $\widetilde Z$ and a trial inverse $F$.
In the two-sided exponential norm they read

$$
 \|Z_0-\widetilde Z\|\le C\delta L^{54},\quad
 \|F\|\le B L^{14},\quad
 \|1-\widetilde Z F\|\le D_g\delta L^{32}.
$$

The reserve $(D_g+CB)\delta L^{68}\le1/2$ with $L\ge1$ pays for the
full defect. The pinned curved inverse theorem gives a two-sided
inverse $Q_0$ with price $e=2BL^{14}$. The new input type accepts
the comparison estimates. There is no required oracle for the
*curved* inverse. Proving those estimates for the actual generated
matrix remains a supplier problem.

Write $Q=(Q_0,-Q_0Z_1Q_0,Q_0Z_1Q_0Z_1Q_0-Q_0Z_2Q_0)$. Its price
at jet price $c$ for $Z$ is at most $e+e^2c+q e^3 c^2$.
Take $Y=-(1-H)UQD'H$ with truncated jet multiplication and $T$
the transported second-order contribution. At the level of the
actual countable packets, [Generated](Generated.lean) uses
`graphRoster` first with zero lower input, then with the jet
$G=(0,Y_1,T)$ extracted using the first pass. It returns the raw
sum

$$
 K=Y_1+T+\big[Y-(1-H)GH\big]_2 .
$$

The subtraction is inside the second pass. [Literal](Literal.lean)
and [Output](Output.lean) identify the coefficients after evaluation.
If $H^2=H$ in the jet algebra and $Y_0=0$, the result simplifies to
$Y_1+T+(1-H_0)(Y_2-T)H_0$. This simplification has its own hypotheses.
[Unconditional](Unconditional.lean) bounds the unsimplified expression
without them. For prices $h,b,t$ of $H,Y,T$ the edge bound is

$$
 q\left((b+t)+(1+h)(b+t)h\right).
$$

[Maximum](Maximum.lean) gives one polynomial bound when the six
primitive prices in `capped` have a common ceiling. The primitive
rates need not coincide. Quaternionic reality follows from the
actual reflected entries under the pairing hypotheses in
[Inputs](Inputs.lean). [Register](Register.lean) supplies the full
witness at every common width on the late magnetic patch. This
single-update route uses the allowed stationary exponent zero.

## 2. Keeping the original history and positive decay

A [Tower](Tower.lean) has three *actual* sequences of rooted rosters,
of degrees $1,2,2$. The first two are the graph orders. The last
is the scalar. Each has its own rates and incoming mass. A
`VariableUpdate` contains generated and inherited families, the
label split and the original weighted update controls. The
one-step prices are $B/4$ and $1/4$. Hence $R'\le B/4+R/4$.
After $d$ steps the initial contribution is at most $4^{-d}R$ and
the generated sum is at most $B/3$.

The start is $i$. Use waits $u,v,w$ with $i+u+v+w\le N$.
At its own start each row must pay $4^{-d}R\le 2B/3$.
The second sequence needs updates only from $i+u$, conditional on
the first bound at *both* endpoints. The scalar starts at $i+u+v$
and uses the two earlier bounds at *both* endpoints. [Delay](Delay.lean)
and [Recovery](Recovery.lean) prove the three final caps
$B_1,B_2,B_s$. This handles a finite startup cost of any size for
which the waits fit. It supplies no estimate on how the actual
startup costs grow or how many reliable steps are available.

We pass from site blocks to spin-color slots. Left and right transports
are the literal color lifts of the adjoint matrix of the respective
path product. [Turn](Turn.lean) identifies both endpoint and matrix
of the signed path in native coordinates with the physical seam.
[Road](Road.lean) and [Journey](Journey.lean) show that these
transports are contractions and preserve the partner identity. The
spin permutation is $(01)(23)$ with signs $(1,-1,1,-1)$. The
hypothesis in [Dressed](Dressed.lean) pairs the entries and preserves
the two paths and the multiset of marks before evaluation. A real
coefficient alone would not imply the spin identity.

The block basis has 12 entries. Cauchy–Schwarz on one row, and on
one column via the adjoint, costs $\sqrt{12}$ in each respective
sum. [Fibre](Fibre.lean), [Compression](Compression.lean) and
[Transport](Transport.lean) do the conversion in the physical slot
order. The two prices refer to opposite orientations of the same
operator, so the factor is incurred once in each bound.

A connecting path with each absolute lifted coordinate bounded
by the roster distance yields
$\mathrm{dist}_{\mathrm{torus}}\le4d$.
For a final lower rate $a>0$ take
$c=\min(a/4,\mathrm{nativeRate})$. If only a total winding
budget is available, [Reserve](Reserve.lean) and [Rebate](Rebate.lean)
split the endpoint exponent from a sufficient residual rate.
When every long mark carries its own length $n$,
$4c\le a$ pays the endpoint cost and leaves the full exponent on
the mark lengths. This is the hypothesis used in `Motion`.

## 3. Paying for both marks and the volume

Let $u_0$ be $D/n^2$ on the magnetic patch and $4r$ on the flat
patch of radius $r$. The uniform per-mark price in
[PerMark](PerMark.lean) is

$$
 u=\max\left(u_0,[(1+2n)e^{2an}]^{-1/2}\right).
$$

One long mark is covered because $w_a(n)^2\ge w_a(2n)$.
Two long marks are paid using their sum, not the product of two
independent polynomial weights. Mixed words use the local factor
and the remaining winding. [Power](Power.lean) and [Term](Term.lean)
give the pointwise estimate for both word degrees.
For the full two-gain window one needs

$$
 4\log n-\log(1+2n)\le 2an .
$$

[Quadratic](Quadratic.lean) proves that $16\le a^2 n$ suffices.
The single-gain window alone can fail to pay for both factors.
An exact example is in [test_prices.py](test_prices.py).

[Support](Support.lean) and [PricedSum](PricedSum.lean) now bound
the stationary graph and the second graph order in the two-sided
exponential norm by

$$
 \sqrt{12}(B_1u+B_2u^2),\qquad \sqrt{12} B_2u^2 .
$$

[Scalar](Scalar.lean), [ScalarReality](ScalarReality.lean) and
[Compensated](Compensated.lean) keep the scalar anchored once at
each of the $n^4$ matter sites, summing all secondary labels.
The price is $n^4B_su^2$. With the late two-gain window this is
$B_s D^2$ on the magnetic patch and $16B_s$ at the flat radius
$n^{-2}$. Conjugate pairing makes the action real and its exponential
positive, between the exponentials of the negative and positive
price. The scalar correction alone is of order one. The remaining
vacuum action and the normalization of the two-source series still
need estimates.

## 4. Equality with the native graph

[Motion](Motion.lean) keeps one tower with fixed label and path data
and evaluates its two transported families separately at each field.
The numerical caps, the physical endpoint identifications, the
length inequalities and the pairing are actual fields of this
input. For the generated interpretation,
[Grouped](Grouped.lean) compares coefficients at each endpoint pair
after summing all labels with the same multiset of *actual* loop
slots. Absolute convergence justifies this grouping, allowing
different label types and cancellations. [Coherent](Coherent.lean)
and [MovingRead](MovingRead.lean) show that `agrees` identifies the
sampled inputs with the two-pass graph formula in §1.

The registration uses the positive spectral projection of
`physicalRaw k (seam A)` and the actual native sign convention,
including the minus in the pulled sign source. The ordered frame,
graph, gap and projection comparisons use this same width. There
is no averaging over a second copy of the field. The numerical
price supplied to the two late comparisons is calibrated with
$(B_1+B_2)\sqrt{12}$. The parameter 1 in this calibration is a
number in the price formula. The actual positive decay exponent
is still $\min(a/4,\mathrm{nativeRate})$.
[Limit](Limit.lean) gives the stated $1/n$ projection estimate and
uniform paired read for fixed continuous tests.
[Together](Together.lean) takes a common late time for these
conclusions, for every terminal side
$32\cdot3^i\cdot3^{\mathrm{periodIndex}(x,i)}$ satisfying the
stated scale restrictions. Its quantifiers include the chosen
$S.c\le p.c$, $32\cdot3^i\le B\,\mathrm{blockRadius}(x)$ and a
nonnegative error tending to zero. The physical comparison and
terminal read estimates are simultaneous in the width.

There are two distinct logical uses of these results. The literal
identification theorem requires the primitive data and `agrees`.
The [integral inequalities](columns.md) use the controlled family
and compare its readings to the actual fine columns. For that
implication a verified comparison suffices even without an explanation
of how its samples were produced. Neither establishes that the
microscopic history supplies these objects. In particular, the
complete generated scalar updates, the coefficient equality on the
true paths, the startup estimates at the required rates, the source
budgets and the comparisons with the held columns must be derived
from the physical regulator to close U03 and the interacting
magnetic argument.
