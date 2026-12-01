# Exact forced-density restoration and scalar compensation

Task [#112](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112).
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `root`.
Date: 25 November 2026. Project input:
`682f6360f0271a86f725d44f710d76970e974520`.

Source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028`; original archive
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
The source declaration registry records exact files and reading boundaries.
This note reconstructs the signed, pointwise restoration identity, including
the scalar moved out of the logarithm. It does not claim a Lean execution
or production of every analytic hypothesis needed by a complete step.

## 1. The complete finite-period identity

All names in this section are from `LogAction.lean`. The positive period
is `n : Side`. The unforced address type is `ι`; the forced address type
is `κ`. `X i` is the complete unforced support. `Y i` is the complete
forced support and `I i ⊆ Y i` is its flag inventory. `D` is the actual
finite flag set. The real functions `u` and `d` are the unforced and
forced values at one fixed complete configuration. They may have either
sign. Extra eligibility tests may already be included as zeros in `d`.

`Apart Y A` means that distinct addresses in the finite set `A` have
disjoint complete supports. `Records` and `gasTerm` are exactly

\[
\begin{aligned}
\mathrm{Records}\ Y\ I\ D\ A
&\iff \mathrm{Apart}\ Y\ A
 \ \land\ \bigcup_{i\in A}I\,i=D,\\
\mathrm{gasTerm}\ Y\ I\ D\ d\ A
&=\begin{cases}
\displaystyle\prod_{i\in A}d\,i,&\mathrm{Records}\ Y\ I\ D\ A,\\
0,&\text{otherwise}.
\end{cases}
\end{aligned}
\]

The support and inventory are different data. If `Records Y I D A`
holds, then every selected address satisfies

\[
Y\,i\cap D=I\,i\qquad(i\in A).
\]

Indeed, a point in `Y i ∩ D` lies in some `I j`, hence in `Y j`;
disjointness forces `j=i`. Conversely `I i ⊆ Y i` and coverage put
every point of `I i` in that intersection. This is `inventories`, and
`gasTerm_stamp` inserts the local equality without altering any value.
[Complete geometry and inventory][words]

The source mask is

\[
\mathrm{good}\ X\ D\ u\ i
=\begin{cases}u\,i,&X\,i\cap D=\varnothing,\\0,&\text{otherwise}.
\end{cases}
\]

The type `Clusters ι` consists of a natural number `i.1` and a numbered
tuple `i.2 : Option (Fin i.1) → ι`. It retains `i.1+1` occurrences,
including repeated addresses. Its complete union and signed value are

\[
\begin{aligned}
\mathrm{Z}\ X\ i&=\bigcup_{j:\mathrm{Option}(\mathrm{Fin}\,i.1)}X(i.2\,j),\\
\mathrm{raw}\ X\ u\ i
&=\frac{\mathrm{coefficient}(\mathrm{blocked}\ X)\,i.2}
           {(i.1+1)!}
 \prod_{j:\mathrm{Option}(\mathrm{Fin}\,i.1)}u(i.2\,j).
\end{aligned}
\]

`blocked X` is the incompatibility relation: equal addresses, or
overlapping supports. `coefficient` is the signed connected-graph sum
already derived in the repeated Mayer unit. The displayed factorial is
part of the actual value, not only its estimate. [Signed definition][logaction]

The source permits any absolutely summable real scalar family `v` on
these same numbered clusters. It defines

\[
\begin{aligned}
\mathrm{regular}\ X\ u\ v\ i&=-\mathrm{raw}\ X\ u\ i+v\,i,\\
\mathrm{takeBack}\ X\ D\ u\ v\ i
&=\begin{cases}
-\mathrm{raw}\ X\ u\ i,&\mathrm{Z}\ X\ i\cap D=\varnothing,\\
-v\,i,&\text{otherwise}.
\end{cases}
\end{aligned}
\]

The two branches use the same cluster address and complete footprint.
The unhealthy branch must restore the extracted scalar even though the
masked cluster itself has vanished. [Two charges][logaction]

The final theorem `Restore.output_eq` uses its source local functions

\[
\begin{aligned}
\mathrm{full}
&=\mathrm{gasTerm}\ (\mathrm{both}\ Y\ X)\ (\mathrm{onlyL}\ I)\ D\
  (\mathrm{Sum.elim}\ d\ (\mathrm{good}\ X\ D\ u)),\\
\mathrm{addi}
&=\mathrm{good}\ (\mathrm{Z}\ X)\ D\ (\mathrm{regular}\ X\ u\ v),\\
\mathrm{out}
&=\mathrm{gasTerm}\ (\mathrm{location}\ X\ Y)\
 (\mathrm{flagsOut}\ X\ Y\ I)\ D\ (\mathrm{K}\ X\ Y\ I\ D\ u\ d\ v).
\end{aligned}
\]

Here `both` retains both alphabets by their disjoint sum; `onlyL` assigns
inventory `I` to original forced addresses and empty inventory to
unforced addresses. `K`, `location` and `flagsOut` are constructed in
section 5. Under nonempty supports, `I i ⊆ Y i`, the separate hypothesis
`a ≥ 0`, the actual `Ready` criterion for the masked unforced values,
and absolute summability of `d` and `v`, the theorem proves all three displayed series absolutely
summable and the exact identity

\[
\boxed{
\sum_A\mathrm{full}\,A
=\exp\!\left(\sum_i v\,i-\sum_i\mathrm{addi}\,i\right)
 \sum_A\mathrm{out}\,A.}
\]

Every countable sum in this note is taken with the absolute-summability
receipt indicated below. Positivity of the full or forced gas is not
an assumption. [Exact theorem][logaction]

## 2. The omitted unforced gas

The source functions `cut` and `missing` in `Absence.lean` are

\[
\begin{aligned}
\mathrm{cut}\ X\ Y\ w\ i
&=\begin{cases}w\,i,&Y\cap X\,i=\varnothing,\\0,&\text{otherwise},\end{cases}\\
\mathrm{missing}\ X\ Y\ w\ i
&=\begin{cases}0,&Y\cap\mathrm{Z}\ X\ i=\varnothing,\\
\mathrm{Gas.term}\ (\mathrm{blocked}\ X)\ w\ i,&\text{otherwise}.
\end{cases}
\end{aligned}
\]

If the union avoids `Y`, every tuple factor survives. If it meets `Y`,
at least one factor becomes zero, including when that address occurs
repeatedly. Thus `opens` gives, with the same numbered tuple,

\[
\mathrm{Gas.term}\ (\mathrm{blocked}\ X)\ (\mathrm{cut}\ X\ Y\ w)\ i
=\mathrm{Gas.term}\ (\mathrm{blocked}\ X)\ w\ i
 -\mathrm{missing}\ X\ Y\ w\ i.
\]

`Ready X B |w| a γ δ q` is the source conjunction
\[
\gamma>0,\qquad\delta>0,\qquad
\frac{4(2B+1)^4\gamma}{\delta}\le q<1,\qquad
\mathrm{Ac.Hit}\ X\ B\ |w|\ (a+\delta)\ \gamma.
\]
The nonnegativity of `|w|` is also a field of `Ready`. Here `Ac.Hit`
bounds the sum of weights of all supports containing any fixed site,
with weight `exp((a+δ)*coverNumber B support)`; `coverNumber` is the
source's minimum number of native radius-`B` balls whose connected
union covers the full support.
For `a ≥ 0`, this is the convergent connected-series criterion derived
in the repeated Mayer unit. `missing_tail`
uses the pointwise implication that any cluster meeting `Y` meets at
least one of its sites. It gives exactly

\[
\sum_{i:\,m\le i.1}|\mathrm{missing}\ X\ Y\ w\ i|
\le |Y|\,\gamma q^m(1-q)^{-1}.
\]

The source's local `t,u,p,C` in `restores_log` are the unrestricted
unforced gas, the cut unforced gas, the omitted-cluster sum, and
`|Y| γ/(1-q)`, respectively. `Gas.price_log` applies to both gases,
since `|cut X Y w i| ≤ |w i|`. Its two exponential identities imply

\[
\begin{aligned}
\mathrm{logSum}\ (\mathrm{blocked}\ X)\ (\mathrm{cut}\ X\ Y\ w)
&=\mathrm{logSum}\ (\mathrm{blocked}\ X)\ w-p,\\
u&=t\exp(-p),\\
|p|&\le C,\\
t\exp(-C)&\le u\le t\exp(C).
\end{aligned}
\]

Both unforced gases are positive because they equal exponentials.
The omitted sum retains its sign; only the two inequalities replace it
by its absolute bound. [Omission and exact ratio][absence]

`Covered.setSplit` identifies a finite set in the sum alphabet with
its finite forced and unforced sets. `apart_split` retains all three
conditions: forced/forced disjointness, unforced/unforced disjointness,
and forced/unforced disjointness. Hence `split_term` gives

\[
\begin{aligned}
&\mathrm{gasTerm}\ (\mathrm{both}\ Y\ X)\ (\mathrm{onlyL}\ I)\ D\
 (\mathrm{Sum.elim}\ d\ w)\ (\mathrm{setSplit}(A,B))\\
&\quad=\mathrm{gasTerm}\ Y\ I\ D\ d\ A\,
 \mathrm{Gas.value}\ (\mathrm{blocked}\ X)\
 \bigl(\mathrm{cut}\ X\ (\bigcup_{i\in A}Y\,i)\ w\bigr)\ B.
\end{aligned}
\]

`ready_absolute` first proves `Σ_i |w i| < ∞` for the actual
unforced address values. `joint_absolute` combines this with
`Σ_i |d i| < ∞` on the disjoint sum of both alphabets.
`gas_absolute` then bounds the complete gas terms by the absolutely
summable finite-subset product series of these absolute address values.
This is the premise of `unforce`, which sums first over `B`.

The source `omission X Y w A` is the missing-cluster sum against the
complete forced union. Its `residual` is

\[
\mathrm{residual}\ X\ Y\ I\ D\ w\ d\ A
=\mathrm{gasTerm}\ Y\ I\ D\ d\ A\,
 \exp(-\mathrm{omission}\ X\ Y\ w\ A).
\]

Applying the ratio identity for each `A` yields `exclusion`:

\[
\sum_A\mathrm{full}\,A
=\exp\bigl(\mathrm{Gas.logSum}\ (\mathrm{blocked}\ X)\ w\bigr)
 \sum_A\mathrm{residual}\ X\ Y\ I\ D\ w\ d\ A,
\]

where here `w = good X D u`. Absolute convergence of the residual
sum is part of the theorem. [Full splitting and summability][covered]

## 3. The scalar correction at every flag set

`masked_term` proves

\[
\mathrm{Gas.term}\ (\mathrm{blocked}\ X)\ (\mathrm{good}\ X\ D\ u)\ i
=\mathrm{good}\ (\mathrm{Z}\ X)\ D\ (\mathrm{raw}\ X\ u)\ i.
\]

Its healthy case retains every factor; its unhealthy case identifies
one actual tuple occurrence whose support meets `D` and sets that
factor to zero. No selected representative replaces the tuple.

The source's private `scalarBad X D v i` is zero on a healthy
cluster and `v i` on an unhealthy cluster. The termwise calculation is

| Cluster footprint | `v i - addi i` | Masked raw value plus `scalarBad i` |
|---|---|---|
| Disjoint from `D` | `v i - (-raw i + v i) = raw i` | `raw i + 0` |
| Meets `D` | `v i - 0 = v i` | `0 + v i` |

The complete bound

\[
|\mathrm{addi}\,i|
\le|\mathrm{Gas.term}\ (\mathrm{blocked}\ X)\
       (\mathrm{good}\ X\ D\ u)\ i|+|v\,i|
\]

proves its absolute summability. Also
`|scalarBad i| ≤ |v i|`. Summing the exact two cases gives `scalar_bill`:

\[
\sum_i v\,i-\sum_i\mathrm{addi}\,i
=\mathrm{Gas.logSum}\ (\mathrm{blocked}\ X)\ (\mathrm{good}\ X\ D\ u)
 +\sum_i\mathrm{scalarBad}\ X\ D\ v\ i.
\]

For the source `entry Y (Z X) (takeBack X D u v) A i`, the incidence
test is that the complete cluster meets the complete forced union.
If `Records Y I D A` holds and the cluster meets `D`, it necessarily
meets that forced union: choose the actual flag in the intersection,
then its actual inventory owner in `A`, and use `I j ⊆ Y j`.
This is `forces_reach`. It gives `entry_terms` exactly:

\[
\begin{aligned}
&\mathrm{entry}\ Y\ (\mathrm{Z}\ X)\
 (\mathrm{takeBack}\ X\ D\ u\ v)\ A\ i\\
&\qquad=-\mathrm{Gas.missing}\ X\ (\bigcup_{j\in A}Y\,j)\
 (\mathrm{good}\ X\ D\ u)\ i
 -\mathrm{scalarBad}\ X\ D\ v\ i.
\end{aligned}
\]

The cases are exhaustive: healthy and nonincident gives zero; healthy
and incident gives minus the raw value; unhealthy is necessarily
incident and gives minus the extracted scalar. In particular a healthy
cluster can require restoration because it meets a forced support
away from the flags. [Both corrections and incidence][logaction]

## 4. The exact exponential multiplicities

`Multiple.Reps ι` stores a finite set of distinct keys `r.1` and a
nonnegative integer `r.2 i` at each selected key. The actual
multiplicity is `r.2 i + 1`. The source weight is

\[
\mathrm{manyW}\ w\ r
=\prod_{i\in r.1}
 \frac{(w\,i)^{r.2\,i+1}}{(r.2\,i+1)!}.
\]

For every real `x`, the exponential power series gives

\[
\sum_{m=0}^{\infty}\frac{x^{m+1}}{(m+1)!}=\exp x-1,
\qquad
\sum_{m=0}^{\infty}\left|\frac{x^{m+1}}{(m+1)!}\right|
=\exp|x|-1.
\]

For a fixed finite key set, `pi_series` multiplies these absolutely
convergent series, giving

\[
\sum_{r.2:r.1\to\mathbb N}\mathrm{manyW}\ w\ \langle r.1,r.2\rangle
=\prod_{i\in r.1}(\exp(w\,i)-1).
\]

For a general absolutely summable `w`, the source local
`C = Σ_i |w i|` gives

\[
|\exp(w\,i)-1|
\le |w\,i|\exp|w\,i|
\le |w\,i|\exp C.
\]

The finite-subset product series is therefore absolutely summable.
`mayer` and `exponential` give

\[
\exp\left(\sum_i w\,i\right)
=\sum_{s:\mathrm{Finset}\,\iota}\prod_{i\in s}(\exp(w\,i)-1)
=\sum_{r:\mathrm{Reps}\,\iota}\mathrm{manyW}\ w\ r,
\]

including the empty set with value one. Applying this argument to
`|w|` also proves absolute summability of the repeated-address series.
There is one factorial for each selected address's multiplicity, with
no additional factorial on its set of distinct keys. [Full exponential][exponential]

## 5. Reconnecting the complete forced species

This section follows `Repeats.lean` and `Attach.merge`. `join` combines
one finite set of original forced addresses with a repeated-address
list of attached cluster corrections. `Singles` requires that every
original forced address has extra count zero, hence multiplicity one.
`unjoin(join(A,r))=(A,r)`; conversely `join(unjoin r)=r` on `Singles`.
The weights satisfy

\[
\mathrm{manyW}\ (\mathrm{Sum.elim}\ d\ w)\ (\mathrm{join}(A,r))
=\left(\prod_{i\in A}d\,i\right)\mathrm{manyW}\ w\ r.
\]

`Internal Y X0` retains the original forced disjointness and requires
every attached correction to meet an original forced support.
`legal` is exactly `Singles ∧ Internal`. For merging, complete supports
may be enlarged from `Y,X0` to `Y1,X`, with explicit inclusions.
The original exclusion and incidence predicates continue to use
`Y,X0`; enlargement does not introduce new exclusions between original
forced entries. The present application uses equality of the old and
new complete supports.

`detonate` takes connected components in the complete overlap graph
and retains all multiplicities on each component. `consolidate`
reassembles them. Nonempty elementary supports imply that one address
cannot belong to two disjoint components, so its count is recovered
uniquely. The source proves both inverse identities and

\[
\mathrm{manyW}\ w\ r
=\prod_{p\in\mathrm{detonate}\ X\ r}\mathrm{manyW}\ w\ p.\mathrm{val}.
\]

No multiplicity factor is introduced for the set of connected
components. `repeat_owned` retains the exact union of original
inventories. `legal_factors` proves that the global legality condition
holds exactly when it holds in every component. Every nonempty legal
component contains an original forced address: otherwise an attached
address would have no original forced neighbor despite `Internal`.
[Component construction][repeats] · [Internal predicates][merge]

The source `Species' Y1 X` is the type of connected repeated species
containing at least one original forced address. `zone` is its complete
support union; `hold` is the union of inventories of its original
forced addresses. `bill` is the repeated weight if legal, zero
otherwise. The actual merged value is

\[
\mathrm{merged}\,p
=\begin{cases}
\mathrm{bill}\,p.\mathrm{val}.\mathrm{val},
 &\mathrm{zone}\,p\cap D=\mathrm{hold}\,p,\\
0,&\text{otherwise}.
\end{cases}
\]

The inventory identity of section 1 proves that this last test already
holds for every member of an admissible output family. Thus inserting
it changes no gas term. Removing addresses whose weights are exactly
zero is an injective reindexing of the same series.

With `paid A = gasTerm Y I D d A * exp(Σ_i entry A i)`, the exact
exponential expansion, `join`, and the connected decomposition give

\[
\sum_A\mathrm{paid}\,A
=\sum_{r:\mathrm{Reps}(\kappa\oplus\iota)}\mathrm{charged}\,r
=\sum_A\mathrm{gasTerm}\ \mathrm{zone}\ \mathrm{hold}\ D\ \mathrm{merged}\ A.
\]

Absolute convergence is proved before each rearrangement.
`charged_absolute` bounds the repeated values by the exponential series
of `|d|` and `|w|`; legality and inventory tests only set terms to zero.
`repeat_absolute` transfers that bound through the bijective component
decomposition. `merge` exports the absolute output series and equality.
[Complete merger][merge]

In `Restore.output_eq`, the attached alphabet is the same numbered
cluster alphabet, its complete supports are `Z X`, and its values are
`takeBack X D u v`. Thus

\[
\begin{aligned}
\mathrm{K}\ X\ Y\ I\ D\ u\ d\ v
&=\mathrm{merged}\ Y\ Y\ I\ (\mathrm{Z}\ X)\ (\mathrm{Z}\ X)\ D\ d\
 (\mathrm{takeBack}\ X\ D\ u\ v),\\
\mathrm{location}\ X\ Y&=\mathrm{zone}\ Y\ (\mathrm{Z}\ X),\\
\mathrm{flagsOut}\ X\ Y\ I&=\mathrm{hold}\ Y\ I\ (\mathrm{Z}\ X).
\end{aligned}
\]

The bound

\[
|\mathrm{takeBack}\ X\ D\ u\ v\ i|
\le|\mathrm{Gas.term}\ (\mathrm{blocked}\ X)\
       (\mathrm{good}\ X\ D\ u)\ i|+|v\,i|
\]

pays the attached series, including both branches.

## 6. Closing the pointwise density calculation

The source local `c` in `output_eq` is `Σ_i scalarBad X D v i`.
For every forced family satisfying `Records`, section 3 gives

\[
\sum_i\mathrm{entry}\,A\,i
=-\mathrm{omission}\ X\ Y\ (\mathrm{good}\ X\ D\ u)\ A-c.
\]

For a family failing `Records`, both residual and paid values vanish.
Hence, for every family,

\[
\begin{aligned}
\exp c\,\mathrm{paid}\,A
&=\mathrm{gasTerm}\ Y\ I\ D\ d\ A\,
  \exp\bigl(c-\mathrm{omission}\,A-c\bigr)\\
&=\mathrm{residual}\ X\ Y\ I\ D\ (\mathrm{good}\ X\ D\ u)\ d\ A.
\end{aligned}
\]

Combining the absolute sums from sections 2 and 5 gives the entire
calculation

\[
\begin{aligned}
\sum_A\mathrm{full}\,A
&=\exp\bigl(\mathrm{Gas.logSum}\ (\mathrm{blocked}\ X)\
       (\mathrm{good}\ X\ D\ u)\bigr)
  \sum_A\mathrm{residual}\,A\\
&=\exp\bigl(\mathrm{Gas.logSum}\ (\mathrm{blocked}\ X)\
       (\mathrm{good}\ X\ D\ u)\bigr)\exp c
  \sum_A\mathrm{paid}\,A\\
&=\exp\!\left(\sum_i v\,i-\sum_i\mathrm{addi}\,i\right)
  \sum_A\mathrm{out}\,A.
\end{aligned}
\]

No division by a forced or covered gas occurs. [Closing proof][logaction]

## 7. Quantitative premises and the actual scalar choice

`Price.output` takes a nonnegative unforced envelope `b`, nonnegative
forced envelope `f`, the actual `Ready X B b a γ δ q` criterion and
the per-site forced bound `Ac.Hit Y B f a c`. The latter is a bound
on the weighted sum of values whose full support contains a given
site; the source cover weight is nonnegative and at least one.
Consequently `priced_total` gives the exact finite-volume bounds

\[
\sum_i b\,i\le(n.\mathrm{val})^4\,\gamma,
\qquad
\sum_i f\,i\le(n.\mathrm{val})^4\,c.
\]

For `b`, the source `Ready` hypothesis uses exponent `a+δ > 0`;
for `f`, it uses exponent `a ≥ 0`. Both weights are at least one.
The exact site count is `(n.val)^4`. The exponents are not identified.

The full numbered-cluster envelope is
`logPrice X b i = clusters (blocked X) b i.2`. `logWeighed` yields

\[
\mathrm{Ac.Hit}\ (\mathrm{Z}\ X)\ B\ (\mathrm{logPrice}\ X\ b)\ a\
 \bigl(\gamma(1-q)^{-1}\bigr),
\qquad
\sum_i\mathrm{logPrice}\ X\ b\ i
\le(n.\mathrm{val})^4\,\gamma(1-q)^{-1}.
\]

Thus the hypotheses

\[
\begin{aligned}
X\,i\cap D=\varnothing&\Longrightarrow |u\,i|\le b\,i,\\
|d\,i|&\le f\,i,\\
|v\,i|&\le\mathrm{logPrice}\ X\ b\ i
\end{aligned}
\]

supply all the summability used in `output_eq`. The forced hit price
`c` need not satisfy another smallness threshold for this fixed-period
identity. Uniform renormalization estimates require their separate
forced-activity bounds. `Price.caps` gives the literal envelope

\[
|\mathrm{K}\ X\ Y\ I\ D\ u\ d\ v\ i|
\le\mathrm{manyW}\bigl(\mathrm{Sum.elim}\ f\ (\mathrm{logPrice}\ X\ b)\bigr)
 i.\mathrm{val}.\mathrm{val}.
\]

The unhealthy and healthy branches each cost one `logPrice`; they are
alternatives at the same address. [Budgets and bounds][prices]

`PreAtlas.Scroll` takes `p : BudgetPoint`, countable address types
`ι,κ`, and actual data `M : Pane G n ι κ` and
`F : Palette G n ι κ`. `M` contains complete
supports and forced addresses; `F.u` and `F.d` are the full
configuration-dependent functions. `b.Negative p M F` requires actual
numerical estimates on these functions, with the soft estimate used
only on its healthy support. The scalar choice is exactly

\[
\mathrm{star}\ M\ F\ i
=\mathrm{raw}\ M.X\ (j\mapsto F.u\ j\ 1)\ i.
\]

The configuration `1` is the identity on every bond. The same alphabet,
tuple coefficient and factorial are used for every configuration;
there is no configuration-dependent scalar family. The identity
configuration is healthy, so `priceStar` pays this value by the same
`logPrice`. [Physical component data][entry] · [Identity scalar][scroll]

## 8. Exact anchor sharing and extensive normalization

An arbitrary distinguished site would not be covariant for a winding
support with a translation stabilizer. `Emit.Anchors X` instead pairs
each numbered cluster `z` with every site of the complete root-label
support `X(z.2 none)`. The source definition is

\[
\mathrm{share}\ X\ w\ \langle z,i\rangle
=\frac{w\,z}{|X(z.2\,\mathrm{none})|}.
\]

This divisor is the cardinality of the root-label support, not the
cardinality of the entire cluster union. Nonempty elementary supports
make it strictly positive. For each complete tuple,

\[
\begin{aligned}
\sum_{i\in X(z.2\,\mathrm{none})}\mathrm{share}\ X\ w\ \langle z,i\rangle
&=|X(z.2\,\mathrm{none})|\,
   \frac{w\,z}{|X(z.2\,\mathrm{none})|}=w\,z,\\
\sum_{i\in X(z.2\,\mathrm{none})}
 |\mathrm{share}\ X\ w\ \langle z,i\rangle|
&=|w\,z|.
\end{aligned}
\]

`pays_every` uses these identities to preserve both the exact total and
absolute summability. The output anchor's complete support is still
`Z X z`; only its base site is one of the root-label sites.
[Anchor identity][emitter]

The actual `Scroll.up` is this sharing of
`-raw M.X (F.u · V) + star M F`. Its healthy bound is exactly

\[
|\mathrm{up}\ M\ F\ i\ V|
\le\mathrm{share}\ M.X\bigl(j\mapsto
 2\,\mathrm{logPrice}\ M.X\ b.\mathrm{soft}\ j\bigr)\ i.
\]

The factor two pays the raw value and the identity value. `recant`
uses the two `takeBack` branches at the actual flag set
`flags p.threshold V`. `still` reconnects these with the original
forced functions. `lifted` gives, for every complete configuration,

\[
\begin{aligned}
\sum_i M.\mathrm{initial}\ p\ F\ V\ i
&=\exp\!\left(\sum_i\mathrm{star}\ M\ F\ i
 -\sum_i(\mathrm{upcoming}\ M).\mathrm{maskedLog}\ p\
                  (\mathrm{up}\ M\ F)\ V\ i\right)\\
&\qquad\cdot\sum_i(\mathrm{lowland}\ p\ M).\mathrm{sell}\ p\
                  (\mathrm{still}\ p\ M\ F)\ V\ i.
\end{aligned}
\]

All three series are absolutely summable. Under the additional source
hypothesis `hx : OriginalLight p M F`, `recant_names` retains the
entire footprint, exact flag test, measurability and gauge invariance;
`wellLit` retains the complete product of the unmasked functions and
its regularity on a healthy full union. `OriginalLight` is a separate
input from the numerical `Negative` receipt. [Actual anchored application][scroll]

The generic encoded `Emit.insert` application uses countable `ι,κ`,
nonempty inventories `I i`, and `I i ⊆ Y i`; these are the premises
for its actual `ForcedAddress` values and address decoder. The abstract
`Restore.output_eq` above permits empty inventories. `Emit.recovers`
also retains the nonempty `X i` and its three absolute-summability
premises.

For `Emit.insert`, the source local `B` is the logarithm of the scalar
already outside the representation, `R : PathData G` and `c : Clip`
are the retained path and cutoff data, and `β` is the actual inverse
coupling. The new per-site scalar
is exactly

\[
\frac{B+\sum_i v\,i}{\mathrm{Fintype.card}(\mathrm{Site}\ n)}.
\]

The same denominator is multiplied back by the number of sites in
`Rep.exponent`. `additive_series` and the exact zero-padding/address
bijection give

\[
\begin{aligned}
\tau.\mathrm{eval}\ V
&=\exp B\,\exp\bigl(-R.\mathrm{inChannels}\ c\ p\ \beta\ V\bigr)\\
&\quad\cdot\exp\!\left(\sum_i v\,i-\sum_i\mathrm{maskedIn}\ X\ p\ u\ v\ V\ i\right)
 \sum_i\mathrm{gasAt}\ X\ Y\ I\ p\ u\ d\ v\ V\ i.
\end{aligned}
\]

The source's `τ` is precisely that inserted representation. The scalar,
complete additive term, complete forced gas and physical channels all
refer to the same configuration and data. [Representation equality][emitter]

## 9. Scope and the actual physical continuation

This derivation proves the restoration and scalar bookkeeping from the
stated source contracts. It does not manufacture the `Negative` estimates,
the complete unmasked regularity hypotheses, the retained Gaussian/Haar
locality, later source derivatives, or the calibrated history.

The active physical repeated-step code has an additional indispensable
stage: `Sward.Greenbelt.organizes` averages independent forest choices
at each coarse site before the connected logarithm. Its active
`Cadre/Sprung → Toll → Catkin → Aurora → Syllabus → Song/Embassy`
path uses the resulting `entriesPool`, `depositsPool` and `canopyPool`.
The generic identity and `Scroll.lifted` above do not replace that
argument. The complete forest-averaged density calculation is a separate
derivation; a product of individual forest averages must be justified
by the actual locality and disjoint-support theorem.

[words]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Words.lean
[logaction]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/LogAction.lean
[absence]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Absence.lean
[covered]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Covered.lean
[exponential]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Exponential.lean
[repeats]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Repeats.lean
[merge]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Merge.lean
[prices]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Prices.lean
[entry]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PhysicalNext/ALL_FIELD_PRERESET_ATLAS/Entry.lean
[scroll]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PhysicalNext/ALL_FIELD_PRERESET_ATLAS/Scroll.lean
[emitter]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Emitter.lean
