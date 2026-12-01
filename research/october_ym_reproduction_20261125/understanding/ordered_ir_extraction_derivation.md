# Ordered infinite-volume extraction on the same Wilson family

Task [#112][task], `october-pure-reproduction`. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, root. Date: 25 November 2026.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.
Source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028/`, with original submission
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

This unit reconstructs the two-stage compactness argument, its required
finite-cutoff bounds, the passage from point limits to exact lattice
smears, and the identification with the full ultraviolet limit. The
final section derives the phase-average identity conditional on the
actual character representation. It does not supply that representation
or the relativistic reconstruction.

Identifiers below belong to the cited source. Field words and their
labels remain whole throughout.

## 1. The order of the two limits

In `Extraction/Orders.lean`, a `Sequence` is a strictly increasing map
from the natural numbers to themselves. Its `cofinal` theorem says that
its values tend to infinity. An `Order f` consists of `f.mesh` and
`f.per`. The first selects cutoffs; the second selects periods.

For the source's predicate `A` on periods, its family `W N p`, and its
proposed limit `x`, `f.limits A W x` means exactly

\[
\begin{aligned}
&A(f.\mathrm{per}(k))\quad\text{for all sufficiently large }k,\\
&\exists v:\mathbb N\longrightarrow X,\\
&\quad\forall p,\ A(p)\Longrightarrow
  \lim_{j\to\infty}W(f.\mathrm{mesh}(j),p)=v(p),\\
&\quad\lim_{k\to\infty}v(f.\mathrm{per}(k))=x.
\end{aligned}
\]

Here `X` is the source's topological target space and `v` is its row-limit
witness. The mesh limit is required at every admissible fixed period,
including periods absent from the selected period sequence.

`f.late A` has a different type: here `A N p` is a two-variable predicate.
It states

\[
\exists k_0\ \forall k\ge k_0\ \exists j_0\ \forall j\ge j_0,
\quad A(f.\mathrm{mesh}(j),f.\mathrm{per}(k)).
\]

The cutoff threshold can depend on the already fixed period. This is
not a limit along a single diagonal of cutoff-period pairs.

For another order `g`, refinement is the literal composition

\[
\begin{aligned}
(f.\mathrm{refine}\ g).\mathrm{mesh}(j)
 &=f.\mathrm{mesh}(g.\mathrm{mesh}(j)),\\
(f.\mathrm{refine}\ g).\mathrm{per}(k)
 &=f.\mathrm{per}(g.\mathrm{per}(k)).
\end{aligned}
\]

Composing each convergence with the corresponding cofinal sequence
preserves the same `v` and `x`. This proves `retained`. If the target is
Hausdorff, two proposed limits for the same family and same order agree:
first uniqueness of each admissible row limit gives equality of the row
witnesses on the eventual period tail; uniqueness of their outer limit
then gives equality of the final values. This is `Order.unique` and
does not compare unrelated infrared subsequences. [Order definitions and proofs][orders]

## 2. One refinement for every countable numerical demand

In `simultaneous`, `i` ranges over the source's countable demand type,
`T i j` is the numerical sequence for that demand, and `K i` is a compact
set containing its tail. Choose the source's index `j i` with
`T i (j i) ∈ K i`. Its auxiliary sequence is exactly

\[
F(n)(i)=
\begin{cases}
T(i,n),&T(i,n)\in K(i),\\
T(i,j(i)),&T(i,n)\notin K(i).
\end{cases}
\]

Every `F n` lies in the compact product of the `K i`. The countable
product is first countable under the stated hypotheses, so compactness
supplies one strictly increasing `s` and one product limit `y`.
For each fixed `i`, the original sequence is eventually in `K i`;
cofinality of `s` therefore gives

\[
F(s(k))(i)=T(i,s(k))\quad\text{eventually},
\qquad
\lim_{k\to\infty}T(i,s(k))=y(i)\in K(i).
\]

The temporary replacement of finitely many numerical values at each
demand does not change any tail limit or any Wilson family.
[Common numerical extraction][simultaneous]

The stronger `Reserve.gather` assumes a countable demand type and, for
each demand, a first-countable Hausdorff target. It separates its two
compactness assumptions. For the source's period-admissibility
predicate `A i p`:

- `rows` gives a compact set for each fixed pair `i,p` with `A i p`.
  This set may depend on `p`.
- `outer` gives one compact set `U i` containing the doubly eventual
  values for that demand on sufficiently large selected periods.
- `uses` says the selected periods are eventually admissible.

First apply `simultaneous` to every admissible pair `(i,p)`. It gives
one mesh refinement `u` and the source's row limits `z i p`:

\[
\lim_{j\to\infty}T(i,f.\mathrm{mesh}(u(j)),p)=z(i,p).
\]

For every sufficiently large selected period, the same row tail lies in
`U i`. Compact subsets of the Hausdorff target are closed, hence

\[
z(i,f.\mathrm{per}(k))\in U(i)\quad\text{eventually in }k.
\]

Apply `simultaneous` again to these row limits, obtaining one period
refinement `w` and final values `y i`:

\[
\lim_{k\to\infty}z(i,f.\mathrm{per}(w(k)))=y(i).
\]

The output is `Order.mk u w`. Its `Keeps` receipt retains every row
witness and every final value. Neither row compactness nor outer
compactness is inferred from the other. `gather_after_raw` adds these
demands while preserving the already chosen tables themselves.
[Separate row and outer bounds][raw]

## 3. From the actual lattice bounds to compact convergence

### 3.1 Both kinds of physical bounds are needed

`C` is the source's fixed Wilson family, and `C.S.a N` its lattice
spacing. `CenteredBook.each` controls every fixed period;
`CenteredBook.expanding` controls sufficiently large periods in the
ordered sense. They are separate clauses.

The source's `Wcmain` estimate has the stronger quantifier order

\[
\begin{gathered}
\forall d\in\mathbb N,\quad\forall R>0,\quad\forall\varepsilon>0,\quad
\exists A\ge0,\quad\forall m\ge C.\mathrm{ref}(d),\\
\text{for all sufficiently large }N,\quad
\forall p,\ \forall v\text{ with }\|v\|\le R,\\
\operatorname{centeredBudget}
 \bigl(C,\langle d,v\rangle,
 A(C.S.a(m))^{-d-\varepsilon},m,N,p\bigr).
\end{gathered}
\]

Here `d` is the source's field degree, `R` its label-norm bound, and
`A` the supplied nonnegative constant. This statement is an imported
physical input at this unit's boundary. Its conversion to both clauses
does not supply the estimate itself. [Centered inputs][center]

For a fixed whole word of length `n`, `Held.fits_budget` places the
actual insertions in distinct cells of a common tiling and uses the
normalized Wilson chessboard inequality. All transformed labels receive
the same bound `A`, after taking a maximum over the finite list of
required orientations. Thus

\[
\left|C.\mathrm{numeric}(N,p,v,r)\right|
\le\prod_{i\in\operatorname{Fin}(n)}A=A^n.
\]

The geometric scale choices are explicit. For the source's positive
separation `r`, choose `m` and then `k` so that

\[
C.S.a(m)<r,
\qquad m\le k,
\qquad 6n\,C.S.a(k)<C.S.a(m).
\]

For sufficiently fine `N`, every fixed local stencil fits at scale `k`.
The last inequality is the exact `n*(2*(3*a k))` condition in the
source. It guarantees room for the finite insertion list with the paid
margins. `size_done` applies this argument separately at fixed period
and on the expanding-period tail. [Whole-word compact bound][held]

For `n+1` insertions, `Difference.comparable` gives the exact modulus
under its stated separation, margin and centered-budget hypotheses:

\[
\begin{aligned}
&\operatorname{dist}
 \bigl(\operatorname{lifted}(C,N,p,v,x),
       \operatorname{lifted}(C,N,p,v,y)\bigr)\\
&\quad\le
4(n+1)\frac{A^{n+1}}r\,
\operatorname{dist}
 \bigl(\operatorname{tag}(C.S.a(N),x),
       \operatorname{tag}(C.S.a(N),y)\bigr).
\end{aligned}
\]

Its proof transports the complete field word when changing insertion
positions. The primitive comparison uses the actual Wilson moment and
its reflected local insertions; its finite cylinder inequality is a
separate supplier. No field is replaced by a selected direction.

For the source's positive compact-neighborhood radius `T`,
`budget_epsilon` sets

\[
\begin{aligned}
L&=4(n+1)A^{n+1}/r,\\
t&=\min\!\left(\min(r,T),\frac{\varepsilon}{1+L}\right).
\end{aligned}
\]

Since `A ≥ 0`, `r,T,ε > 0`, one has `L ≥ 0`, `t > 0`, and

\[
Lt<(1+L)t\le\varepsilon.
\]

This proves the required modulus independently of the cutoff tail.
The zero-insertion case is constant and has distance zero.
[Actual primitive comparison][difference] · [Exact modulus and both tail clauses][equicontinuity]

### 3.2 Rounding does not require continuous lattice interpolants

The source's `address` uses ceiling rounding and `tag` returns the
corresponding physical lattice tuple. Its exact bound is

\[
\operatorname{dist}
 \bigl(\operatorname{tag}(C.S.a(N),
             \operatorname{address}(C.S.a(N),x)),x\bigr)
\le4n\,C.S.a(N).
\]

The right side tends to zero. On a fixed compact subset of the open
patch, sufficiently fine rounded tuples stay in a compact neighborhood
contained in that patch. If `d` is the source's lattice modulus,
`each_oscillates` uses a spatial distance below `d/4` and rounds each
endpoint with error below `d/4`. The rounded distance is then less than

\[
\frac d4+\frac d4+\frac d4=\frac{3d}4<d.
\]

This gives eventual oscillation of the step-function extensions. Those
extensions need not be continuous at finite cutoff.
[Rounding bound][round] · [Lattice-to-open-patch passage][lipschitz]

### 3.3 The local compactness calculation

In `Tame.growFrom`, `T i x` is now the source's scalar reading of a
fixed whole word, `U` its open position patch, and `D` a dense set in
that patch's locally compact ambient metric space. Suppose the numerical sequence is
Cauchy at every point of `D ∩ U` and has the stated eventual oscillation
on compact subsets of `U`.

Fix `x ∈ U` and `ε > 0`. Choose a compact neighborhood `K ⊆ U`, then
a dense point `d ∈ D ∩ K` sufficiently near `x`. For sufficiently large
`i,j`, the three available bounds give

\[
\begin{aligned}
\operatorname{dist}(T(i,x),T(j,x))
&\le\operatorname{dist}(T(i,x),T(i,d))\\
&\quad+\operatorname{dist}(T(i,d),T(j,d))\\
&\quad+\operatorname{dist}(T(j,d),T(j,x))\\
&<\frac\varepsilon4+\frac\varepsilon4+\frac\varepsilon4
=\frac{3\varepsilon}4<\varepsilon.
\end{aligned}
\]

Completeness of the complex numbers gives the source's limit `f x`.
Passing the oscillation inequality with tolerance `ε/2` to the limit
gives `dist(f y,f x) ≤ ε/2 < ε`, proving continuity inside `U`.

To prove uniform convergence on a compact `K`, suppose instead that the
error is at least `ε` along a subsequence at points of `K`. Extract a
convergent subsequence of those points with limit `p ∈ K`. The eventual
oscillation at the moving point and `p`, pointwise convergence at `p`,
and continuity of `f` bound the same error by three terms below `ε/4`.
Consequently

\[
\varepsilon\le\text{error}<3\varepsilon/4,
\]

a contradiction. This is exactly the source's `Meets` conclusion.

`localAscoli` assumes countably many demands, a locally compact,
second-countable metric position space for each demand, and the stated
pointwise eventual numerical bounds. It first applies the numerical
compactness argument to the countable dense sets for every requested
reading, then applies this calculation. `setMeshes` includes all periods in that countable demand
type; `first_surface` subsequently performs one period extraction for
the resulting tables. The source's multilinear reconstruction preserves
arbitrary complete label inputs on these same sequences.
[Complete local compactness proof][tame] · [Whole-label extension][stencil] · [Two common extraction stages][lipschitz]

## 4. Exact lattice smears and both dominated-convergence passages

The source distinguishes four position domains. `conf n` excludes
coincidence of whole insertion points. `NoHit C.S p n` excludes
coincidence modulo the physical period. `generic n` additionally
excludes equality of any corresponding spatial or time coordinate of
distinct points. `Cyclic C.S p n` imposes the corresponding stronger
condition modulo the period. Inside the strict fundamental cell,
`NoHit` agrees with `conf`, and `Cyclic` agrees with `generic`.

`Test n` is smooth and compactly supported in `conf n`. Its `suitable`
condition places that support strictly inside the period cell. Every
fixed test eventually satisfies this condition as the physical period
grows. [Exact position domains][patch]

### 4.1 The lattice measure factor

The source partitions the right-closed fundamental cell into disjoint
rounding cells. A cell for `n` four-dimensional insertion points has
exact Lebesgue measure

\[
\operatorname{volume}(\operatorname{segment}(t,r))=t^{4n},
\qquad t>0.
\]

There are exactly `4n` interval factors, each of length `t`, under the
source's measure-preserving identification. At `n=0` the product and
the cell measure both equal one.

For the source's `densityCell`, finite additivity and integration of
each constant cell therefore give

\[
\begin{aligned}
&\int \operatorname{densityCell}(C,N,p,v,t)(x)\,dx\\
&\quad=(C.S.a(N))^{4n}
\sum_{r:\operatorname{Fin}(n)\to\operatorname{Site}(C.\mathrm{side}(N,p))}
t(\operatorname{cells}(C,N,p,r))\,
C.\mathrm{numeric}(N,p,v,r)\\
&\quad=\operatorname{smears}(C,N,p,v,t).
\end{aligned}
\]

Here `t` in `densityCell` denotes the source's test, whereas the positive
`t` in the preceding cell-volume formula denotes its local spacing
parameter. The exact source identity is `exactSmear`; there is no
limiting quadrature error in this equality.
[Cell measure][round] · [Exact finite integration][stepsum]

### 4.2 Fixed period

Let `P p` be the selected fixed-period table. Its `Meshes` receipt gives
local uniform convergence on the `Cyclic` patch and continuity of the
limit there. The rounded tuple tends to the original point, so
`mesh_pointwise` gives

\[
\operatorname{densityCell}
 (C,f.\mathrm{mesh}(j),p,v,t)(x)
\longrightarrow t(x)(P(p)).\mathrm{read}(x,v)
\]

for every `x` in that patch. Outside the fundamental cell the test
vanishes, because it is suitable.

The source's `R` bounds the norm of the fixed test, and `D` is the
nonnegative lattice bound on its compact support. The complete
majorant is

\[
B(x)=\mathbf1_{\operatorname{Fund}(C.S,p,n)}(x)\,R D.
\]

It is integrable since the fixed fundamental cell has finite volume.
If the test evaluated at a rounded point is nonzero, that rounded point
lies in its compact support and the same `D` applies. If the test is
zero, the full product is zero.

The complement of `Cyclic` is contained in a countable union of proper
affine hyperplanes, one for each pair of distinct insertion indices,
axis and integer periodic displacement. Each has zero Lebesgue measure.
Thus the preceding convergence holds almost everywhere. Dominated
convergence and `exactSmear` give

\[
\lim_{j\to\infty}\operatorname{smears}
 (C,f.\mathrm{mesh}(j),p,v,t)
=\int t(x)(P(p)).\mathrm{read}(x,v)\,dx.
\]

Null exceptional sets justify this integration step; they do not
establish pointwise limits on those sets. [Null-set proof][ties] · [Fixed-period integral proof][integrate]

### 4.3 Infinite volume

The outer step needs one bound on the fixed compact support for all
sufficiently large selected periods. `ring_bound` obtains it from the
separate `Bound.volume` clause. Enlarge the support to a compact
neighborhood inside `conf n`, apply the doubly eventual lattice bound,
and pass to the already established mesh limit at each such period:

\[
\|(P(f.\mathrm{per}(k))).\mathrm{read}(x,v)\|\le D
\]

for generic points in the support and sufficiently large `k`.
The source's new majorant is

\[
B(x)=\mathbf1_{\operatorname{tsupport}(t)}(x)\,R D.
\]

Its support is the same fixed compact set for the entire period
sequence. The `VolumePoints` receipt gives convergence to `S.read x v`
on generic points. Their complement has measure zero. Dominated
convergence therefore gives

\[
\lim_{k\to\infty}
 \int t(x)(P(f.\mathrm{per}(k))).\mathrm{read}(x,v)\,dx
=\int t(x)S.\mathrm{read}(x,v)\,dx.
\]

Combining the last two displays is precisely `Order.poses`. The same
`C`, `P`, `S` and refined order occur in both limits.
[Outer bound and outer integral proof][integrate]

## 5. Smooth continuation through coordinate ties and positivity

The raw extraction does not itself produce pointwise convergence at
coordinate ties. `RawLimits.ready` has a precise separate input: a
smooth table `T` agreeing with `S` on the generic patch. It then retains
the same fixed-period tables `P`, replaces the outer generic limit by
`T`, and reruns `Order.poses` with the same compact bounds. Thus it
obtains the same ordered smear limits for `T`.

`Org.Arrives.serves` supplies that smooth table using its separately
proved through-tie regularity data. `Cleaner.mesh` records the retained
`RawLimits C f T P`; `Cleaner.stay` assembles the hierarchy on this
same `T`. This unit has inspected the assembly but has not reproduced
all detector, relay and through-tie regularity estimates.
[Generic agreement and retained tables][lipschitz] · [Smooth-table assembly][org]

Reflection positivity uses the actual normalized Wilson measure.
For the source's finite family of half-space observables `W i` and
arbitrary complex coefficients `e i`, the whole observable
`Σ i, e i * W i` is admissible. Sesquilinearity gives its positive
quadratic form exactly as

\[
0\le
\sum_i\sum_j\overline{e_i}\,e_j\,
\operatorname{form}(\beta,p,W_j,W_i).
\]

`realPositive` transfers each entry by the same ordered smearing
limits and takes the limit of this finite sum. The nonnegative cone is
closed. The result includes every cross term and the zero-length word;
it is not a positivity statement for one selected field only.
The finite-cutoff positivity theorem and its local-support receipts
remain separate supplied inputs. [Full finite quadratic form and passage to the limit][harvest]

## 6. Remove the mesh subsequence while preserving the table

Fix the actual `R.family`, an extraction order `f`, and a `Spec.Final`
for table `S`. Its `room.ordered` supplies, for every whole word `v`
and suitable test `t`, the source's row limits `D p`:

\[
\lim_{j\to\infty}\operatorname{smears}
 (R.\mathrm{family},f.\mathrm{mesh}(j),p,v,t)=D(p).
\]

The independently established
`PositionsUV R.family Extraction.Sequence.full` supplies a smooth
fixed-period kernel `g` and convergence of the full cutoff sequence:

\[
\lim_{N\to\infty}\operatorname{smears}
 (R.\mathrm{family},N,p,v,t)=t.\mathrm{applyTo}(g).
\]

Restricting the second convergence to `f.mesh` preserves its limit.
Uniqueness in the complex numbers therefore gives

\[
D(p)=t.\mathrm{applyTo}(g).
\]

The original outer convergence of `D(f.per k)` is unchanged. Hence

\[
\bigl(\operatorname{Order.mk}
 (\operatorname{Sequence.full},f.\mathrm{per})\bigr)
.\mathrm{Ordered}(R.\mathrm{family},S).
\]

This is the complete proof of `FullVolume.Final.from_spec`. It
identifies the full ultraviolet limit with the previously selected
table; it does not claim all other `Final` receipts on the enlarged
order. The full ultraviolet estimate itself is derived in the separate
[ultraviolet Cauchy unit](uv_cauchy_derivation.md).
[Exact positional contract][profiles] · [Same-table identification][program]

## 7. The phase average recovers this table

This section is conditional on the actual source character data.
In `Spread.Resolution.Out`, `R.X` is the compact phase space,
`R.μ` its probability measure, and `R.character i` the continuous
multiplicative star-preserving functional for phase `i` on the
source's whole-word algebra. The representation has full support and
includes all characters. These are substantive producer obligations.

The source's `P.slot` represents a whole word placed in a positive-time
slab. For a distinct-point word `q`, `place_exists` chooses one common
translation `t` and slab width `d` containing the complete word. Every
phase's `receives` receipt then says

\[
(T(i)).\mathrm{expect}(q)
=R.\mathrm{character}(i)
 \bigl(P.\mathrm{slot}(\operatorname{carry}(q,t),d,Hd)\bigr).
\]

Here `Hd` is the source's proof that this translated whole word lies
in the slab. `V.omega0` is the source's vacuum vector in its
whole-word algebra representation. The `ground` and `insertValue`
identities, together with the separate source assumption
`S.Homogeneous`, give the exact calculation

\[
\begin{aligned}
\int (T(i)).\mathrm{expect}(q)\,dR.\mu(i)
&=\int R.\mathrm{character}(i)
  \bigl(P.\mathrm{slot}(\operatorname{carry}(q,t),d,Hd)\bigr)
  \,dR.\mu(i)\\
&=\left\langle V.\omega_0,
 P.\mathrm{slot}(\operatorname{carry}(q,t),d,Hd)
 V.\omega_0\right\rangle\\
&=S.\mathrm{expect}(\operatorname{carry}(q,t))\\
&=S.\mathrm{expect}(q).
\end{aligned}
\]

The periodic Wilson limits determine `S`; the display identifies `S`
with the phase average. It does not identify every individual
`T i` with `S`, nor produce an additional periodic volume subsequence
converging to each individual phase. The source's later all-character
reconstruction retains this same average identity.
[Whole-word phase readings and barycenter proof][mixture]

## 8. Boundary of this reproduction

The following are derived above: two-stage numerical compactness with
separate hypotheses; the full compactness epsilon calculations; the
exact cell factor; both dominated-convergence arguments; preservation
under refinement; finite-form positivity transport; same-table full
mesh identification; and the conditional whole-word phase average.

The following still require their own complete quantitative or analytic
producer derivations:

- The centered physical estimates and the finite-cylinder/chessboard
  inequalities used in the lattice modulus and compact bound.
- The through-tie smoothness, detector and relay estimates used to
  create `Cleaner` and the corrected field algebra.
- The character representation, full-support measure, phase estimates,
  analytic continuation, common operator domain and relativistic field
  reconstruction.
- The independent full ultraviolet Cauchy suppliers are tracked in
  their own unit; their use here is by its stated contract.

No infrared uniqueness, mass gap, or supersymmetric extension is
established by this unit. Its lexical registry and the official Lean
replay have separate verification scopes.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[orders]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Orders.lean
[simultaneous]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Simultaneous.lean
[raw]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/EXTRACTION/Raw.lean
[center]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Center.lean
[held]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Held.lean
[difference]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Difference.lean
[equicontinuity]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Equicontinuity.lean
[round]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Round.lean
[lipschitz]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Lipschitz.lean
[tame]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Tame.lean
[stencil]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Stencil.lean
[patch]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Patch.lean
[stepsum]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/StepSum.lean
[ties]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Ties.lean
[integrate]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Integrate.lean
[org]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Org/Input.lean
[harvest]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Harvest.lean
[profiles]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Profiles.lean
[program]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Finale/Program.lean
[mixture]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Phase/Mixture.lean
