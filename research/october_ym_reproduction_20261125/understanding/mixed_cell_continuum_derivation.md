# Complete mixed-cell products and their ordered continuum limits

Status: bounded reconstruction of the actual `Next.PHASE.Aligned`,
`Roots` and `Passage` proofs, their whole-field budget transport through
`Around` and `Lease.alive`, and the direct `Trains.words_bound` consumer.
The quantitative input `CellHyp.centered` and the original existence of
`PointLimits` retain their own analytic producers.

Committee source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028`. Standalone comparison:
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

Author: ChatGPT, GPT-6 Astra Pro, root. Human operator: Li Botao.
Task: `october-pure-reproduction`, issue 112. Project input:
`682f6360f0271a86f725d44f710d76970e974520`.

## 1. The full Wilson moment and the actual cell root

The source `C : Family G` supplies the same cutoff field family and Wilson
law throughout. Its `C.book.Token` includes both the grade and the whole raw
label. The source `seen` is exactly

\[
C.\operatorname{seen}v\,x=C.O\,N\,p\,v.2\,x,
\qquad
C.\operatorname{numeric}N\,p\,v\,x
=\int\prod_i C.\operatorname{seen}(v_i)(x_i)(U)\,
  \mathrm d\operatorname{law}(G,C.\operatorname{side}N\,p,C.\beta N\,p)(U).
\tag{1.1}
\]

The grade argument in `C.O` is `v.1`. No field coefficient is discarded.
`C.num` is the exact integral identity in (1.1). [Family][family]

For the source tiling `T`, `T.Cell` is its complete finite cell set and
`T.copy` is its original lattice pullback, with complex conjugation when
`T.hand` is odd. The source `rootTest` means

\[
\begin{aligned}
T.\operatorname{rootTest}\beta\,F
&=
\left\|
\operatorname{moment}\beta
 \left(U\longmapsto
       \prod_{s:T.\operatorname{Cell}}T.\operatorname{copy}s\,F(U)\right)
\right\|^{1/\operatorname{card}(T.\operatorname{Cell})},\\
\bigl(T.\operatorname{rootTest}\beta\,F\bigr)^{
       \operatorname{card}(T.\operatorname{Cell})}
&=
\left\|\operatorname{moment}\beta
      \bigl(T.\operatorname{fullAt}(\text{constant }F)\bigr)\right\|.
\end{aligned}
\tag{1.2}
\]

Here `card` denotes the source `Fintype.card`. Its value is positive.
The second equality follows from nonnegativity of the norm and
\( (1/\operatorname{card}(T.\operatorname{Cell}))
   \operatorname{card}(T.\operatorname{Cell})=1\).
It remains valid when the moment is zero. [Tiling][tiling]
[Power identity][chess]

The source `Interior K F` consists of gauge invariance, measurability,
local dependence on the full set `K`, and a finite uniform bound over the
compact cutoff configuration space. It is closed under complete finite
products. `Seam` supplies the original chessboard inequality; `planted`
applies it to an injective list of occupied cells by placing the constant
field `1` at every unoccupied cell:

\[
\left\|\operatorname{moment}\beta
 \left(U\longmapsto\prod_iT.\operatorname{copy}(c_i)(F_i)(U)\right)\right\|
\le\prod_iT.\operatorname{rootTest}\beta(F_i).
\tag{1.3}
\]

The map `c` must be injective and every whole `F_i` must be interior to
cell zero. The unused factors contribute exactly
\(T.\operatorname{copy}s\,1=1\) and
\(T.\operatorname{rootTest}\beta\,1=1\).
There is one expectation in (1.3), with its norm outside the integral.
[Interior][interior] [Certificate][certificate] [Planting][embedded]

For `center C.S p h o` at scale `m≤N`,

\[
C.S.a(N)\,
  (\operatorname{center}C.S\,p\,h\,o).\operatorname{side}
=C.S.a(m),\qquad
\frac1{\operatorname{card}
 ((\operatorname{center}C.S\,p\,h\,o).\operatorname{Cell})}
=\left(\frac{C.S.a(m)}{(C.S.\operatorname{period}p).\operatorname{val}}\right)^4.
\tag{1.4}
\]

The center is obtained by subtracting
the integer half-width from `o`. Later, `T.newly o` replaces the base by
`o` itself. It does not add `o` to the old base. [Packing][packing]
[Base replacement][proximity]

## 2. Quantifiers and the complete oriented budget

For the source order `f`, the predicate `f.late` is exactly

\[
\exists k_0\ \forall k\ge k_0\
\exists j_0\ \forall j\ge j_0,\quad
\text{the assertion at }(N,p)=(f.\operatorname{mesh}j,f.\operatorname{per}k).
\tag{2.1}
\]

The inner threshold can depend on the fixed outer period index.
No diagonal sequence or period-independent inner threshold is supplied.
[Orders][orders]

`centeredBudget C v A m N p` gives `m≤N`, the requisite original field
grade cutoff, and, at every center `o`, both interiority and

\[
(\operatorname{center}C.S\,p\,h\,o).
  \operatorname{rootTest}(C.\beta N\,p)(C.\operatorname{seen}v\,o)\le A.
\tag{2.2}
\]

`Spin.Frame` consists of a signed lattice rotation and a conjugation
choice. Its `token` operation retains the whole raw label. For original
frames `p,q`,

\[
\operatorname{token}
 (\operatorname{token}v\,p)\,q
=\operatorname{token}
 v\,(q.1p.1,\ p.2\operatorname{xor}q.2),
\quad
\operatorname{token}
 (\operatorname{token}v\,(p.1^{-1},p.2))\,p=v.
\tag{2.3}
\]

The actual `Single C v A k N p` is `imageBudget` for the singleton tuple.
It requires (2.2) for every frame and requires every displacement in the
entire transformed field stencil to have lattice size strictly below
`span C.S h p` in every axis. Consequently `Single.moves` has exactly the
same price `A` for every further original frame. [Centered contracts][center]
[Whole frames][around] [Single][roots]

The source `CellHyp.centered` has the stronger ordering

\[
\forall d\in\mathbb N\quad\forall\varepsilon>0\quad\forall R>0\quad
\exists m_0\ge C.\operatorname{ref}d\quad
\exists A\ge0\quad
\forall m\ge m_0\quad\forall\eta>0:\qquad
f.\operatorname{late}
\left[
\begin{array}{l}
\exists h:m\le N,\quad
\forall\|v\|\le R,\ \forall x,\\
\operatorname{Interior}\text{ at }x,\quad
\operatorname{rootTest}\le A(C.S.a(m))^{-d-\varepsilon}+\eta .
\end{array}\right]
\tag{2.4}
\]

The grade `d` is a natural number; positivity is required of
`ε,R`, not of `d`. The constant `A` is independent of `m`.
The arbitrarily small `η` is fixed before its two eventuality thresholds.
This is the whole replicated-product estimate at the centered field.
[Exact input][packing]

For completeness, the direct `Seats.rates` conversion uses
`ε=η=1`. Since `C.S.a 0=1` and the scale decreases,
\(1\le(C.S.a(k))^{-1}\), so

\[
A(C.S.a(k))^{-d-1}+1
\le (A+1)\bigl((C.S.a(k))^{-1}\bigr)^{d+1}.
\tag{2.5}
\]

The source `mirror_ball` first bounds every signed linear action on
every raw grade `d≤D` in operator norm. Conjugation preserves the norm.
It chooses one positive raw-ball radius `Q` for all these frames;
orthogonality of the raw-label action is not assumed. The finitely many
grade bounds then admit one threshold `F` and one positive price `B`.
For the source finite grade index `i`, taking the original `P=D+1` gives

\[
b(i)\bigl((C.S.a(k))^{-1}\bigr)^{d+1}
\le B\bigl((C.S.a(k))^{-1}\bigr)^P
\qquad(d\le D,\ k\ge F).
\tag{2.6}
\]

Finally `Around.fit` supplies the full finite stencils for every frame.
Indeed, for each fixed stencil displacement,
its size times `C.S.a(f.mesh j)` tends to zero, whereas `C.S.a(k)>0`;
the exact scale identity in (1.4) gives the required integer inequality.
Thus the same `F,P,B` price every complete raw label with
`v.1≤D` and `‖v.2‖≤R`. The eventual cutoff threshold may depend on the
chosen label. The constants do not depend on the number of replicas.
[Rates][seats] [Stencil fit][held]

`CellHyp` alone supplies the expanding-period branch used here.
The separate fixed-period branch in `CenteredBook.each` is a distinct
input to other extraction arguments. `CenterPort.book` preserves that
distinction. [Centered contracts][center]

## 3. Transporting a centered budget to a complete uncentered field

The source `Around.swept` begins with a point on the smaller centered grid
inside a larger tiling `X`, whose side is divisible by the smaller span.
`OnGrid.turns` proves that every coarse reflected copy remains on that
same smaller centered grid. This uses the odd subdivision identity in
`copy_home`, including the original link-seam displacement.

Each coarse copy therefore coincides with one smaller-grid copy.
The assignment of coarse cells to smaller cells is injective: equality
of the copied positions would put a point in two different coarse
chambers. The original frame identities (2.3) match the whole fields,
so `planted` bounds the complete coarse replicated product by
\(A^{\operatorname{card}(X.\operatorname{Cell})}\).
Taking the positive integer root using (1.2) gives

\[
X.\operatorname{rootTest}(C.\beta N\,p)(C.\operatorname{seen}u\,o)\le A.
\tag{3.1}
\]

There is no one-field factorization assumption. [Grid transport][ongrid]
[Swept arrays][around]

The source `bracket` then reaches a general point with margin three
times the smaller span. With its own local symbol `d=span C.S h p`,
for each geometric axis it constructs an integer path `v` and an index
`j≤d` such that

\[
v(j)=o,\qquad
v(l+1)=v(l)+\operatorname{step}i,\qquad
v(l)\in X.\operatorname{margin}0(2d)\quad(0\le l\le d),
\tag{3.2}
\]

and both endpoints are on the smaller grid in that axis.
Every other coordinate stays fixed. The integer construction writes
the coordinate relative to the seam bias as quotient and remainder;
the original margin `3d` leaves `2d` for every intermediate site.
These are operations on lattice positions, with the entire field
`C.seen u` unchanged. [Bracketing][ongrid]

The actual chessboard translation inequality is

\[
\bigl(T.\operatorname{rootTest}\beta F\bigr)^2
\le
T.\operatorname{rootTest}\beta(F\circ\operatorname{translate}(-\operatorname{step}i))
\ T.\operatorname{rootTest}\beta(F\circ\operatorname{translate}(\operatorname{step}i)).
\tag{3.3}
\]

Its proof translates the full replicated product and pairs cells by
`T.mate`, which exchanges the two signs. The square of the resulting
product is exactly the product of the two roots raised to the full
number of cells. [Translation inequality][slide]

In `max_end` the source nonnegative sequence `g` obeys
\(g(i+1)^2\le g(i)g(i+2)\).
If \(g(i)<g(i+1)\) but \(g(i+2)\le g(i+1)\), then

\[
g(i)g(i+2)\le g(i)g(i+1)<g(i+1)^2,
\tag{3.4}
\]

a contradiction. Thus a strict increase propagates to the last
endpoint. Induction gives the larger endpoint as a bound everywhere,
including zero endpoints, without taking logarithms or dividing by
values of `g`. `pathway` applies this argument to (3.2). Induction over
the finite set of geometric axes makes all endpoint coordinates smaller
grid coordinates; (3.1) bounds every resulting endpoint. This proves
`Around.interior_from` with the unchanged price `A`.
[Endpoint argument][slide] [Interior transport][around]

For `Lease.alive`, take the inverse original frame of the occupied
cell `z` and pull the position back to cell zero. The full transformed
stencil has size below the smaller span. `figure` places that stencil
inside the containing cell and supplies all four `Interior` fields.
`interior_from` and `Spin.uses` then give one entire field `U` with

\[
T.\operatorname{copy}z\,U=C.\operatorname{seen}(q_j)y,\qquad
\operatorname{Interior}(T.\operatorname{chamber}0)U,\qquad
T.\operatorname{rootTest}(C.\beta N\,p)U\le A.
\tag{3.5}
\]

The third-margin premise and divisibility of the smaller span into
`T.side` are retained exactly. [Alive][lease] [Support][held]

## 4. Aligned coarse and fine tilings retain all reflections

The source `T,Y` are link tilings with
`Y.base=T.base` and `Y.side∣T.side`.
`Inside T K x` says that `x` has margin `K` in the cell containing it.
The source `stripe` is the residue of `x−T.base` modulo the cell side.
For link seams,

\[
\operatorname{Inside}T\,K\,x
\quad\Longleftrightarrow\quad
K\le(\operatorname{stripe}T\,x\,a).\operatorname{val},
\quad
(\operatorname{stripe}T\,x\,a).\operatorname{val}+K<T.\operatorname{side}
\quad\text{for every }a .
\tag{4.1}
\]

If two positions share a `Y` cell, their coarse cell also agrees:
when `T.side=c*Y.side`, the coarse integer cell coordinate is the fine
integer cell coordinate divided by `c`. The same remainder calculation
shows that a fine margin implies the corresponding coarse margin.
[Aligned cells][aligned]

Under a coarse reflection, the fine residue is exactly

\[
\operatorname{stripe}Y(T.\operatorname{copyMap}s\,x)a
=
\begin{cases}
-1-\operatorname{stripe}Y\,x\,a,&(T.\omega s).\operatorname{flip}a,\\
\operatorname{stripe}Y\,x\,a,&\text{otherwise}.
\end{cases}
\tag{4.2}
\]

The `−1` is the original link-seam convention. If the residue has
integer value `u`, the reflected value is
`Y.side−(1+u)`. The two margin inequalities in (4.1) exchange:

\[
K\le u,\quad u+K<Y.\operatorname{side}
\quad\Longleftrightarrow\quad
K\le Y.\operatorname{side}-1-u,\quad
Y.\operatorname{side}-1-u+K<Y.\operatorname{side}.
\tag{4.3}
\]

Thus every coarse reflection preserves the complete fine-cell margin.
The original torus separation is preserved as well.
These facts apply to all copies, including copies in different coarse
cells. [Reflected residues][aligned]

## 5. The root of an entire exterior group

In `exterior_group` the complete exterior tuple `v,x` lies in one
coarse cell `o`. Each point has the required fine margin, and each pair
of different exterior points has torus separation strictly greater than
`Y.side`. Multiple exterior fields in the same coarse cell are allowed.

The proof uses its original pulled-back positions `y_i`,
inverse frame `f` and whole labels `w_i=token(v_i,f)`.
Its fields are `g_i=C.seen w_i y_i` and their complete product is `F`.
The exact copy identity is

\[
T.\operatorname{copy}o\,F
=\prod_{i:\kappa}C.\operatorname{seen}(v_i)(x_i).
\tag{5.1}
\]

Complex conjugation in `T.copy` distributes over that complete product.
The preceding margins and full stencils give interiority of every
`g_i` and hence of `F`. [Exterior group][roots]

To estimate the root, the source indexes **all** copies by
`T.Cell × κ` and sets, in its own notation,

\[
z(s,i)=T.\operatorname{copyMap}s(y_i),\qquad
W(s,i)=\operatorname{token}(w_i,\operatorname{way}T\,s),
\qquad c(s,i)=Y.\operatorname{which}(z(s,i)).
\tag{5.2}
\]

The map `c` is injective. Equality of fine cells first forces equality
of coarse cells by `shared_cell`, so `s=t`. If `i≠j`, equality of the
fine cells would imply separation at most `Y.side` by `extent`;
`separation_copy` identifies this separation with that of the original
`x_i,x_j`, contradicting their strict separation. No multiplicity is
removed from `T.Cell × κ`.

The twice-transformed `Single` budgets retain the same `B≥0`.
`Lease.alive` supplies full fine-cell fields `D(s,i)`, and the exact
whole-array identity is

\[
T.\operatorname{fullAt}(\text{constant }F)(U)
=\prod_{(s,i):T.\operatorname{Cell}\times\kappa}
     Y.\operatorname{copy}(c(s,i))(D(s,i))(U).
\tag{5.3}
\]

Applying (1.3) once in `Y` gives

\[
\begin{aligned}
\bigl(T.\operatorname{rootTest}(C.\beta N\,p)F\bigr)^{
       \operatorname{card}(T.\operatorname{Cell})}
&\le
\prod_{(s,i)}Y.\operatorname{rootTest}(C.\beta N\,p)(D(s,i))\\
&\le B^{\operatorname{card}(T.\operatorname{Cell})
           \operatorname{card}\kappa}\\
&=\bigl(B^{\operatorname{card}\kappa}\bigr)^{
           \operatorname{card}(T.\operatorname{Cell})}.
\end{aligned}
\tag{5.4}
\]

The positive integer power is increasing on nonnegative reals, hence

\[
T.\operatorname{rootTest}(C.\beta N\,p)F
\le B^{\operatorname{card}\kappa}.
\tag{5.5}
\]

For the empty group `F=1`, both sides of (5.5) are `1`.
For `B=0` and a nonempty group, (5.4) forces the root to vanish.
The proof has no division by `B`. [Whole root proof][roots]

## 6. All main fields and all exterior groups in one expectation

In `cutoff_bound`, main points `x_i` are pairwise separated by more
than `T.side` and are separated from **every** exterior point `y_j`
by more than `T.side`. Exterior pairs need only the finer separation
greater than `Y.side`.

The source map `c_i=T.which x_i` is injective. Let `s` be the source
range of `j↦T.which y_j` and `f` its range factorization. The occupied
exterior coarse cells are disjoint from all main cells. Thus the source
`D=Sum.elim c (fun p : s => p.val)` is injective on the disjoint union
of main labels and occupied exterior coarse cells.

`Lease.alive` supplies each main field with root price `A`.
Section 5 supplies the **entire** exterior fiber over a coarse cell
`p` with price \(B^{\operatorname{card}\{j\mid f(j)=p\}}\).
The original `gather` identity is just the exact finite product
reindexing by all fibers. Consequently

\[
\begin{aligned}
&\left\|\operatorname{moment}(C.\beta N\,p)
 \left(U\longmapsto
   \prod_{i:\iota}C.\operatorname{seen}(u_i)(x_i)(U)
   \prod_{j:\kappa}C.\operatorname{seen}(v_j)(y_j)(U)\right)\right\|\\
&\qquad\le
A^{\operatorname{card}\iota}
  \prod_{p:s}B^{\operatorname{card}\{j\mid f(j)=p\}}\\
&\qquad=
A^{\operatorname{card}\iota}B^{\operatorname{card}\kappa}.
\end{aligned}
\tag{6.1}
\]

This is a single Wilson expectation. The fiber reindexing is not a
probabilistic independence assertion.

The source explicitly assumes `B≥0`. It does not add a separate
`A≥0` premise: whenever a main field exists, its nonnegative root and
its supplied root bound imply `A≥0`. If the main set is empty,
`A^0=1`. These cases agree with the complete finite-product argument.
[Cutoff proof][roots]

## 7. Finite residue patterns pay for arbitrarily many replicas

In `Passage`, `Pattern s x y` means that each coordinate difference
is an integer multiple of the source spacing `s`.
`ceilPoint t x` and `address t x` use the original ceiling convention.
For `t>0` and the original natural number `K`,

\[
|y_a-x_a|\le tK
\ \Longrightarrow\
\left|
\left\lceil\frac{y_a}{t}\right\rceil
-\left\lceil\frac{x_a}{t}\right\rceil
\right|\le K .
\tag{7.1}
\]

Indeed,
\[
\frac{y_a}{t}\le\frac{x_a}{t}+K
\ \Longrightarrow\
\left\lceil\frac{y_a}{t}\right\rceil
\le\left\lceil\frac{x_a}{t}\right\rceil+K,
\tag{7.2}
\]
and exchanging `x,y` gives the reverse inequality. There is no extra
rounding unit. Likewise a difference equal to an integer multiple of
`t*T.side` gives exactly equal stripes after rounding and wrapping.
[Rounding and patterns][passage]

The actual scales satisfy `m≤k≤l≤b≤N`. The original main positions
belong to at most `P` residue patterns at spacing `C.S.a m`.
They may move independently by at most `C.S.a k` in every axis.
The exact required headrooms are

\[
P\cdot2(5C.S.a(k))<C.S.a(m),\qquad
(\operatorname{card}\kappa)\cdot2(3C.S.a(b))<C.S.a(l).
\tag{7.3}
\]

Multiplying the native integer spans by `C.S.a N` converts these
inequalities exactly into their lattice versions.
The original coarse tiling first fits only the `P` rounded pattern
representatives, with margin `5d`, where this proof's
`d=span C.S (k≤N) p`. All original main positions then inherit that
margin from their identical stripes.

The counting proof of `fits_together` excludes at most `2K` base
residues per position and per axis. Thus `P·2K<T.side` leaves an
available base residue; the geometric axes can be chosen separately.
It counts pattern representatives, not the number of main replicas.
[Residue counting][proximity]

The fine tiling next fits every exterior point with margin
`3*span C.S (b≤N) p`. `shift_into` adjusts the desired common base
by the integer vector `w` with

\[
|(w_a)|<Y.\operatorname{side}\le d .
\tag{7.4}
\]

The middle inequality follows from exact span divisibility and
`k≤l`. By (7.1), each perturbed rounded main position differs from
its old one by an integer vector `u` with `|u_a|≤d`.

For the old main residue `r` the new residue before reduction is
`r+u_a−w_a`. The inequalities are exactly

\[
\begin{aligned}
r+u_a-w_a&\ge r-2d\ge3d,\\
r+u_a-w_a+3d&\le r+5d<T.\operatorname{side}.
\end{aligned}
\tag{7.5}
\]

Thus reduction modulo the side changes nothing, and the new margin is
`3d`. Both tilings use `newly` with the same final base
`o+wrap w`. Their original center offsets need not agree:
`newly` has replaced both offsets. The output provides all required
main and exterior margins simultaneously. [Margin preservation][aligned]
[Common-base construction][passage]

## 8. Periodic separation and the exact cutoff bound

`Gapped e s r x` uses the source equivalence
`e : ι ⊕ κ ≃ Fin n`. It requires main–main and main–exterior
`cubedist` greater than `s`, and exterior–exterior `cubedist`
greater than `r`. The distance includes all four geometric axes.
The complete set is open because it is a finite intersection of
strict continuous inequalities.

The source `Gaps.off` requires the distance from a coordinate
difference to **every** period multiple to be at least its stated lower
bound. `Gaps.torus` then says that every congruent integer
representative of that coordinate difference obeys the same lower
bound after multiplication by `C.S.a N`.

In `separated_sites`, a strict `cubedist` gap greater than
`C.S.a m` supplies one axis with that strict gap. Taking the native
minimum-length torus representative and using
`C.S.a N * span C.S (m≤N) p=C.S.a m` yields

\[
\operatorname{span}C.S\,(m\le N)\,p
<
\operatorname{separation}(\operatorname{wrap}u_i)
                         (\operatorname{wrap}u_j).
\tag{8.1}
\]

The all-period-multiple condition prevents a shorter wrapped
separation from invalidating the estimate. [Periodic distances][gaps]
[Separation proof][passage]

`numeric_bound` applies the common-base margins from section 7 and
(8.1) at levels `m,l` to the rounded tuple. The equivalence `e`
reindexes the original full product into its main and exterior
factors under the **same** measure. Section 6 then gives exactly

\[
\left\|C.\operatorname{numeric}N\,p\,v
  \left(i\longmapsto\operatorname{wrap}
       (\operatorname{address}(C.S.a(N))y)_i\right)\right\|
\le A^{\operatorname{card}\iota}B^{\operatorname{card}\kappa}.
\tag{8.2}
\]

The tuple `y` need not obey the residue pattern equations. Its
independent closeness to the original patterned tuple `x` is enough.
[Numeric transfer][passage]

## 9. The two limits and the full configuration neighborhood

The source `PointLimits f C S` supplies one family `Q` of
fixed-period tables. Its `Meshes` clause supplies continuity on
`Cyclic C.S p n` and local uniform cutoff convergence there.
Its `VolumePoints` clause supplies local uniform convergence of
`Q(f.per p)` to the same `S` on `generic n`.

`generic n` consists of tuples with no equality in any geometric
axis between different positions. `conf n` requires only that full
positions be pairwise distinct. The target tuple `x` in
`point_bound` belongs to `conf n`; it need not belong to `generic n`.
[Point-limit contracts][limits] [Configuration domains][configurations]

The direct `evaluated` proof is needed because lattice positions
move with the cutoff. It places the rounded tuple in a compact
neighborhood inside `Cyclic`, uses `Meshes.onK` for its difference
from `Q_p` at that rounded tuple, and uses continuity of `Q_p` for
the tuple itself. Both terms converge on the same mesh sequence.
[Moving evaluations][limits]

The original rounding bound and its consequence are

\[
\operatorname{dist}
\bigl(\operatorname{tag}(C.S.a(N))
       (\operatorname{address}(C.S.a(N))y),y\bigr)
\le (4n)C.S.a(N),\qquad
\operatorname{tag}(C.S.a(f.\operatorname{mesh}j))
 (\operatorname{address}(C.S.a(f.\operatorname{mesh}j))y)
\longrightarrow y .
\tag{9.1}
\]

This is an exact upper bound followed by an ordinary limit.
[Rounding convergence][round]

Fix a generic tuple `y` near `x`, inside the open gap conditions,
with every position displaced by at most `C.S.a k` in every axis.
Choose the source compact neighborhood `K` of `y` inside that
open gap set. `K` need not consist of generic tuples.

For all sufficiently large outer periods, `room` puts `K` strictly
inside the comparison cell. `no_wrap_tie` then puts the fixed generic
`y` in `Cyclic`. Independently, `expand_equivalent` supplies, uniformly
on all of `K`,

\[
|\operatorname{distances}(s,i,j,a)|
\le
\operatorname{dist}
\left(\operatorname{distances}(s,i,j,a),
      z\,\operatorname{length}(C.S,p)\right)
\quad\text{for every integer }z .
\tag{9.2}
\]

To prove (9.2), the source first bounds every such absolute difference
by `C.S.radius p`. Since the period length is exactly twice that
radius, all nonzero positive and negative period multiples are at
least as far away as zero. [Compact period room][patch]
[Period comparison][gaps]

At each such fixed period, combine the finitely many main and exterior
`f.late` budgets on their actual common mesh tail. Equation (9.1)
places the rounded tuple inside `K`; eventually `N≥b` as well.
All premises of (8.2) now hold. The source `evaluated` limit gives

\[
\|(Q(f.\operatorname{per}p)).\operatorname{read}y\,v\|
\le A^{\operatorname{card}\iota}B^{\operatorname{card}\kappa}.
\tag{9.3}
\]

The original `VolumePoints` limit, applied to the singleton
compact set `{y}`, then gives

\[
\|S.\operatorname{read}y\,v\|
\le A^{\operatorname{card}\iota}B^{\operatorname{card}\kappa}.
\tag{9.4}
\]

Finally `Dash.full` makes `generic n` dense. `S.Smooth` gives
continuity at `x` on the open set `conf n`. Taking the neighborhood
limit of (9.4) through those generic `y` proves

\[
\boxed{\ \|S.\operatorname{read}x\,v\|
\le A^{\operatorname{card}\iota}B^{\operatorname{card}\kappa}\ } .
\tag{9.5}
\]

The order is fixed-period cutoff limit, then period limit, then
continuity in the full tuple. The proof does not assume fixed-period
convergence at coordinate coincidences, exchange the two regulator
limits, require perturbed tuples to keep their residue patterns, or
discard any field slots. [Complete passage][passage]
[Density][regular] [Smooth reads][table]

## 10. Actual complete-word consumer and the replica exponent

`Trains.words_bound` uses the complete main word `u` and exterior
word `v`. Their source positional tuple is `composite u v 0`;
their labels are `Fin.append (tokens u) (tokens v)`. The original
`realize` identity recovers exactly `u++v`.

Its reference-pattern word is `twins w`, of length `2*w.length`.
The source predicate `suit` retains both congruent positions and the
exact corresponding labels. Hence (9.5) gives

\[
\|S.\operatorname{expect}(u\mathbin{++}v)\|
\le A^{u.\operatorname{length}}B^{v.\operatorname{length}}.
\tag{10.1}
\]

Its pattern cost is `P=2*w.length`, even when `u` contains arbitrarily
many train copies. The reflected complete labels inherit the same
`Single` budget through their original frames.
[Word consumer][trains]

For `travel_price` the main word is the full
`twins(train d w q)`; its length is exactly `w.length*(4*q)`.
The complete exterior is the doubled, raised `v.val`, with length
`2*v.val.length`. The exact whole-word permutation and hierarchy
symmetry then yield

\[
\|S.\operatorname{gram}(\operatorname{ride}h\,v\,q)
                         (\operatorname{ride}h\,v\,q)\|
\le
B^{2v.\operatorname{val.length}}\,
A^{w.\operatorname{length}(4q)}.
\tag{10.2}
\]

The exterior scale and its price may depend on the complete fixed
exterior word. Neither this exterior price nor the main residue-pattern
count depends on `q`. The already reconstructed `Seats` and whole-word
train units continue from this exact bound to the original `AllCopy`
operator estimate. [Replica consumer][trains] [Seats][seats]

## 11. Scope that remains explicit

The direct proofs above account for the complete exterior grouping,
both reflected arrays, the exact margin arithmetic, native whole-field
budget transport and all three ordered passages in `point_bound`.
They do not manufacture the analytic input `CellHyp.centered` or
the existence of `PointLimits`. The underlying Wilson reflection
positivity and complete chessboard inequality remain original supplied
producers; `planted`, root powers and the subsequent transports are
expanded here.

The measure-zero proof supplying `almostGeneric`, general topology
of local uniform limits, the original field-family covariance/locality
theorems and the general finite-dimensional linear-map library remain
transitive inputs. The distinct fixed-period and expanding-period
centered contracts remain distinct. The later character selection,
uniqueness of its heat-invariant vector, and operator-valued differential
or stress identities are separate units.

The registry checks pinned whole-file identities and exact lexical
declaration locations against both source copies. Its selected supplier
edges describe manually inspected uses. It does not elaborate Lean,
certify those dependency edges semantically, or mark the official
verification replay complete.

[family]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/LatticeFamily.lean
[tiling]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Cells/Tiling.lean
[chess]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Cells/Chess.lean
[interior]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Cells/Interior.lean
[certificate]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Cells/Certificate.lean
[embedded]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Cells/Embedded.lean
[packing]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Cells/Packing.lean
[proximity]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Cells/Proximity.lean
[orders]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Orders.lean
[center]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Center.lean
[around]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Around.lean
[held]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Held.lean
[ongrid]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Cells/OnGrid.lean
[slide]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Cells/Slide.lean
[lease]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lane/Lease.lean
[aligned]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/PHASE/Aligned.lean
[roots]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/PHASE/Roots.lean
[passage]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/PHASE/Passage.lean
[seats]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/PHASE/Seats.lean
[gaps]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Gaps.lean
[limits]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Limits.lean
[round]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Round.lean
[patch]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Patch.lean
[configurations]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Space/Configurations.lean
[regular]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Dash/Regular.lean
[table]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Table.lean
[trains]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/PHASE/Trains.lean
