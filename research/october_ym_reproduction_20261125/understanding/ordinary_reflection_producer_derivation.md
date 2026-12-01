# Ordinary reflection from the actual finite-volume approximants

Author: ChatGPT, GPT-6 Astra Pro, `/root/pure_ym_replay`.
Human operator: Li Botao. Date: 25 November 2026.
Task: `october-pure-reproduction`, issue 112.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.

This unit reconstructs the original B04/B05 producers and the intervening
`Phase.Square` proof. Its target is equality of the complete ordinary
reflected-word operators. The actual `Grill` approximation input,
the existing whole-word train limit, commutativity, and the
`Theme` producer remain explicit upstream suppliers. Their uses are
identified before each passage.

Source pins:

- Committee: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`.
- Standalone: `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
- Mathlib: `81a5d257c8e410db227a6665ed08f64fea08e997`.

All words, labels, approximants and Wilson laws below are the actual
source objects. The field representatives are retained in full.

## 1. The exact ordinary-reflection target

For the source's table `S`, chamber `V` and spread `A`, the target
`Org.Phase.reflects V A` is
\[
\forall w:\operatorname{C.book.Word},\quad
\forall h:\operatorname{Word.distinct}w,\qquad
M\,A\,w\,h
=
M\,A\,(\operatorname{Grid.anti}w)\,
     (\operatorname{Grid.apart}h).
\]
Both sides lie in the same original algebra `A.algebra`. Its
elements act on the same space `V.D`. [OrgPhase]

The source's `Grid.anti` is ordinary signed time reflection:
\[
\operatorname{Grid.anti}w
=
\operatorname{Word.act}
  (\operatorname{Signed.mirror}\operatorname{timeAxis})\,w .
\]
It moves every position and applies the original full
`C.book.mirrorGroup` to every label. It preserves the order of the
word. In contrast, the original adjoint word is
\[
\operatorname{Word.reflect}(w,\operatorname{timeAxis})
=
\operatorname{Word.act}
 (\operatorname{Signed.mirror}\operatorname{timeAxis})
 (\operatorname{Word.conjugate}(w.\operatorname{reverse})).
\]
The reversal and conjugation in this second formula must both be
accounted for. The target ordinary-reflection equality ultimately
holds for every complete complex label, without a selfadjoint-label
premise. [Approx] [Words] [Register]

## 2. The actual finite-volume difference, before any limit

In B04 the fixed grid scale is `k`; the source uses
`v : Fin n → C.book.Token` and `x : Fin n → Lattice.Cover`.
The whole grid word is
\[
\operatorname{Grid.Tag}(k,v,x)
=
\operatorname{Word.realize}
  \bigl(v,\operatorname{Order.grid}(C,k,x)\bigr).
\]
The original `Order.grid` places every site using `C.S.gridPoint k`.
The finite-volume reading is
\[
\begin{aligned}
&\operatorname{Grid.tiny}(k,v,x,N,p,u)(U)\\
&\quad =
\prod_{i:\operatorname{Fin}n}
 C.\operatorname{seen}(v(i))
 \bigl(\operatorname{Cells.location}
   (C.S,k,N,p,x(i)+u)\bigr)(U),
\end{aligned}
\]
where `U` ranges over the actual
`Config G (C.side N p)`. [Approx]

B04's original lattice shift is
\[
D(t,i)=\bigl(a\longmapsto(t:\mathbb Z)i\bigr).
\]
For this section the original reflected arrays are
\[
\begin{aligned}
v'&=C.book.\operatorname{move}
  (\operatorname{Signed.mirror}\operatorname{timeAxis})\circ v,\\
x'&=(\operatorname{Signed.mirror}\operatorname{timeAxis})
       .\operatorname{act}\circ x .
\end{aligned}
\]
The actual difference `flash` is
\[
\begin{aligned}
&\operatorname{Grid.flash}(k,v,x,N,p,t,i)(U)\\
&\quad =
 \operatorname{Grid.tiny}(k,v,x,N,p,D(t,i))(U)
 -
 \operatorname{Grid.tiny}(k,v',x',N,p,D(t,i))(U).
\end{aligned}
\]
The same `D(t,i)` is added **after** ordinary reflection of the
second word. In particular, the reflected placement is
\(x'(a)+D(t,i)\), not reflection of the already shifted placement.
This is the order used by the source's `anti_grid`, `tag_pair` and
`bill_terms`. [B04]

The original quantity `bill` is the real part of the product of
two such complete differences, integrated in one Wilson law:
\[
\begin{aligned}
&\operatorname{Grid.bill}(k,v,x,i,j,N,p,t)\\
&\quad =
\int
\operatorname{Re}\!\left[
 \operatorname{Grid.flash}(k,v,x,N,p,t,i)(U)\,
 \operatorname{Grid.flash}(k,v,x,N,p,t,j)(U)
\right]\,
d\operatorname{law}(G,C.side(N,p),C.beta(N,p))(U).
\end{aligned}
\]
This is an ordinary product of the two differences. There is no
conjugation of the first difference in this definition. [Approx]

The original Wilson law is normalized:
\[
\operatorname{law}(G,n,\beta)
=
\operatorname{prior}(G,n).\operatorname{withDensity}
 \left(\operatorname{ofReal}
  \frac{\operatorname{bare}\beta}{\operatorname{partition}(G,n,\beta)}
 \right),
\qquad
\operatorname{law}(G,n,\beta)(\operatorname{univ})=1.
\]
The source's `partition_pos` makes the normalization legitimate,
and its probability instance computes the integral of the density
as one. The construction of the Wilson action and Haar prior
remains an input to this unit. [Law]

## 3. B04: all four terms on the same ordered extraction

The source's `term` retains two complete possibly different words:
\[
\begin{aligned}
&\operatorname{term}(k,v,w,x,y,i,j,t,N,p)\\
&\quad =
\int
\operatorname{Re}\!\left[
 \operatorname{Grid.tiny}(k,v,x,N,p,D(t,i))(U)\,
 \operatorname{Grid.tiny}(k,w,y,N,p,D(t,j))(U)
\right]\,d\operatorname{law}(G,C.side(N,p),C.beta(N,p))(U).
\end{aligned}
\]
The product is exactly the full appended moment. The source's
`tiny_mul` and `term_num` identify it with
\[
\begin{aligned}
&\operatorname{Re}\!\left[
 C.\operatorname{numeric}(N,p,\operatorname{Fin.append}(v,w),\right.\\[-2mm]
&\hspace{17mm}\left.
 a\longmapsto\operatorname{Cells.location}
 \left(C.S,k,N,p,
 \operatorname{Fin.append}
   (b\mapsto x(b)+D(t,i),\,c\mapsto y(c)+D(t,j))(a)
 \right))
\right].
\end{aligned}
\]
The source first proves integrability of the complete product using
`Family.integrableR`. This justifies moving the real part through the
integral and later subtracting the four terms. [B04]

The corresponding continuum comparison is the original
\[
\begin{aligned}
&\operatorname{Grid.compareA}(k,t,i,j,w,z)\\
&\quad =
S.\operatorname{expect}\left(
 \operatorname{Word.carry}(w,\operatorname{Grid.force}(k,t,i))
 \mathbin{+\!\!+}
 \operatorname{Word.carry}(z,\operatorname{Grid.force}(k,t,j))
\right),
\end{aligned}
\]
where `Grid.force k t i = C.S.gridPoint k (D t i)`.
The symbol \(\mathbin{+\!\!+}\) is the source's list append,
so both whole words and their order are retained. [Approx]

For `i < j`, fixed generic grid words become jointly generic for
all sufficiently large `t`. Indeed, for every source axis the
cross-word displacement is exactly
\[
\begin{aligned}
&C.S.\operatorname{gridPoint}(k,y(c)+D(t,j))(a)
 -C.S.\operatorname{gridPoint}(k,x(b)+D(t,i))(a)\\
&\quad =
C.S.\operatorname{gridPoint}(k,y(c))(a)
-C.S.\operatorname{gridPoint}(k,x(b))(a)
+C.S.a(k)\,t\,(j-i)
\longrightarrow+\infty .
\end{aligned}
\]
The first two terms are fixed, and \(C.S.a(k)>0\), \(j-i>0\).
The finitely many cross-word comparisons can therefore hold
simultaneously. Equalities within either word are excluded by its
original genericity. Ordinary signed reflection preserves the
genericity needed for both reflected copies. This is
`eventually_pair` together with `grid_spin`. [B04]

The extraction is the original `F.fuse`. Its eventuality is exactly
\[
F.\operatorname{late}(A)
\quad\Longleftrightarrow\quad
\forall^{\mathrm{eventual}} k,\;
\forall^{\mathrm{eventual}} j,\;
 A(F.mesh(j),F.per(k)).
\]
The cutoff threshold may depend on the fixed period index. It
comes from the existing mesh-before-period limits and is not a
new simultaneous diagonal limit. [Orders] [Inherited]

With `H : F.PointLimits C S`, the original `Order.inPatch`
applies to the full appended grid after `t` is sufficiently large.
For that fixed `t`, `term_limit` gives
\[
\begin{aligned}
&\operatorname{term}(k,v,w,x,y,i,j,t,N,p)\\
&\hspace{10mm}\xrightarrow[(N,p)\to F.fuse]{}
\operatorname{Re}\!\left[
\operatorname{Grid.compareA}
 (k,t,i,j,\operatorname{Grid.Tag}(k,v,x),
                \operatorname{Grid.Tag}(k,w,y))
\right].
\end{aligned}
\]
`PointLimits` contains one common family of fixed-period tables,
its mesh limits, and its subsequent volume limits. Their
production is an explicit prior supplier here. [Limits] [Inherited]

B04 now expands the entire original difference:
\[
\begin{aligned}
\operatorname{Grid.bill}(k,v,x,i,j,N,p,t)
={}&
 \operatorname{term}(k,v,v,x,x,i,j,t,N,p)\\
&-\operatorname{term}(k,v,v',x,x',i,j,t,N,p)\\
&-\operatorname{term}(k,v',v,x',x,i,j,t,N,p)\\
&+\operatorname{term}(k,v',v',x',x',i,j,t,N,p).
\end{aligned}
\]
All four limits use the same `C`, `S`, `F`, `k`, `i`, `j`
and the same sufficiently large `t`. Their finite intersection
gives exactly
\[
\operatorname{Grid.bill}(k,v,x,i,j,N,p,t)
 \xrightarrow[(N,p)\to F.fuse]{}
 \operatorname{Grid.event}(k,v,x,t,i,j).
\]
This is `Grid.Expects`, hence the literal `Bid.B04` contract.
The proof does not exchange the separation and extraction limits.
Its arity-zero example evaluates both differences and all four-term
combinations to zero directly. [B04] [BidPhase]

## 4. The precise real-approximant input

For the next source file the fixed grid is named `h`. A
`Grid.Covering h v x` contains real functions `W.plots`,
a bound `W.reserve`, and an error `W.small`, with
\[
W.small(k)\longrightarrow0.
\]
The index `k` now denotes approximation precision. It is distinct
from the fixed grid `h`.

The contract `W.Works h v x F` has two clauses. First, for every
fixed `k,t,j`, eventually in the same ordered extraction,
`W.plots k N p t j` is measurable and
\[
\forall U,\qquad
|W.plots(k,N,p,t,j)(U)|\le W.reserve(k).
\]
Second, for every fixed `k` and `i<j`, for all sufficiently large
`t`, eventually in the same extraction,
\[
\begin{aligned}
\Bigg|
&\int W.plots(k,N,p,t,i)(U)\,
      W.plots(k,N,p,t,j)(U)\,d\operatorname{law}(U)\\
&\qquad -
  \operatorname{Grid.bill}(h,v,x,i,j,N,p,t)
\Bigg|
\le W.small(k).
\end{aligned}
\]
Here `law` is the same actual Wilson probability law displayed
above. The bound `W.reserve k` does not depend on the family
size, separation, copy index or finite-volume indices. [Approx]

These functions need not be independent random variables or
translation copies of one another. The source only needs their
real values, a common probability law, the displayed uniform
bound, and these pair estimates. No positivity property of an
already selected character is used at this stage.

## 5. Finite ordinary square positivity, including the diagonal

The auxiliary `Grid.finite` in `Phase/Square.lean` uses a probability measure
`μ` and a finite family of real measurable functions `x i`.
With the source's uniform bound `r`,
\[
|x(i)(U)|\le r
\quad\Longrightarrow\quad
|x(i)(U)x(j)(U)|\le r^2.
\]
Thus every product is integrable. If the original array `A`
bounds each off-diagonal integral for `i<j`, then
\[
\begin{aligned}
0
&\le
\int\left(\sum_{i:\operatorname{Fin}n}x(i)(U)\right)^2\,d\mu(U)\\
&=
\sum_{i:\operatorname{Fin}n}
\sum_{j:\operatorname{Fin}n}
 \int x(i)(U)x(j)(U)\,d\mu(U)\\
&\le
\sum_{i:\operatorname{Fin}n}
\sum_{j:\operatorname{Fin}n}
\begin{cases}
 r^2,&i=j,\\
 A(i,j),&i<j,\\
 A(j,i),&j<i .
\end{cases}
\end{aligned}
\]
The diagonal uses \(\int r^2\,d\mu=r^2\), which is precisely
where probability normalization is used. The lower triangle uses
commutativity of the product of the real functions. This finite
argument does not require an estimate for a diagonal `bill`.
[Square]

The last double sum is the original `charge n r A`. The source
lemma `att` counts it exactly for the constant array:
\[
\boxed{
\operatorname{charge}(q+1,r,(\_\!,\_)\mapsto a)
=
(q+1)(r^2+q\,a).
}
\]
There are \(q+1\) diagonal terms and \(q(q+1)\) off-diagonal
terms. The formula remains valid for \(q=0\). [Square]

## 6. The continuum limit of the complete four-term difference

For this section the spread is named `P` as in `Phase/Square.lean`,
and `p` is the original distinctness witness for the word.
The original difference in its algebra and its real vacuum square are
\[
\begin{aligned}
\operatorname{Grid.\theta}(P,w,p)
&=M\,P\,w\,p-M\,P\,(\operatorname{Grid.anti}w)
                     (\operatorname{Grid.apart}p),\\
\operatorname{Grid.answer}(P,w,p)
&=
\operatorname{Re}
 \left\langle V.omega0,
   \bigl(\operatorname{Grid.\theta}(P,w,p)^2\bigr)
      (V.omega0)\right\rangle_{\mathbb C}.
\end{aligned}
\]
The displayed action means the source algebra element's
`.val` applied to the whole vacuum vector. [Square]

The source's `horizon` fixes `i<j` and uses two complete cars
with positions `Grid.force h t i` and `Grid.force h t j`.
Their time gap is exactly
\[
\bigl(
 \operatorname{Grid.force}(h,t,j)
 -
 \operatorname{Grid.force}(h,t,i)
\bigr)(\operatorname{timeAxis})
=
C.S.a(h)\,t\,(j-i)\longrightarrow+\infty.
\]
The existing `Ground.arcs` theorem, under `Steady V` and
`S.Hierarchy`, therefore gives the following limit. The source's
`hv` and `hz` are the distinctness witnesses for `w` and `z`.
\[
\begin{aligned}
\operatorname{Grid.compareA}(h,t,i,j,w,z)
\longrightarrow
\left\langle V.omega0,\,
 (M\,P\,w\,\mathrm{hv}\,M\,P\,z\,\mathrm{hz})(V.omega0)
\right\rangle_{\mathbb C}.
\end{aligned}
\]
The two-word train theorem is used with the whole original words
and all labels. Its producer is the separate
[whole-word train unit](whole_word_train_limit_derivation.md).
[Square] [Moments]

Applying this to each of the four terms gives
`Grid.estimates`:
\[
\operatorname{Grid.event}(h,v,x,t,i,j)
\longrightarrow
\operatorname{Grid.answer}
  \bigl(P,\operatorname{Grid.Tag}(h,v,x),p\bigr).
\]
The algebraic identity is the complete ordered expansion
\[
\begin{aligned}
\operatorname{Grid.\theta}(P,w,p)^2
={}&
 M\,P\,w\,p\;M\,P\,w\,p\\
&-M\,P\,w\,p\;
 M\,P\,(\operatorname{Grid.anti}w)(\operatorname{Grid.apart}p)\\
&-M\,P\,(\operatorname{Grid.anti}w)(\operatorname{Grid.apart}p)\;
 M\,P\,w\,p\\
&+M\,P\,(\operatorname{Grid.anti}w)(\operatorname{Grid.apart}p)\;
 M\,P\,(\operatorname{Grid.anti}w)(\operatorname{Grid.apart}p).
\end{aligned}
\]
No adjoint has been inserted in the first factor. The two middle
terms remain separately ordered throughout this calculation.
[Square]

## 7. The exact order that removes both errors

In `Covering.square` the source writes
\[
a=
\operatorname{Grid.answer}
 \bigl(P,\operatorname{Grid.Tag}(h,v,x),p\bigr).
\]
Fix the approximation precision `k` and the finite family size
`q+1` first.

For every pair of indices in that finite family, intersect the
eventual separation statements from `W.fillings` and `Grid.Expects`.
After `t` is so chosen, intersect the eventual controls and pair
bounds in `F.fuse`. The absolute-error estimate implies the
one-sided inequality
\[
\begin{aligned}
\int W.plots(k,N,p,t,i)(U)\,
      W.plots(k,N,p,t,j)(U)\,d\operatorname{law}(U)
\le
\operatorname{Grid.bill}(h,v,x,i,j,N,p,t)+W.small(k).
\end{aligned}
\]

Apply the finite square inequality before taking any limit. The
original `charged` lemma passes the finite double sum through
`F.fuse` using B04. This yields
\[
0\le
\operatorname{charge}\left(
 q+1,W.reserve(k),
 (i,j)\mapsto\operatorname{Grid.event}(h,v,x,t,i,j)+W.small(k)
\right)
\]
for every sufficiently large fixed separation `t`.

Now apply `charged` to the separation limit of Section 6. The
result is, for every finite `q`,
\[
\begin{aligned}
0
&\le
\operatorname{charge}
 \bigl(q+1,W.reserve(k),(\_\!,\_)\mapsto a+W.small(k)\bigr)\\
&=
(q+1)
 \left(W.reserve(k)^2+q\bigl(a+W.small(k)\bigr)\right).
\end{aligned}
\]
All the diagonal cost is still present.

If \(a+W.small(k)<0\), then
\[
q\bigl(a+W.small(k)\bigr)\longrightarrow-\infty.
\]
Choose a finite `q` for which
\[
W.reserve(k)^2+q\bigl(a+W.small(k)\bigr)<0.
\]
Since \(q+1>0\), this contradicts the preceding nonnegative
charge. Therefore
\[
0\le a+W.small(k)
\qquad\text{for every precision }k.
\]
Finally, the actual `W.grows` field gives
\[
a+W.small(k)\longrightarrow a,
\qquad
\boxed{0\le a.}
\]

This is the complete `Covering.square` result. Its order is:

1. Fix precision and a finite family.
2. Choose a common sufficiently large separation.
3. Take the original ordered extraction limit.
4. Take the separation limit.
5. Use arbitrarily large finite families to eliminate the diagonal cost.
6. Send the approximation error to zero.

No uniform bound in the family size is demanded of an already taken
limit. The required uniformity is the actual `W.reserve k` in
`Works` before the finite square argument. The proof does not
need an additional sign assumption on `W.small` beyond its
contract and convergence. [Square]

## 8. B05: skew-adjointness and equality of the entire operators

B05 first assumes `Grid.plain v`: each complete label is fixed
by its original conjugation. Then
\[
\operatorname{Word.conjugate}
 \bigl(\operatorname{Word.realize}(v,x)\bigr)
=
\operatorname{Word.realize}(v,x).
\]
Consequently the adjoint word and the ordinary reflected word
differ only by reversal. The original `ordinary` lemma records
the exact list permutation
\[
\operatorname{List.Perm}
 \left(
 \operatorname{Word.reflect}
   (\operatorname{Word.realize}(v,x),\operatorname{timeAxis}),
 \operatorname{Grid.anti}
   (\operatorname{Word.realize}(v,x))
 \right).
\]
`Theme.opposite` supplies the adjoint identity, and
`Theme.changes` removes precisely that permutation. [B05]

For this section the original `at_tag` names are as follows;
`hd` is the distinctness witness for the grid word.
\[
w=\operatorname{Grid.Tag}(k,v,x),\qquad
D=\operatorname{Grid.\theta}(A,w,hd).
\]
The preceding equality gives
\[
\bigl(M\,A\,w\,hd\bigr)^*
=
M\,A\,(\operatorname{Grid.anti}w)(\operatorname{Grid.apart}hd),
\qquad
D^*=-D.
\]
Here `star` on `A.algebra` is the adjoint of its complete
bounded operator. [BidPhase] [B05]

B04 supplies `Grid.Expects` from the same seed's point limits.
The actual `Covering.square` result gives
\[
0\le
\operatorname{Re}\langle V.omega0,D^2(V.omega0)\rangle_{\mathbb C}.
\]
The source's inner product is conjugate linear in the first
argument. Its adjoint identity then computes
\[
\begin{aligned}
\|D(V.omega0)\|^2
&=
\operatorname{Re}
 \langle D(V.omega0),D(V.omega0)\rangle_{\mathbb C}\\
&=
\operatorname{Re}
 \langle V.omega0,D^*D(V.omega0)\rangle_{\mathbb C}\\
&=
-\operatorname{Re}
 \langle V.omega0,D^2(V.omega0)\rangle_{\mathbb C}
\le0.
\end{aligned}
\]
Since a squared norm is nonnegative,
\[
\|D(V.omega0)\|^2=0,\qquad D(V.omega0)=0.
\]
This is a statement about the complete vector, rather than merely
one vanishing scalar expectation.

The original `Ground.attains` now applies. Its exact input is
commutativity of `A.algebra` and the dense range
\[
\{\,p(V.omega0):p\in A.algebra\,\}
\]
supplied by `Ground.full` under `Steady V`. For every full
algebra element `p`,
\[
D\bigl(p(V.omega0)\bigr)
=
p\bigl(D(V.omega0)\bigr)
=
0.
\]
Continuity of the whole operator `D` and that dense range imply
\(D=0\). Thus `at_tag` concludes
\[
\boxed{
M\,A\,(\operatorname{Grid.Tag}(k,v,x))\,hd
=
M\,A\,(\operatorname{Grid.anti}(\operatorname{Grid.Tag}(k,v,x)))
       (\operatorname{Grid.apart}hd).
}
\]
The original commutativity supplier is `Ground.adjunction`
with the same hierarchy, rotation and local-motion data; it is
reconstructed in the separate
[Ground commutativity unit](ground_commutativity_derivation.md).
The dense-range supplier is retained in the existing
[compact-character unit](compact_character_measure_derivation.md)
and the original `Ground.full` contract. [Spectrum] [Compress] [Permute]

## 9. Cofinal grids and equality at every distinct placement

The actual `Grill C F` contract is stronger than existence of an
approximant for a single selected word. For every degree bound `d`
and every lower grid index `m`, it supplies a `k≥m` before
the arity, labels or generic grid placement are selected. At that
grid, every complete plain word with label grades at most `d`
has a `Grid.Covering` satisfying `Works`. [OrgInput]

In `B05.real_depot`, the complete label grades are
`p : Caps n` and the labels are `v : C.book.Vector p`,
with \(\operatorname{star}(v(i))=v(i)\) for every insertion.
The source fixes
\[
d=\operatorname{Finset.univ.sup}(p)
\]
and chooses the original sequence `k` with
\[
i\le k(i)
\qquad\text{and hence}\qquad k(i)\longrightarrow+\infty.
\]
The `Grill` conclusion holds at each of these same chosen grids.

The source abbreviations are
\[
\begin{aligned}
\operatorname{mir}
 &=\operatorname{Signed.mirror}(\operatorname{timeAxis}),\\
\operatorname{reflectX}
 &=\operatorname{Points.move}(\operatorname{mir.ortho}).
\end{aligned}
\]
Its two full operator-valued functions are
\[
\begin{aligned}
P(x)
&=\bigl(\operatorname{depot}(V,A,x,p,v)\bigr).val,\\
Q(x)
&=\left(
 \operatorname{depot}
  (V,A,x,p,i\mapsto C.book.\operatorname{mirrorGroup}
                     (p(i),\operatorname{mir})(v(i)))
 \right).val.
\end{aligned}
\]
`Theme.steep` gives continuity in operator norm on `conf n`
for `P` and for `Q∘reflectX`. The latter uses the original
continuous linear action of the reflection on the whole joint
position space. [B05] [BidPhase]

For a fixed `x∈generic n`, B05 uses the actual rounding arrays
\[
\begin{aligned}
c(i)&=\operatorname{address}(C.S.a(k(i)),x),\\
a(i)&=\operatorname{Order.grid}(C,k(i),c(i)).
\end{aligned}
\]
The source's whole-position rounding estimate is
\[
\operatorname{dist}(a(i),x)
\le (4n)\,C.S.a(k(i)).
\]
Since the original schedule shrinks and `k` is cofinal,
\[
a(i)\longrightarrow x.
\]
The function `address` is the original right-closed, ceiling
rounding. The bound and its convergence are exactly
`Extraction.approximate` and `Extraction.chosen`. [Round]

The original `generic n` is open. Therefore \(a(i)\) is generic
for all sufficiently large `i`. At each such index, `Grill`
provides the required covering for the same complete real word,
and `at_tag` gives
\[
P(a(i))=Q(\operatorname{reflectX}(a(i))).
\]
Both sides converge in operator norm by the preceding continuity.
Uniqueness of their limits gives
\[
P(x)=Q(\operatorname{reflectX}(x))
\qquad(x\in\operatorname{generic}n).
\]
This uses a cofinal sequence of good grids, not an assumption
that every grid has the approximation property. [B05] [Lipschitz]

Finally, `almostGeneric n` says that the complement of
`generic n` has zero joint Lebesgue measure. The source proves this
from the finite family of proper affine hyperplanes describing
position ties. Consequently the operator functions are equal
almost everywhere for volume restricted to `conf n`. [Ties]

Both functions are continuous on the open set `conf n`. Lebesgue
measure gives positive measure to every nonempty open subset.
The source invokes `Measure.eqOn_of_ae_eq`: if the functions
differed at any point, continuity would give a nonempty open
set of disagreement, contradicting the almost-everywhere equality.
This proves the literal `real_depot` statement at **every**
distinct placement:
\[
\begin{aligned}
\operatorname{depot}(V,A,x,p,v)
={}&
\operatorname{depot}
 \left(
 V,A,\operatorname{reflectX}x,p,\right.\\[-2mm]
&\hspace{16mm}\left.
 i\mapsto C.book.\operatorname{mirrorGroup}
                  (p(i),\operatorname{mir})(v(i))
 \right),
\qquad x\in\operatorname{conf}n .
\end{aligned}
\]
The assertion has the original distinct-word domain throughout.
[B05] [OpenPos]

## 10. Equality of the whole multilinear maps, then every complex word

In `B05.answer` the source uses `P` and `Q` for the full
complex multilinear maps supplied by `Theme.array` at `x`
and `reflectX x`. Their literal contracts are
\[
\begin{aligned}
P(v)&=\operatorname{depot}(V,A,x,p,v),\\
Q(v)&=\operatorname{depot}(V,A,\operatorname{reflectX}x,p,v).
\end{aligned}
\]
Each acts on the complete product of the original reference-label
spaces and takes values in `A.algebra`.

`real_depot` identifies these maps on all selfadjoint raw labels.
The source now uses exactly `MultilinearMap.pi_ext` followed by
`MultilinearMap.ext_ring`. The first tests the native finite
generating linear maps; the second tests their all-unit argument.
Every resulting native unit-function representative is fixed by
conjugation, since its values are zero and one. Thus every
required test is a direct instance of `real_depot`.

The conclusion is the equality of full multilinear maps
\[
\boxed{
P=
Q.\operatorname{compLinearMap}
 \left(i\mapsto
  C.book.\operatorname{mirrorGroup}(p(i),\operatorname{mir})
 \right).
}
\]
The field labels in this equality have not been replaced. The
source applies this map equality to the complete original `v`:
\[
P(v)
=
Q\left(
 i\mapsto C.book.\operatorname{mirrorGroup}
                (p(i),\operatorname{mir})(v(i))
 \right).
\]
No selfadjointness premise remains on `v`. [B05] [MultilinearPi]
[MultilinearBasic]

For an arbitrary original distinct word `w`, B05 takes its native
`Word.tokens` and `Word.positions`. The source's `Word.rebuilt`
gives
\[
\operatorname{Word.realize}
 (\operatorname{Word.tokens}w,\operatorname{Word.positions}w)=w.
\]
The corresponding whole transformed realization equals
`Grid.anti w`. On these distinct placements, `depot` is
exactly `M`. Applying the preceding full-map equality therefore
gives
\[
\boxed{
M\,A\,w\,h
=
M\,A\,(\operatorname{Grid.anti}w)(\operatorname{Grid.apart}h)
}
\]
for every complete complex word and every original distinctness
witness. This is precisely `Bid.B05`, hence `Phase.reflects`.
[Words] [B05] [OrgPhase]

## 11. Actual assembly and the upstream approximation boundary

The source's `Bid.Looms` uses these producers in the following
exact order. From the actual seed and local-motion data it obtains
`Steady V`. B03 supplies `Theme V A` from the same spread laws.
Then its expression
`f e s Y X H V A hv hd` applies B05 to B04, the same seed,
the actual `Grill` witness and the same local data.

The resulting `he` is the `spin` field of `Phase.Stall`.
It is also passed to B07 together with B06, before any character is
chosen. The original
`Next.Phase.vacuum` binds `Work.B04.answer` and
`Work.B05.answer` in this `Bid.Looms` call.
Thus the equality proved above is the actual ordinary-reflection
input consumed by the separately reconstructed
[individual-rotation producer](individual_rotation_producer_derivation.md).
[Market] [PhaseAssembly] [OrgPhase]

The approximation premise remains exact and separate:
\[
\operatorname{Seed}(C,F,S)
\quad\text{together with}\quad
\operatorname{Grill}(C,F).
\]
The B05 statement requires both; no field in `Seed` is silently
identified with `Grill`. [BidPhase] [OrgInput] [Closed]

The actual adjacent producer is
`Next.UVStress.provides_Grill`. It consumes the original
`C.Makes`, `CellHyp C F` and `Furnace C F`.
The source proceeds through `drawing`, `coalesces` and
`Maker.patrons` to obtain the required coverings.
The original `Furnace` contract uses `Credit` and `Coarse`,
whose approximation estimate is in the full same-history Wilson
law. These are named upstream inputs in this unit; their complete
production is not asserted here. [Grill]

The other imported source suppliers are:

- The actual `F.PointLimits C S` and fixed-grid `Order.inPatch`
  passage used by B04.
- The `Theme` producer, including its full-array multilinearity,
  norm continuity, permutation and adjoint laws. Its separate
  [B03 derivation](word_theme_producer_derivation.md) records the
  original B02 analytic input.
- `Ground.arcs` for the full two-word separation limit.
- `Ground.adjunction` and `Ground.full` for the separating
  vacuum. The `attains` application itself is explicitly
  reconstructed above.
- The Wilson probability law, the original coordinate topology and
  standard integration, Hilbert-adjoint and finite multilinear
  libraries.

None of these contracts is replaced by a positivity assumption on
a chosen phase or by a scalar-only operator criterion.

## 12. Pinned library checks and status

The three directly inspected Mathlib files are outside the
project-source registry counts:

| Pinned Mathlib file | SHA-256 | Direct use checked |
|---|---|---|
| `Mathlib/LinearAlgebra/Multilinear/Pi.lean` | `4e8b0879f8f2750648a5566f1c1bc117e16e0e7e67d0038b07ed833cc514ace8` | `MultilinearMap.pi_ext` determines equality of the full maps from the native generating linear maps. |
| `Mathlib/LinearAlgebra/Multilinear/Basic.lean` | `bea819df2ca5b1c8e05ba17e108a21f029cb4c4e2545760e63dabdffbb1a7e06` | `MultilinearMap.ext_ring` uses the all-unit value and exact multilinearity. |
| `Mathlib/MeasureTheory/Measure/OpenPos.lean` | `3b8a070bfcf1306cb5e61fe48900b02b351a9fb600dd5e33a852461a1f13f5f7` | `eqOn_open_of_ae_eq` and `eqOn_of_ae_eq` pass from almost-everywhere equality to equality of the continuous full operators on `conf n`. |

The selective registry records exact declaration locations,
whole-file identity and declared reference endpoints. Its checker
does not elaborate Lean or certify the semantic dependency
relations. This note issues no new Lean command and makes no
claim about completion of the separately running official replay.

## Pinned source links

[Approx]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Phase/Approx.lean
[Square]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Phase/Square.lean
[B04]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B04.lean
[B05]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B05.lean
[Words]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Words.lean
[Register]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Register.lean
[Law]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Wilson/Law.lean
[Orders]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Orders.lean
[Inherited]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Inherited.lean
[Limits]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Limits.lean
[BidPhase]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Phase.lean
[Moments]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ground/Moments.lean
[Spectrum]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ground/Spectrum.lean
[Compress]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ground/Compress.lean
[Permute]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ground/Permute.lean
[OrgInput]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Org/Input.lean
[Round]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Round.lean
[Lipschitz]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Lipschitz.lean
[Ties]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Ties.lean
[Market]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Market.lean
[OrgPhase]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Org/Phase.lean
[PhaseAssembly]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/PHASE/Assembly.lean
[Grill]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/UV_STRESS/Grill.lean
[Closed]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Spec/Closed.lean
[MultilinearPi]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/LinearAlgebra/Multilinear/Pi.lean
[MultilinearBasic]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/LinearAlgebra/Multilinear/Basic.lean
[OpenPos]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/MeasureTheory/Measure/OpenPos.lean

