# Producing every character table's hierarchy

Status: bounded reconstruction of the immediate `Work.B07` table producer
and the actual `B08`, `B10` and `B11` proofs used by `Bid.Market.Looms`.
The original whole-word `Theme`, unselected slab bounds, B06 rotation
identity, B09 differential identities and atom construction retain
their separate producers.

Committee source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028`. Standalone comparison:
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

Author: ChatGPT, GPT-6 Astra Pro, `/root/pure_ym_replay`.
Human operator: Li Botao. Task: `october-pure-reproduction`, issue 112.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.

## 1. The exact assembly obligation

The source `S : Table C.book` is the unselected table;
`V : Chamber S timeAxis` is its existing chamber,
`A : Spread V` is its complete slab family, and
`P : Spread.Resolution A` is the existing compact character resolution.
Its `P.character i` is a unital complex star-algebra homomorphism on the
actual closed algebra `A.algebra`. The source `X : Spec.Algebra S`
contains the original derivative plan, rotations and stress tensor.
[Resolution][mixture] [Algebra][closed]

`Garland V A P p X` already records complete-word reception, basic
symmetry and unit laws, signed covariance and reality, translations,
respect for the original null relations, continuous rotation covariance,
and smoothness of each table `p i`. It does not contain reflection
positivity or the all-order norm bound. The actual hierarchy has exactly
these seven fields:

| `Table.Hierarchy` field | Actual producer in `Market.Looms` |
| --- | --- |
| `laws : Basic` | `B07.state_basic` through `Garland.basics` |
| `spin : RealSpin` | `B07.state_spin` through `Garland.HOnly` |
| `translations : Homogeneous` | `B07.state_translation` |
| `positive : RP` | `B08.timeGram` and `allGram` |
| `onTests : RPSmear` | `B08.smear` |
| `smooth : Smooth` | `B07.state_smooth` |
| `order : Capped` | `B11.phase_cap/answer`, B09 derivatives, then `B10.answer` |

`Market.Looms` first obtains the Garland from B07. It then obtains
B08's two positivity properties, B09's original derivative identities
and B11's zeroth-order cap, and passes them to B10. Only after those
steps does it assemble `Scripts.loci i : (p i).Hierarchy`.
[Exact bid contracts][phase] [Actual assembly][market]
[Hierarchy][words] [Scripts][orgphase]

All conclusions in this unit apply to **every** `i : P.X`.
The probability measure and later almost-everywhere heat selection are
not used to restrict this family.

## 2. B07 evaluates one complete multilinear word in one character

The original `depot V A x d v` is the whole
`Ground.M A (realize (fun j => ⟨d j,v j⟩) x)` when `x∈conf n`,
and zero otherwise. Here `conf n` means all full positions are pairwise
distinct. `Theme.array` supplies an actual complex multilinear map in
all complete raw labels, with this depot as its value.
[Theme and depot][phase]

B07's `state` composes that whole multilinear map with the character.
Its exact readback is

\[
\begin{aligned}
(\operatorname{state}P\,h\,i).\operatorname{value}d\,x\,v
&=P.\operatorname{character}i
       (\operatorname{depot}V\,A\,x\,d\,v),\\
(\operatorname{state}P\,h\,i).\operatorname{read}x\,v
&=P.\operatorname{character}i
       \bigl(M\,A(\operatorname{realize}v\,x)\bigr)
       \qquad(x\in\operatorname{conf}n),\\
(\operatorname{state}P\,h\,i).\operatorname{expect}w
&=P.\operatorname{character}i(M\,A\,w)
       \qquad(\operatorname{distinct}w).
\end{aligned}
\tag{2.1}
\]

The proof witnesses of `distinct` in `M` are those supplied in the
source. Every field occurrence and every position remain in the
`realize` word. Off `conf` the depot and hence its character value
are zero. [B07 state and readbacks][b07]

`Ground.overline` identifies this same `M A w` with every valid
translated slab slot of the complete word. Thus `state_receives` gives

\[
(\operatorname{state}P\,h\,i).\operatorname{expect}w
=
P.\operatorname{character}i
 \bigl(A.\operatorname{slot}
          (\operatorname{carry}w\,s)\,d\,\mathrm{hs}\bigr)
\tag{2.2}
\]

for every valid shift `s` and slab width `d`, with the source
`hs : Slab timeAxis d (carry w s)`.
This is exactly `P.receives`. [Whole-word reception][mixture]
[Shift-independent readback][compress]

The remaining algebraic Garland fields are immediate uses of the
corresponding complete `Theme` identities:

- `changes` gives permutation symmetry on distinct tuples.
- `vacant` and character preservation of `1` give the empty-word value
  `1`.
- `unital` removes the inserted original unit token.
- `offsets` gives homogeneous translation of every position.
- `pins` says that the original field relations hold with every
  exterior word. For a raw label in `S.null d`, replace that one label
  by zero using the original `S` relation; multilinearity makes the
  complete read zero. The original null criterion therefore gives
  `S.null d ≤ (state P h i).null d` at every grade.

The last property is the source `respects` relation. It does not
supply the reverse inclusion. These steps use the original
representative and null-space interfaces already present in the
construction. [B07 basic, translation and relation proofs][b07]
[Null criterion][null] [Respect contract][lift]

For continuous rotations, B07 consumes B06's actual whole-word equality

\[
M\,A\,w=M\,A(\operatorname{Ground.rotate}w\,X.\operatorname{turns}K).
\tag{2.3}
\]

The source `Ground.rotate` changes all positions and all original
`S` field labels by the specified rotation. `state_turns` identifies
the rotated realization and applies the character to (2.3).

For a signed rotation, `Locals.spots.signed` identifies that original
field-label action with the register's signed action. The `respects`
property and `at_project` identify the corresponding raw-label reads.
For reality, let `w` and `w'` be B07's complete realized words with
original labels and conjugated original labels. The source
`Phase.reflects`, its exact word permutation, and `Theme.opposite` give

\[
\begin{aligned}
P.\operatorname{character}i(M\,A\,w')
&=P.\operatorname{character}i
      (M\,A(\operatorname{Grid.anti}w'))\\
&=P.\operatorname{character}i
      (M\,A(\operatorname{reflect}w\,\operatorname{timeAxis}))\\
&=P.\operatorname{character}i\bigl(\operatorname{star}(M\,A\,w)\bigr)\\
&=\operatorname{star}
       \bigl(P.\operatorname{character}i(M\,A\,w)\bigr).
\end{aligned}
\tag{2.4}
\]

The middle word relation includes the original reversal and complete
reflected tokens. This produces `RealSpin`. B06's producer and the
ordinary reflected-word identity `Phase.reflects` remain explicit
inputs to this unit. [B07 rotation and reality][b07]
[Rotation law][stress] [Local inputs][closed]

## 3. Smoothness is supplied before positivity and caps

`Theme.steep` gives smoothness in the **full operator norm** of the
original depot values on `conf n`. B07 turns it into scalar
smoothness without assuming that any receiving table already has
`Hierarchy`.

The source proof uses its original
`W=A.algebra.toSubalgebra.toSubmodule` inside
`V.VacuumOp = V.D →L[ℂ] V.D` and the functional

\[
c:W\longrightarrow_{\mathbb C}^{\,L}\mathbb C,\qquad
c(z)=P.\operatorname{character}i(z).
\tag{3.1}
\]

Continuity is `P.Out.values i`. The original Hahn–Banach theorem
provides the source `g` on the whole ambient operator space with

\[
g(z.\operatorname{val})=c(z)\quad(z\in W),
\qquad \|g\|=\|c\|.
\tag{3.2}
\]

After restricting `g` to real scalars, the continuous linear chain
rule applies to `Theme.steep`. Using (2.1) and (3.2) gives

\[
x\longmapsto
(\operatorname{state}P\,h\,i).\operatorname{value}d\,x\,v
\quad\text{is }\operatorname{ContDiffOn}_{\mathbb R}^{\infty}
\text{ on }\operatorname{conf}n .
\tag{3.3}
\]

The extension is used only for continuous linear composition.
No product or positivity property is asserted for `g` outside its
original domain. B07 supplies this smoothness for every arity and
every fixed complete raw label tuple. [B07 smoothness][b07]
[Original Hahn–Banach statement and proof][hahnbanach]

## 4. B08 transfers positivity through the closed algebra's spectrum

B08's `char_nonneg` is a precise closed-algebra statement.
Its source `B` is a closed complex star subalgebra of bounded
operators on a complete complex Hilbert space, `φ` is a character
of `B`, and `x : B` has positive ambient operator `x.val`.

Here `spectrum ℂ x` has its usual algebraic meaning: the complex
numbers for which the scalar identity minus `x` is not invertible
in the stated algebra. The source uses

\[
\varphi(x)\in\operatorname{spectrum}_{\mathbb C,B}(x)
=
\operatorname{spectrum}_{\mathbb C,\mathrm{ambient}}(x.\operatorname{val})
\subseteq\{z\in\mathbb C:0\le z\}.
\tag{4.1}
\]

The first membership is `AlgHom.apply_mem_spectrum`.
The equality is spectral permanence for the **closed** star
subalgebra. The last inclusion is the nonnegative spectrum of the
positive Hilbert operator. Thus

\[
0\le\varphi(x).
\tag{4.2}
\]

The complex order in (4.1)–(4.2) includes both zero imaginary part
and nonnegative real part. [B08 positivity lemma][b08]
[Spectral permanence][cstarspectrum] [Character spectrum][spectrum]
[Operator positivity][positive] [Positive spectrum][starorder]

The library's spectral-permanence proof transfers invertibility
between the closed star subalgebra and the ambient algebra. Its
norm-contractivity theorem, used later by B11, is a separate result:
it compares spectra for self-adjoint elements, then applies the
C-star norm identity to `star x*x`. The immediate library statements
and their direct proofs have been read; the general spectral and
functional-calculus library remains an input.

## 5. The complete time-axis Gram matrix

In `timeGram`, B08's `w(i)` are arbitrary complete positive-time
words, `c(i)` are arbitrary complex coefficients, and its source
`v(i)=⟨w(i),p(i)⟩` are the corresponding `Future` values.
The source maps are

\[
U(i)=\operatorname{Ground.X}(A,v(i)):
V.D\longrightarrow_{\mathbb C}^{\,L}V.H,
\tag{5.1}
\]

and `b(i,j) : A.algebra` is `M A` of the complete reflected word
`reflect(w(i),timeAxis)++w(j)`.
The already supplied `Ground.slim` identity is

\[
b(i,j).\operatorname{val}=U(i)^{*}\circ U(j).
\tag{5.2}
\]

Both full words, with all raw labels, occur in this identity.
[Full Gram factorization][compress]

Using B08's own `y` and `F`, the complete quadratic sum is

\[
\begin{aligned}
y&=\sum_{i:\operatorname{Fin}m}\sum_{j:\operatorname{Fin}m}
      \bigl(\operatorname{star}(c(i))c(j)\bigr)\,\boldsymbol{\cdot}\,
      b(i,j)
      \quad\in A.\operatorname{algebra},\\
F&=\sum_{i:\operatorname{Fin}m}c(i)\,\boldsymbol{\cdot}\,U(i)
      :V.D\longrightarrow_{\mathbb C}^{\,L}V.H,\\
y.\operatorname{val}
&=\left(\sum_i c(i)U(i)\right)^{*}
       \circ\left(\sum_j c(j)U(j)\right)
 =F^{*}\circ F .
\end{aligned}
\tag{5.3}
\]

The symbol `·` here is the original complex scalar action on the
operator space. Formula (5.3) uses conjugate linearity of the adjoint
and both finite distributive sums. For every vector in `V.D`, its
quadratic value is the squared norm of its image under `F`; hence
`y.val` is positive.

The map `F` has codomain `V.H` and need not be an element of
`A.algebra`. The proof applies (4.2) to the actual algebra element
`y`. It never applies the character to `F`.

The reception identity `Retain.pops` identifies each whole word:
`P.character α (b(i,j)) = T.gram timeAxis (w(i)) (w(j))`.
Character linearity therefore yields

\[
\begin{aligned}
0&\le P.\operatorname{character}\alpha(y)\\
&=\sum_i\sum_j
 \operatorname{star}(c(i))c(j)\,
 T.\operatorname{gram}\operatorname{timeAxis}(w(i))(w(j)).
\end{aligned}
\tag{5.4}
\]

This holds for every character, every finite family and every complex
coefficient tuple, including the empty family. It is independent of
the representing measure. [Time-axis proof][b08]
[Reception of whole words][detect]

## 6. Every geometric axis retains the full reflected word

For the source `a : Axis`, `allGram` chooses the original signed
rotation whose permutation swaps `a` and `timeAxis` and whose
flip function is everywhere false. Its full word action transforms
both positions and complete labels. The direct list proofs establish

\[
\operatorname{reflect}(\operatorname{act}s\,w)(s.\operatorname{perm}a)
=
\operatorname{act}s(\operatorname{reflect}w\,a).
\tag{6.1}
\]

They retain reversal and conjugation. Positive `a`-words become
positive-time words because this signed map has no flip on `a`.
The table's `RealSpin` law applies to the complete distinct union
of the reflected first word and the second word, giving

\[
T.\operatorname{gram}\operatorname{timeAxis}
   (\operatorname{act}s\,w(i))(\operatorname{act}s\,w(j))
=
T.\operatorname{gram}a(w(i))(w(j)).
\tag{6.2}
\]

Applying (5.4) to these transformed complete words proves
`T.RP` for every axis. [All-axis transfer][b08]
[Word reflection and Gram conventions][words]

## 7. Smearing arbitrary joint tests in one Gram Hilbert space

The source `Q : PastTest L a` consists of an arity `Q.n`, a complete
label tuple `Q.v` and a smooth compactly supported test `Q.f`.
Its support lies in `conf Q.n` and in the strict positive `a`
half-space. The test is an arbitrary function of the complete
tuple; it is not required to split over its insertions.
[PastTest and RPSmear][words]

B08 first proves `nnPoint` from just `Basic`, `RealSpin` and the point
`RP` already obtained. The whole kernel is

\[
(w,v)\longmapsto T.\operatorname{gram}a(w.\operatorname{val})
                                          (v.\operatorname{val})
\quad\text{on }\operatorname{Future}L\,a.
\tag{7.1}
\]

Its Hermitian identity comes from reflection of the full union,
`twice_expect` and `reflect_twice`. Its nonnegative quadratic sums
are (5.4) after (6.2). `NNKernel.criterion` then supplies the exact
positive sampled matrices. [Point-kernel proof][b08]
[Kernel criterion][nonnegative] [Reflected expectations][schwinger]

`Kernel.host` constructs one source `Z : Schwinger T a` from that
kernel alone. Its `Z.H` is complete, and

\[
\langle Z.\operatorname{plant}w,Z.\operatorname{plant}v\rangle_{\mathbb C}
=T.\operatorname{gram}a(w.\operatorname{val})(v.\operatorname{val}).
\tag{7.2}
\]

The source construction completes finite formal combinations with
this nonnegative Gram form and proves density of their full span.
It does not ask for `T.Hierarchy`. The general seminormed completion
library remains an input. [Gram construction][kolmogorov]

For each test, B08's `atWord Q x` is the complete realized word
when `single x a` holds, and the empty positive word otherwise.
Its weighted vector is the source

\[
\operatorname{ket}(Z,Q,x)
=Q.f(x)\,\boldsymbol{\cdot}\,Z.\operatorname{plant}
                          (\operatorname{atWord}Q\,x).
\tag{7.3}
\]

On the test's support `single` holds. Off that support the test
vanishes, so the fallback word cannot affect the vector. For all
positions, including those off the support,

\[
\begin{aligned}
\langle\operatorname{ket}(Z,Q,x),
       \operatorname{ket}(Z,R,y)\rangle_{\mathbb C}
&=\operatorname{star}(Q.f(x))R.f(y)\\
&\quad\cdot
 T.\operatorname{gram}a
   (\operatorname{realize}Q.v\,x)
   (\operatorname{realize}R.v\,y)\\
&=T.\operatorname{smeared}a\,Q\,R(x,y).
\end{aligned}
\tag{7.4}
\]

This retains the original conjugation on the first test.
[B08 ket identity][b08]

`Pairing.withOther` makes the full paired test on
`Points(Q.n+R.n)`. Its original `pairIso` reflects the first complete
position tuple and joins it to the second. Its support lies in
the full configuration space: within each word the positions
are distinct, and the opposite strict half-spaces separate the
two words. `corresponding` uses `Symmetric` once to account for the
exact reversal convention. Thus the product of that compact test
with the smooth table read is continuous, and so is
`T.smeared a Q R`. `pairedIntegrable` uses the same measure-preserving
pair map and compact support to prove its integrability.
[Paired test and measure][pairing]

The original `ketC` proves continuity of a Hilbert-valued map from
continuity of its diagonal Gram and its Gram against the vector at
the fixed point. Explicitly, for its source `f,u`,

\[
\begin{aligned}
\|f(y)-f(u)\|^2
=\operatorname{Re}\bigl(
&\langle f(y),f(y)\rangle_{\mathbb C}
-\langle f(u),f(y)\rangle_{\mathbb C}\\
&-\langle f(y),f(u)\rangle_{\mathbb C}
+\langle f(u),f(u)\rangle_{\mathbb C}\bigr).
\end{aligned}
\tag{7.5}
\]

Conjugate symmetry supplies the second cross term from the first,
and the continuous square root gives norm continuity.
Using (7.4), B08 obtains continuity of `ket Z Q` even though
`atWord` itself was defined by a support-dependent case distinction.
The ket has compact support contained in `tsupport Q.f` and is
Bochner integrable. [Hilbert continuity lemma][dynamics]
[B08 integrability][b08]

Fubini and continuous linear integration in the second inner-product
slot, with conjugation for the first slot, give the exact full
integral identity

\[
\int T.\operatorname{smeared}a\,Q\,R
=
\left\langle
  \int\operatorname{ket}(Z,Q,x)\,dx,\
  \int\operatorname{ket}(Z,R,y)\,dy
\right\rangle_{\mathbb C}.
\tag{7.6}
\]

All pair integrals are already integrable.
For a finite family of arbitrary arities, B08's source
`W(i)=∫ket Z (w(i))` belongs to the same `Z.H`. Therefore

\[
\begin{aligned}
&\sum_i\sum_j\operatorname{star}(c(i))c(j)
       \int T.\operatorname{smeared}a\,(w(i))\,(w(j))\\
&\qquad=
\left\langle\sum_i c(i)W(i),\sum_j c(j)W(j)\right\rangle_{\mathbb C}
\ge0 .
\end{aligned}
\tag{7.7}
\]

Equations (7.6)–(7.7) and pair integrability are precisely `RPSmear`.
This producer requires `Basic`, `RealSpin`, `Smooth` and point `RP`;
it does not assume the final hierarchy it is building.
[B08 smear and answer][b08]


## 8. B11 gives a full-word cap uniform over all characters

The source `A.AllCopy` chooses constants after fixing the original
grade and raw-label norm caps `D,R`:

\[
\begin{gathered}
\forall D\in\mathbb N\ \forall R\in\mathbb R\
\exists C>0\ \exists B\in\mathbb N:\\
\|A.\operatorname{place}d\,w\|
\le C^{w.\operatorname{length}}
   \left(\frac{w.\operatorname{length}}{r}\right)^{
                       B\,w.\operatorname{length}}
\end{gathered}
\tag{8.1}
\]

for every complete word satisfying `constrained D R w`, every valid
slab width, and every buffer `0<r≤1`. The source calls the right-hand
side `Spread.radius C B w r`. These constants are fixed before the
word, its length, width, positions and buffer.
[Original all-copy bound][slabs]

B11 first proves that any full `r`-separated word can be translated
into a slab with the same `r` buffer. The source `place_exists`
first supplies a positive slab of width `d` after shift `u`.
`fills H 1` translates it one unit farther into the positive
half-space, and `swelling … 1` adds one unit at the upper end.
Thus the final word is `carry w (u+basis timeAxis)` and the width
is `(1+d)+1`.

For every insertion of the initial shifted word,
`0<q.time<d`. The final time is `q.time+1`, and

\[
r\le1<q.\operatorname{time}+1,\qquad
q.\operatorname{time}+1<d+1\le d+2-r
\quad(0<r\le1).
\tag{8.2}
\]

All pairwise `cubedist` distances are preserved by the common
translation. For an empty word the position inequalities are vacuous
and the chosen width is still positive. This is the exact
`packed` argument. [B11 padding][b11]
[Initial placement][mixture] [Slab padding][compress]

B11's `char_norm` derives contractivity of every character on the
actual closed star algebra:

\[
\|P.\operatorname{character}i(z)\|\le\|z\|.
\tag{8.3}
\]

It uses `NonUnitalStarAlgHom.norm_apply_le`; it does not impose a
separate norm-one hypothesis. The source's existing `slot_norm`
supplies

\[
\|A.\operatorname{slot}w\,d\,h\|
\le\|A.\operatorname{place}d\,w\|.
\tag{8.4}
\]

The original `Phase.Mixture.atom` construction on the existing
`V.D` and its contraction estimate in (8.4) are retained as an
explicit construction boundary in this unit. [B11 two norm estimates][b11]
[Original slot and algebra][mixture]
[Character contractivity and its direct proof][cstarspectrum]

For any receiving table `T` and any character `i`, first use the
whole-word reception equation at the padded placement. Then apply
(8.3), (8.4) and (8.1):

\[
\begin{aligned}
\|T.\operatorname{expect}w\|
&=\left\|
 P.\operatorname{character}i
   \bigl(A.\operatorname{slot}(\operatorname{carry}w\,s)\,d\,h\bigr)
 \right\|\\
&\le\|A.\operatorname{slot}(\operatorname{carry}w\,s)\,d\,h\|\\
&\le\|A.\operatorname{place}d(\operatorname{carry}w\,s)\|\\
&\le C^{w.\operatorname{length}}
       \left(\frac{w.\operatorname{length}}r\right)^{
                           B\,w.\operatorname{length}} .
\end{aligned}
\tag{8.5}
\]

The translated word has identical labels and length, so the exact
right-hand side is unchanged. This is `phase_cap`. The same `C,B`
work for every `i`, every receiving `T` and every arity under the
fixed `D,R` caps. [Uniform character cap][b11]

## 9. The exact zeroth-order constants, including arity zero

For B11's source grade tuple `d : Caps n` and complete raw labels
`v : C.book.Vector d`, finite boundedness supplies one `D` and one
`R` with `d(j)≤D` and `‖v(j)‖≤R` for every slot.
The complete word `realize (fun j => ⟨d(j),v(j)⟩) x` has exactly
`n` positions and inherits `spaced r x`.

Writing the constants of `phase_cap` as the source `K,B` used in
`answer`, equation (8.5) becomes

\[
\begin{aligned}
\|(p\,i).\operatorname{value}d\,x\,v\|
&\le K^n\left(\frac nr\right)^{Bn}\\
&=\bigl(K^n n^{Bn}\bigr)(r^{-1})^{Bn}.
\end{aligned}
\tag{9.1}
\]

The symbols `A,C` below are the named witnesses of
`Bid.OneCap`. The actual witnesses are exactly

\[
A=Bn,\qquad C=K^n n^{Bn}\ge0 .
\tag{9.2}
\]

They may depend on the fixed arity and fixed labels,
and are independent of positions and `r`.

At `n=0` the natural-number powers give
`B*n=0`, `K^0=1` and `0^0=1`; the coefficient in (9.2) is
`1`. The original basic law gives the empty read exactly `1`.
No positive-arity hypothesis is used. [Exact OneCap assembly][b11]
[OneCap contract][phase]

## 10. B10 first moves derivatives through the original complete tags

In this section the source notation is B10's:
`P : DiffPlan S`, and `T : Table L` is a receiving table.
The source `S.Tag` contains the original grade and its original
`S.Field` value. `S.useAt T` reads those tags using the existing
`S` representatives. No equality of null spaces is assumed.

B10 starts with `P.Derivatives T`, `T.Smooth` and `T.Symmetric`.
The source `Points.direction i a` is the canonical direction of
the full position space `Points n` at insertion `i` and geometric
axis `a`. The source `Analysis.D u f x` is the full real Fréchet
derivative of `f` applied to `u`. These are position directions;
the complete field labels are retained.
[Full differential and tag contracts][differential]
[Full derivative convention][smoothjets] [Reads through representatives][lift]

The original `derivative_slot` moves an arbitrary slot to the head
by the exact permutation, applies `Derivatives.kernels` with all
spectators present, and returns it by the chain rule.
For B10's source `v'`,

\[
v'=
\operatorname{update}v\,i
 \left\langle (v(i)).1+1,\
 P.\operatorname{deriv}((v(i)).1,a)((v(i)).2)\right\rangle ,
\tag{10.1}
\]

the resulting identity holds throughout a neighborhood of
`x∈conf n`:

\[
\operatorname{Analysis.D}(\operatorname{Points.direction}i\,a)
       [y\mapsto S.\operatorname{useAt}T\,y\,v]
=
[y\mapsto S.\operatorname{useAt}T\,y\,v'] .
\tag{10.2}
\]

Equality in (10.2) means equality of germs at `x`.
The open configuration space supplies the neighborhood.
Only the specified slot changes; every spectator tag remains.
[Slot transport][differential] [B10 germ identity][b10]

The source `class_smooth` gives smoothness of these same functions
from `T.Smooth` by applying it to the fixed original representatives.
The direct `cons_inner` identity moves the specified first direction
through the full higher derivative. In its source notation,

\[
\operatorname{iteratedFDeriv}_{\mathbb R}^{j+1}f(x)
                  (\operatorname{Fin.cons}u\,v)
=
\operatorname{iteratedFDeriv}_{\mathbb R}^{j}
                  (\operatorname{Analysis.D}u\,f)(x)(v).
\tag{10.3}
\]

The proof uses the right and left derivative conventions, symmetry
of the full derivative tensor and the exact finite slot rotation.
Its symmetry proof is local: the real second-derivative interchange
handles the first two directions, and induction handles the
remaining direction permutations. The underlying real calculus
library remains an input. [Source jet identities][smoothjets]

Combining (10.2)–(10.3) yields B10's complete operator identity

\[
\begin{aligned}
&\operatorname{fderiv}_{\mathbb R}
 \left[\operatorname{iteratedFDeriv}_{\mathbb R}^{j}
       [y\mapsto S.\operatorname{useAt}T\,y\,v]\right](x)
          (\operatorname{Points.direction}i\,a)\\
&\qquad=
\operatorname{iteratedFDeriv}_{\mathbb R}^{j}
       [y\mapsto S.\operatorname{useAt}T\,y\,v'](x).
\end{aligned}
\tag{10.4}
\]

The equality is between full continuous multilinear maps.
It is not only a statement about their values on a restricted
tuple of directions. [B10 jet_at_direction][b10]

## 11. Exact full operator-norm induction

For B10's arbitrary source
`F : Points n →L[ℝ] E`, `norm_le_direction_sum` proves

\[
\|F\|
\le
\sum_{b:\operatorname{Fin}n\times\operatorname{Axis}}
       \|F(\operatorname{Points.direction}b.1\,b.2)\|.
\tag{11.1}
\]

This is the native full-position norm estimate. The source uses the
canonical finite spanning identity of `Points n`, the triangle
inequality, and the fact that every position-coordinate functional
has norm at most one for its Euclidean norm. It keeps `F` as a
whole operator and does not expand field labels. The finite sum is
also valid when `n=0`: its value is zero, and every linear map
from the zero position space has norm zero. [B10 norm proof][b10]

`capped_tags` proves the bound before needing `T.respects S`.
At order zero it applies `OneCap T` to the complete tuple of
original `S` representatives. The norm of
`iteratedFDeriv ℝ 0` is the norm of that value.

At the induction step, the source `v'(b)` is (10.1) with
`i=b.1` and `a=b.2`. The lower-order induction supplies, for every
such full tag tuple, the source witnesses `A(b)` and `C(b)≥0`.
The actual next witnesses are

\[
\operatorname{Finset.univ.sup}A,\qquad
\sum_{b:\operatorname{Fin}n\times\operatorname{Axis}}C(b).
\tag{11.2}
\]

For `0<r≤1`, one has `1≤r⁻¹`. Therefore each summand obeys

\[
C(b)(r^{-1})^{A(b)}
\le
C(b)(r^{-1})^{\operatorname{Finset.univ.sup}A}.
\tag{11.3}
\]

Using the exact norm identity between the next iterated derivative
and the derivative of the current one, followed by (11.1) and
(10.4), gives

\[
\begin{aligned}
&\left\|
\operatorname{iteratedFDeriv}_{\mathbb R}^{j+1}
 [y\mapsto S.\operatorname{useAt}T\,y\,v](x)
\right\|\\
&\le
\sum_b
\left\|
\operatorname{iteratedFDeriv}_{\mathbb R}^{j}
 [y\mapsto S.\operatorname{useAt}T\,y\,(v'(b))](x)
\right\|\\
&\le\sum_b C(b)(r^{-1})^{A(b)}\\
&\le
\left(\sum_b C(b)\right)
 (r^{-1})^{\operatorname{Finset.univ.sup}A}.
\end{aligned}
\tag{11.4}
\]

This proves every finite order, with one exponent and one coefficient
for the fixed complete tags and derivative order. At positive order
and arity zero, both sums are empty, the source supremum of natural
numbers is zero, and the bound is zero. [B10 capped_tags][b10]

## 12. Returning the full bound to every raw-label tuple

For the raw tuple `v : L.Vector d`, B10's `answer` uses its source

\[
q(i)=\langle d(i),v(i)\rangle,\qquad
w=S.\operatorname{classTokens}\circ q .
\tag{12.1}
\]

The original `T.respects S` means precisely
`S.null d≤T.null d` for every grade.
Together with `T.Symmetric` it gives the existing
`at_project` equality on every nearby configuration:

\[
T.\operatorname{value}d\,y\,v
=S.\operatorname{useAt}T\,y\,w
\qquad(y\in\operatorname{conf}n).
\tag{12.2}
\]

Since `spaced r x` and `r>0` imply `x∈conf n`, (12.2) holds
as a germ at each point being bounded. All iterated Fréchet
derivatives of the two sides therefore agree there. Equation
(11.4) now gives exactly

\[
\begin{gathered}
\forall n,d,v,j\
\exists A\in\mathbb N\
\exists C\ge0\
\forall r,\quad 0<r\le1\
\forall x,\quad\operatorname{spaced}r\,x:\\
\left\|\operatorname{iteratedFDeriv}_{\mathbb R}^{j}
            [y\mapsto T.\operatorname{value}d\,y\,v](x)\right\|
\le C(r^{-1})^A .
\end{gathered}
\tag{12.3}
\]

This is `T.Capped` with its full operator norm and actual
quantifier order. The induction constants can depend on the
fixed arity, labels and derivative order. The stronger uniform
zeroth-order family in (8.5) is a separate statement.

The formal B10 interface also passes `P.Inclusions T`, but its
`answer` proof does not use that premise. Its derivative interface
already allows all spectator tags. It needs only the stated
one-way respect relation; equality of the original and receiving
null spaces is not needed here. [B10 final proof][b10]
[Representative equality][lift] [Capped contract][table]

## 13. Actual dependency order and the next boundary

The complete order in `Market.Looms` is:

1. The unselected hierarchy, `Theme`, `Steady`, B06 and the existing
   resolution provide B07's one common family of receiving tables
   and every Garland field.
2. B08 uses their basic, signed and smooth laws to obtain `RP` and
   `RPSmear` for every character.
3. B09 transfers the original `X.derivatives` to all those same
   tables, with the same original field tags.
4. B11 applies the unselected `A.AllCopy` bound to obtain `OneCap`
   for those tables.
5. B10 combines the original derivative identities, their smoothness,
   basic law, respect relation and `OneCap` to obtain `Capped`.
6. The seven fields are assembled into `Scripts.loci i`.

Only subsequently does `Org.Phase.Loom.cleanse` choose a
`Chamber (p i) timeAxis` for each `i` by `OS.realization`,
using these newly constructed hierarchy witnesses.
The common countable horizon and almost-everywhere unique-heat
selection come later. [Actual Market order][market]
[Chamber choice and later selection][orgphase]

The boundaries retained in this unit are the original unselected
hierarchy, whole-word `Theme` and its norm smoothness, original
slab `AllCopy` producer, B06's rotation identity,
`Phase.reflects`, the B09 derivative producer, the full-word
`Ground.slim` identity and the existing atom construction.
The immediate B07/B08/B10/B11 transformations above have been
read and reconstructed; their transitive analytic suppliers remain
separate.

The registry checks pinned whole-file bytes and exact lexical
declaration locations. Its selected references record manually
inspected supplier uses; the checker does not elaborate Lean or
certify those semantic edges. No additional Lean command has been
run for this unit, and the original official replay remains pending.

## 14. Pinned library checks used directly

The Mathlib pin is
`81a5d257c8e410db227a6665ed08f64fea08e997`.
The following whole-file identities are additional manually checked
library files, outside the project-file registry count.

| Original Mathlib file | SHA-256 | Immediate source use read |
| --- | --- | --- |
| `Analysis/Normed/Module/HahnBanach.lean` | `c91c0d811bde87e91ade493b401a8060b09d70851b8279f04c169213c7a77e0b` | `exists_extension_norm_eq` and its direct norm argument |
| `Analysis/CStarAlgebra/Spectrum.lean` | `3c6db7face17ff150cd0d096f4e4c1e56ee955e6997170e032752950166905c8` | `coe_isUnit`, `mem_spectrum_iff`, `nnnorm_apply_le` and `norm_apply_le` |
| `Algebra/Algebra/Spectrum/Basic.lean` | `8e6cb2dfaceaddee8fce762af7ae51b49481ffcb881b0bfa4f3b42d7d21954a6` | `AlgHom.apply_mem_spectrum` and spectrum containment |
| `Analysis/InnerProductSpace/Positive.lean` | `4c38e6557ccdf091b2b033d483437ee4011b1485b50874df05c9893ec6b1efe8` | Positive adjoint-square and `nonneg_iff_isPositive` |
| `Analysis/InnerProductSpace/StarOrder.lean` | `fb17f8fc6991030db5f6f63585f504c894ea18b93ab46e86089e8825bab958bb` | The direct nonnegative Hilbert-operator spectral argument |
| `Algebra/Algebra/Spectrum/Quasispectrum.lean` | `86daaff4a1e1ed9d97d7dcf185be7df0da41c9b2ae049e4a852eeedca7f99791` | `spectrum_nonneg_of_nonneg` |

[mixture]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Phase/Mixture.lean
[closed]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Spec/Closed.lean
[phase]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Phase.lean
[market]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Market.lean
[words]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Words.lean
[orgphase]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Org/Phase.lean
[b07]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B07.lean
[b08]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B08.lean
[b10]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B10.lean
[b11]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B11.lean
[compress]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ground/Compress.lean
[null]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Null.lean
[lift]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Lift.lean
[stress]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Stress.lean
[detect]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Phase/Detect.lean
[nonnegative]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Analysis/Nonnegative.lean
[schwinger]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Schwinger.lean
[kolmogorov]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Hilbert/Kolmogorov.lean
[pairing]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Pairing.lean
[dynamics]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Dynamics.lean
[slabs]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Slabs.lean
[differential]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Differential.lean
[smoothjets]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Analysis/SmoothJets.lean
[table]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Table.lean
[hahnbanach]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/Analysis/Normed/Module/HahnBanach.lean
[cstarspectrum]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/Analysis/CStarAlgebra/Spectrum.lean
[spectrum]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/Algebra/Algebra/Spectrum/Basic.lean
[positive]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/Analysis/InnerProductSpace/Positive.lean
[starorder]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/Analysis/InnerProductSpace/StarOrder.lean


