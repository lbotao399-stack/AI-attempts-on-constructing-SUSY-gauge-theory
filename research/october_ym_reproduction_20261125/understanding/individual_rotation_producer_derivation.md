# Individual rotation invariance of complete word operators

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/pure_ym_replay`. Task: #112, `october-pure-reproduction`.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.
Committee source:
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`.
Standalone source:
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
Mathematical-library revision: `81a5d257c8e410db227a6665ed08f64fea08e997`.

This unit derives the original `Work.B06.answer` from its stated
ordinary-reflection input. It keeps every complete word and every full
operator in the original algebra. The B05 producer of ordinary reflection,
the complete train limits, algebra commutativity and cyclic density remain
explicit suppliers. No Lean invocation is made by this source derivation.

## 1. Exact input and conclusion

The original variables are `C : Family G`, `S : Table C.book`,
`V : Chamber S timeAxis`, `A : Spread V`, `T : Rotation S`,
`P : DiffPlan S` and `H : S.Hierarchy`. The source hypotheses are

| Original input | Exact role in this unit |
| --- | --- |
| `o : T.Oriented S` | Covariance of every complete original-table word |
| `law : T.Laws P H.spin` | The original rotation group law and compatibility with the signed action |
| `B : Theme V A` | Equality under the original label relation and the complete reflected-word adjoint |
| `st : Steady V` | Original long-train and vacuum-algebra suppliers |
| `hr : Phase.reflects V A` | Ordinary time-reflection equality for every complete distinct word, including complex labels |

The conclusion is the original B06 contract:
\[
\begin{gathered}
\forall K:\operatorname{Ortho},\quad
\forall w:C.\mathrm{book.Word},\quad
\forall h:\operatorname{Word.distinct}(w),\quad
\forall p:\operatorname{Word.distinct}
 \bigl(\operatorname{Ground.rotate}(w,T,K)\bigr),\\
\operatorname{Ground.M}(A,w,h)
=
\operatorname{Ground.M}
 \bigl(A,\operatorname{Ground.rotate}(w,T,K),p\bigr).
\end{gathered}
\tag{1.1}
\]
Here `Ortho` is the source's real orthogonal group on its four-dimensional
position space `E4`. Both sides lie in the same original `A.algebra`,
whose elements act on the complete original vacuum space `V.D`.
The result is an operator equality, before any character is chosen.

The source's `Row.Core C.book` consists of a whole word together with
its distinct-position proof. Its private B06 notation is
\[
\begin{aligned}
m(A,x)&=\operatorname{Ground.M}(A,x.\mathrm{val},x.\mathrm{property}),\\
\operatorname{individually}(A,T,H,o,K)
&\Longleftrightarrow
\forall x:\operatorname{Row.Core}(C.\mathrm{book}),\
m(A,x)=m\bigl(A,\operatorname{orbit}(H,T,o,K,x)\bigr).
\end{aligned}
\tag{1.2}
\]
These are the original `m` and `individually`, not new operator
constructions. `A.algebra` and `Ground.M` retain their original
construction throughout.

Sources: [BidPhase], [B06], [AxisWord], [Mixture], [Compress], [Orthogonal].

## 2. The full word rotation and its exact composition

`Ground.rotate` applies the position action and original label action to
every entry of the existing list:
\[
\begin{aligned}
&\operatorname{Ground.rotate}(w,T,K)\\
&\quad =
w.\operatorname{map}\!\left(
p\longmapsto
\left(
 \operatorname{Ortho.move}(K,p.1),\
 \operatorname{Ward.expose}
  \bigl(T.\mathrm{label}(K,S.\mathrm{classTokens}(p.2))\bigr)
\right)\right).
\end{aligned}
\tag{2.1}
\]
The original `T.label` preserves the label's degree and applies
`T.act` to that degree's entire original label. `Ward.expose` uses
the original representative already present in the source. Its exact
readback is
\[
S.\mathrm{classTokens}\bigl(\operatorname{Ward.expose}(p)\bigr)=p.
\tag{2.2}
\]
No new choice of physical field variables or field-component expansion
is made here.

`Ground.trans` proves both distinctness of the rotated whole word and
its original-table expectation equality. The typed word
`orbit H T o K x` uses precisely that distinctness proof.
For the source's original `j,k,x`, the first line below takes the native
`p : S.Tag` and the second takes a native word entry `p`.
`law.group` and (2.2) give
\[
\begin{aligned}
&T.\mathrm{label}\bigl(j,T.\mathrm{label}(k,p)\bigr)
=T.\mathrm{label}(j*k,p),\\
&\operatorname{Ortho.move}
 \bigl(j,\operatorname{Ortho.move}(k,p.1)\bigr)
=\operatorname{Ortho.move}(j*k,p.1),\\
&\operatorname{orbit}
 \bigl(H,T,o,j,\operatorname{orbit}(H,T,o,k,x)\bigr)
=\operatorname{orbit}(H,T,o,j*k,x).
\end{aligned}
\tag{2.3}
\]
The last identity is equality of the complete typed words.
It follows entry by entry from the exact original
tag readback, then by the original list-map composition.

The chosen representative in (2.1) need not reproduce the original raw
token at the identity. Thus the proof does not assume
`orbit H T o 1 x = x`. It will prove equality of their complete
operators separately.

Sources: [Lean], [Stress], [Plants], [Lift], [Null], [Permute], [B06].

### 2.1 Compatibility with the original signed action

For the source's `s : Signed` and `w : Row.Core C.book`, B06 uses
the original arrays
`v = Word.tokens w.val`, `p i = (v i).1` and
`x = Points.move s.ortho (Word.positions w.val)`.
Its two full raw-label arrays are
\[
\begin{aligned}
a(i)&=C.\mathrm{book.mirrorGroup}\bigl(p(i),s,(v(i)).2\bigr),\\
b(i)&=
S.\mathrm{representative}\!\left(
p(i),\
T.\mathrm{act}\!\left(
p(i),s.\mathrm{ortho},
S.\mathrm{project}\bigl(p(i),(v(i)).2\bigr)
\right)\right).
\end{aligned}
\tag{2.4}
\]
The literal `S.project` in this formula is the original source's label
map; it is retained only to state the existing representative contract.
The proof uses `S.rep`, `law.signed` and `S.mirror_project` to
show equality of the original labels of `a(i)` and `b(i)`.
`B.pins` then gives equality of the full word operators at the same
entire configuration `x`. The configuration stays distinct because
`Ortho.move` is injective.

After rewriting both complete realizations as their original lists,
`raw_signed` is exactly
\[
\operatorname{Ground.M}\bigl(A,\operatorname{Word.act}(s,w.\mathrm{val}),ha\bigr)
=m\bigl(A,\operatorname{orbit}(H,T,o,s.\mathrm{ortho},w)\bigr).
\tag{2.5}
\]
Here `ha` is the original distinctness proof for the signed word.
All labels remain present in this use of `B.pins`.

Sources: [B06], [BidPhase], [Null], [Words], [Stress].

## 3. Ordinary reflection, the identity and products

The source's `theta` is `Signed.reflect timeAxis`. The supplied
`Phase.reflects` is
\[
\begin{aligned}
\operatorname{Ground.M}(A,w,h)
&=
\operatorname{Ground.M}
 \bigl(A,\operatorname{Grid.anti}(w),\operatorname{Grid.apart}(h)\bigr),\\
\operatorname{Grid.anti}(w)
&=\operatorname{Word.act}(\operatorname{Signed.mirror}(\mathrm{timeAxis}),w).
\end{aligned}
\tag{3.1}
\]
This is ordinary reflection of the entire word. The source does not
reverse the list or conjugate the labels in `Grid.anti`. The supplied
equality is for every original complex label, not only for real labels.
Its derivation from B05 remains outside this unit.

Combining (3.1) with (2.5) proves `theta_individual`:
\[
m(A,w)=m\bigl(A,\operatorname{orbit}(H,T,o,\theta,w)\bigr).
\tag{3.2}
\]
For any `j,k` already satisfying `individually`, the exact chain is
\[
\begin{aligned}
m(A,x)
&=m\bigl(A,\operatorname{orbit}(H,T,o,k,x)\bigr)\\
&=m\bigl(A,\operatorname{orbit}
 (H,T,o,j,\operatorname{orbit}(H,T,o,k,x))\bigr)\\
&=m\bigl(A,\operatorname{orbit}(H,T,o,j*k,x)\bigr).
\end{aligned}
\tag{3.3}
\]
This is `product_individual`. Since `theta * theta = 1` as
original orthogonal transformations, using (3.2) for both factors
in (3.3) proves `one_individual`:
\[
m(A,x)=m\bigl(A,\operatorname{orbit}(H,T,o,1,x)\bigr).
\tag{3.4}
\]
This is the identity equality actually needed later; it does not
assert identity of the raw representatives.

Sources: [OrgPhase], [Approx], [B06], [Orthogonal].

## 4. The common increasing direction and the complete train stage

The original `stage` and `starU` retain the list order:
\[
\begin{aligned}
\operatorname{starU}(A,q)
&=\bigl(q.\operatorname{map}
 (x\mapsto \operatorname{Ground.M}(A,x.\mathrm{val},x.\mathrm{property}))
 \bigr).\operatorname{prod},\\
\operatorname{stage}(A,q)
&=\left\langle
 V.\mathrm{omega0},
 \bigl(\operatorname{starU}(A,q)\bigr).\mathrm{val}
  (V.\mathrm{omega0})
 \right\rangle_{\mathbb C}.
\end{aligned}
\tag{4.1}
\]
For two complete words, `pair_form` therefore gives
\[
\operatorname{stage}(A,[p,x])
=
\left\langle V.\mathrm{omega0},
 (m(A,p)).\mathrm{val}\bigl((m(A,x)).\mathrm{val}(V.\mathrm{omega0})\bigr)
\right\rangle_{\mathbb C}.
\tag{4.2}
\]

For `Ground.same_up`, the source's `q` is any finite list of
complete distinct words. Its native `x : E4` satisfies
\[
0<x(\mathrm{timeAxis}),\qquad
0<\operatorname{Ortho.move}(k,x)(\mathrm{timeAxis}).
\tag{4.3}
\]
The proof uses the source's indexed cars
\[
G(i)=
\left(q.\mathrm{get}(i),\
n\longmapsto (n:\mathbb R)\,\mathbin{\bullet}
 \bigl((i.\mathrm{val}:\mathbb R)\,\mathbin{\bullet}x\bigr)\right),
\qquad Q=\operatorname{List.ofFn}(G).
\tag{4.4}
\]
For every original `i<j`, the time difference of these displacements is
\[
(n:\mathbb R)
\bigl((j.\mathrm{val}:\mathbb R)-(i.\mathrm{val}:\mathbb R)\bigr)
x(\mathrm{timeAxis})\longrightarrow+\infty.
\tag{4.5}
\]
The coefficient multiplying `n` is strictly positive. After rotating
the entire car, the same expression has
`Ortho.move k x timeAxis` in the last factor, again strictly positive.
These are precisely both `line` obligations of `Ground.alter`.

`alter` takes the two original full-word expectation limits supplied
by `Ground.arcs`. `whirl` identifies the rotated concatenated
train with the rotation of that entire train, and `Ground.trans`
identifies its original-table expectation. In this application the
permutation of the car list is the identity. Uniqueness of the limit
therefore proves
\[
\operatorname{stage}(A,q)
=\operatorname{stage}
 \bigl(A,q.\operatorname{map}(\operatorname{orbit}(H,T,o,k))\bigr).
\tag{4.6}
\]
The complete `Ground.arcs` producer is an explicit imported supplier
of this unit; its complete-word derivation is recorded separately.
No factorization into one-insertion limits is used.

Sources: [Moments], [Permute], [Lean].

## 5. Simultaneous pair invariance for every orthogonal transformation

`pair_orbit` removes the common-direction restriction for a pair by
using the already proved ordinary reflection equality.
Its native `t` is `timeAxis` and `b` is `basis t`, so `b(t)=1`.
There are three exhaustive cases.

### 5.1 Positive time coefficient

If
\[
0<\operatorname{Ortho.move}(k,b)(t),
\tag{5.1}
\]
take the common increasing direction `b` in (4.6).

### 5.2 Zero time coefficient

If `Ortho.move k b t = 0`, the source sets
`u = Ortho.move k⁻¹ b`. Isometry of `Ortho.motion k` gives
\[
\begin{aligned}
u(t)
&=\langle b,u\rangle_{\mathbb R}\\
&=\left\langle
 \operatorname{Ortho.move}(k,b),
 \operatorname{Ortho.move}(k,u)
 \right\rangle_{\mathbb R}\\
&=\left\langle\operatorname{Ortho.move}(k,b),b\right\rangle_{\mathbb R}\\
&=\operatorname{Ortho.move}(k,b)(t)=0.
\end{aligned}
\tag{5.2}
\]
Consequently,
\[
\begin{aligned}
(b+u)(t)&=1,\\
\operatorname{Ortho.move}(k,b+u)(t)
&=\operatorname{Ortho.move}(k,b)(t)+b(t)=1.
\end{aligned}
\tag{5.3}
\]
The direction `b+u` satisfies both strict requirements in (4.3).
No limiting rotation is needed at this case.

### 5.3 Negative time coefficient

If `Ortho.move k b t < 0`, then
\[
\operatorname{Ortho.move}(\theta*k,b)(t)
=-\operatorname{Ortho.move}(k,b)(t)>0.
\tag{5.4}
\]
Apply (4.6) to `theta*k` with direction `b`. For each complete
word separately, composition (2.3) and `theta_individual` give
\[
m\bigl(A,\operatorname{orbit}(H,T,o,\theta*k,x)\bigr)
=m\bigl(A,\operatorname{orbit}(H,T,o,k,x)\bigr).
\tag{5.5}
\]
`pair_congr` removes these two individual reflections from the two
operator factors in the stage.

All three cases yield the same complete statement:
\[
\operatorname{stage}(A,[p,x])
=\operatorname{stage}\!\left(
A,\left[
\operatorname{orbit}(H,T,o,k,p),
\operatorname{orbit}(H,T,o,k,x)
\right]\right)
\quad\text{for every }k:\operatorname{Ortho}.
\tag{5.6}
\]
This argument covers the full original orthogonal group.

Sources: [B06], [Permute], [Orthogonal].

## 6. Conjugating reflection in only the second complete word

In `second_conjugate`, the native complete words are
\[
\begin{aligned}
a&=\operatorname{orbit}(H,T,o,j^{-1},p),\\
b&=\operatorname{orbit}(H,T,o,j^{-1},x),\\
c&=\operatorname{orbit}(H,T,o,\theta,b).
\end{aligned}
\tag{6.1}
\]
The exact pair-stage calculation is
\[
\begin{aligned}
\operatorname{stage}(A,[p,x])
&=\operatorname{stage}(A,[a,b])\\
&=\operatorname{stage}(A,[a,c])\\
&=\operatorname{stage}\!\left(
A,\left[
\operatorname{orbit}(H,T,o,j,a),
\operatorname{orbit}(H,T,o,j,c)
\right]\right)\\
&=\operatorname{stage}\!\left(
A,\left[p,\operatorname{orbit}(H,T,o,j*\theta*j^{-1},x)\right]\right).
\end{aligned}
\tag{6.2}
\]
The first and third equalities use simultaneous pair rotation.
The second applies ordinary reflection to the second complete factor only.
For the last equality, (2.3) gives
\[
\begin{aligned}
\operatorname{orbit}(H,T,o,j,a)
&=\operatorname{orbit}(H,T,o,1,p),\\
\operatorname{orbit}(H,T,o,j,c)
&=\operatorname{orbit}(H,T,o,j*\theta*j^{-1},x).
\end{aligned}
\tag{6.3}
\]
The first operator is restored to `m(A,p)` by (3.4).
This retains the distinction between equality of a chosen raw word and
equality of its complete operator.

Sources: [B06].

## 7. Full pair tests identify the complete operators

For `by_pairs`, the source's native `v` and `ref` are
\[
\begin{aligned}
v(p)&=(m(A,p)).\mathrm{val}(V.\mathrm{omega0}),\\
\operatorname{ref}(p)
&=\left\langle
 \operatorname{Word.reflect}(p.\mathrm{val},\mathrm{timeAxis}),
 \operatorname{Word.reflects}(\mathrm{timeAxis},p.\mathrm{property})
\right\rangle .
\end{aligned}
\tag{7.1}
\]
Here the original adjoint word is exactly
\[
\operatorname{Word.reflect}(w,\mathrm{timeAxis})
=
\operatorname{Word.act}\!\left(
\operatorname{Signed.mirror}(\mathrm{timeAxis}),
\operatorname{Word.conjugate}(w.\mathrm{reverse})
\right).
\tag{7.2}
\]
This test retains the whole reversed word and every conjugated label.
It is distinct from ordinary `Grid.anti` in (3.1).

`B.opposite` gives
`m A (ref p) = star (m A p)`. Using the full operator adjoint in
(4.2),
\[
\operatorname{stage}(A,[\operatorname{ref}(p),q])
=\langle v(p),v(q)\rangle_{\mathbb C}.
\tag{7.3}
\]
Suppose the original hypothesis of `by_pairs` holds:
\[
\forall p:\operatorname{Row.Core}(C.\mathrm{book}),\quad
\operatorname{stage}(A,[p,x])=\operatorname{stage}(A,[p,y]).
\tag{7.4}
\]
Applying (7.4) to each complete `ref p` gives
\[
\forall p,\qquad
\langle v(p),v(x)-v(y)\rangle_{\mathbb C}=0.
\tag{7.5}
\]
Taking `p=x` and `p=y` is already enough for
\[
\begin{aligned}
\langle v(x)-v(y),v(x)-v(y)\rangle_{\mathbb C}
&=\langle v(x),v(x)-v(y)\rangle_{\mathbb C}
 -\langle v(y),v(x)-v(y)\rangle_{\mathbb C}\\
&=0,\\
\|v(x)-v(y)\|^2&=0,\qquad v(x)=v(y).
\end{aligned}
\tag{7.6}
\]
Thus
\[
\bigl(m(A,x)-m(A,y)\bigr).\mathrm{val}(V.\mathrm{omega0})=0.
\tag{7.7}
\]

### 7.1 The original separating-vacuum argument

`Ground.attains` takes the original commutativity statement
`Ground.adjunction` and `Ground.full`, which says the vectors
`p.val V.omega0` for all `p : A.algebra` form a dense range in
`V.D`. Both are retained suppliers, recorded in earlier units.

For the source's original `p : A.algebra` satisfying
`p.val V.omega0 = 0`, and every original `x : A.algebra`,
\[
\begin{aligned}
p.\mathrm{val}\bigl(x.\mathrm{val}(V.\mathrm{omega0})\bigr)
&=(p*x).\mathrm{val}(V.\mathrm{omega0})\\
&=(x*p).\mathrm{val}(V.\mathrm{omega0})\\
&=x.\mathrm{val}\bigl(p.\mathrm{val}(V.\mathrm{omega0})\bigr)=0.
\end{aligned}
\tag{7.8}
\]
Continuity of the whole bounded operator and that dense range give
`p=0`. Applying this exact argument to (7.7) proves
\[
m(A,x)=m(A,y).
\tag{7.9}
\]
The density step belongs here, after the full vector equality.
Equality of scalar vacuum expectations alone is not substituted for it.

Apply (7.9) to (6.2). The original `conjugate_individual` follows:
\[
\operatorname{individually}(A,T,H,o,j*\theta*j^{-1})
\qquad\text{for every }j:\operatorname{Ortho}.
\tag{7.10}
\]

Sources: [B06], [Words], [BidPhase], [Spectrum], [Permute], [Compress].

## 8. Every position reflection is a conjugate of the original one

In the geometry section of B06, the native `hyper(v)` is the real
linear isometry that reflects across the hyperplane perpendicular to
the original position vector `v : E4`. At `v=0` it is the identity.
For `v≠0` the library's exact reflection formula is
\[
\operatorname{hyper}(v)(x)
=x-\frac{2\langle v,x\rangle_{\mathbb R}}{\|v\|^2}\,\mathbin{\bullet}v.
\tag{8.1}
\]
`theta_move` identifies `Ortho.move theta` with
`hyper (basis timeAxis)`.

For a nonzero `v`, `conj_hyper` uses the native
\[
b=\operatorname{basis}(\mathrm{timeAxis}),\qquad
u=\|v\|^{-1}\,\mathbin{\bullet}v,\qquad
\|b\|=\|u\|=1.
\tag{8.2}
\]
The original `Ground.columns` realizes the real isometry
`hyper(b-u)` by an element `J : Ortho`. The original
`reflection_sub` theorem gives
\[
\operatorname{Ortho.move}(J,b)=u.
\tag{8.3}
\]
This theorem includes `b=u`: then `hyper(0)` is the identity.
No division by `‖b-u‖` is required in the source argument.

The source's `f` is `Ortho.motion J`. Since `f(b)=u` and
the lines through `u` and `v` are equal, the isometry takes
the hyperplane perpendicular to `b` onto the hyperplane
perpendicular to `v`. The exact reflection-map identity gives
\[
\operatorname{Ortho.move}(J*\theta*J^{-1},x)
=f\bigl(\operatorname{hyper}(b)(f^{-1}(x))\bigr)
=\operatorname{hyper}(v)(x)
\quad\text{for every }x:E4.
\tag{8.4}
\]
These operations concern the original position geometry only.
No field-basis coordinates enter this argument.

Sources: [B06], [Lean], [Orthogonal], [Reflection].

## 9. Finite reflection generation closes the original group

`theta_generates` is stated for the source's arbitrary property
`W : Ortho → Prop`. It assumes `W 1`, closure under the
original product, and `W (j*theta*j⁻¹)` for every `j`.

For each native `v : E4`:

- If `v=0`, the original identity realizes `hyper(v)`.
- If `v≠0`, (8.4) realizes `hyper(v)` by an element satisfying `W`.

For the source's list `l : List E4`, induction on that list constructs
an original `J : Ortho` such that `W J` and
\[
\operatorname{Ortho.move}(J,x)
=\bigl(l.\operatorname{map}(\operatorname{hyper})\bigr)
 .\operatorname{prod}(x)
\quad\text{for every }x:E4.
\tag{9.1}
\]
The cons case uses the ordered product of the first reflection and the
already constructed tail. The empty case is the identity.

The pinned library's `LinearIsometryEquiv.reflections_generate_dim`
supplies a finite list `l` with
\[
\operatorname{Ortho.motion}(k)
=
\bigl(l.\operatorname{map}(\operatorname{hyper})\bigr).\operatorname{prod}.
\tag{9.2}
\]
Its direct proof is strong induction on the dimension of the complement
of the fixed subspace. If an isometry does not yet fix the whole space,
it uses the reflection whose normal is the difference between an unfixed
vector and its image. Composing with that reflection fixes this additional vector,
retains the earlier fixed space and strictly decreases the dimension
used by the induction. The reflection is then prepended to the finite
factorization. B06 uses the finite factorization, and discards the
library's additional length bound.

Equations (9.1)–(9.2) identify all position actions. The original
`Ortho.ext` gives `k=J`, hence `W k`.
Take `W = individually A T H o`. Equations (3.4), (3.3) and
(7.10) supply its three premises. This proves (1.1) for every original
orthogonal transformation and every entire distinct word.

The two additional library files were read at the pinned mathematical
library revision:

| Library file | SHA-256 | Directly inspected use |
| --- | --- | --- |
| `Mathlib/Analysis/InnerProductSpace/Projection/Reflection.lean` | `d6fa7cf318dd3a92157b06d953d8540f72a20e2b8fbc76620b7f823649e48678` | Reflection formulas, exact conjugation and `reflection_sub` |
| `Mathlib/Analysis/InnerProductSpace/Projection/FiniteDimensional.lean` | `dd3aa3a46f8da6d76283c143c3861addb0c714f2c2299bf038495a1b0aae466f` | The direct finite-reflection induction and `reflections_generate_dim` |

Their hashes are recorded separately from the project registry count.
General inner-product, orthogonal-complement and finite-dimensional
linear-algebra library dependencies are not all reproved here.

Sources: [B06], [Orthogonal], [FiniteDimensional].

## 10. The actual all-character consumer

In the original B07 scope, `P` denotes `Spread.Resolution A`,
`i : P.X` is any character index, and `X : Spec.Algebra S` is
the original field algebra package. The original table is
`state P B i`. Its complete-word readback is
\[
(\operatorname{state}(P,B,i)).\mathrm{expect}(w)
=P.\mathrm{character}(i)\bigl(\operatorname{Ground.M}(A,w,hw)\bigr).
\tag{10.1}
\]
Here `hw` is the original distinctness proof for `w`.
`B07.state_turns` applies (1.1) with `T=X.turns` to the entire
word, then applies this same character to that equality. It identifies
the result with the original oriented-table contract
\[
X.\mathrm{turns.Oriented}\bigl(\operatorname{state}(P,B,i)\bigr).
\tag{10.2}
\]
The common original tags and their full rotated representatives are
retained on both sides. This holds for every `i`.

`Bid.Looms` in `Bid/Market.lean` first obtains the original `Theme` and
`Phase.reflects`. It supplies B06 to B07 before constructing
`Garland.turns` and the receiving hierarchy. The original
`Next.Phase.vacuum` binds this B06 argument to
`Work.B06.answer`. The later `Org.Phase.Loom.cleanse` chooses
receiving chambers and performs the measure-theoretic unique-heat
selection only after these all-character table properties exist.

No almost-everywhere qualifier enters (1.1) or (10.2), and no
cutoff-limit assertion for a selected table is inferred from them.

Sources: [B07], [Market], [PhaseAssembly], [OrgPhase].

## 11. Exact retained boundaries

This unit does not rederive:

- B05's ordinary `Phase.reflects` producer, including its B04 grid,
  original `Grill` and complete complex-label obligations.
- The original hierarchy and full rotation package, including their
  construction from earlier Ward identities.
- B03's `Theme` producer; this unit uses its exact `pins` and
  `opposite` fields.
- The complete `Ground.arcs` train-limit producer, the
  `Ground.adjunction` commutativity producer or the
  `Ground.full` cyclic-density producer. Their contracts and
  exact uses above remain tied to the same original `V,A,S`.
- The original atom, slab-placement and `Ground.M` construction.
  The proof compares those existing whole operators.
- Every transitive library proof behind the two directly read
  reflection arguments.

The accompanying registry binds the exact project files and selected
declaration locations in both pinned source copies. Its lexical checker
does not elaborate Lean, authenticate Git history or certify supplier
semantics. The formal replay status is unchanged by this derivation.

## Pinned source links

[B06]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B06.lean
[BidPhase]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Phase.lean
[AxisWord]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Axis/Word.lean
[Mixture]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Phase/Mixture.lean
[Compress]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ground/Compress.lean
[Orthogonal]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Space/Orthogonal.lean
[Lean]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ground/Lean.lean
[Stress]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Stress.lean
[Plants]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ward/Plants.lean
[Lift]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Lift.lean
[Null]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Null.lean
[Permute]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ground/Permute.lean
[Words]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Words.lean
[OrgPhase]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Org/Phase.lean
[Approx]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Phase/Approx.lean
[Moments]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ground/Moments.lean
[Spectrum]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ground/Spectrum.lean
[Reflection]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/Analysis/InnerProductSpace/Projection/Reflection.lean
[FiniteDimensional]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/Analysis/InnerProductSpace/Projection/FiniteDimensional.lean
[B07]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B07.lean
[Market]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Market.lean
[PhaseAssembly]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/PHASE/Assembly.lean

