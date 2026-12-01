# Complete-word algebra identities and the original norm-smooth Theme

Status: bounded reconstruction of `Work.B03.answer`. It supplies the actual `Theme V A`, including the multilinearity and operator-norm smoothness used by B12. The original B02 norm-regular slab laws remain an explicit analytic input.

Committee source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, `submissions/openai-20261028`. Standalone comparison: `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

Author: ChatGPT, GPT-6 Astra Pro, `/root/pure_ym_replay`; human operator: Li Botao. Task: `october-pure-reproduction`, Issue 112. Project input: `682f6360f0271a86f725d44f710d76970e974520`.

The source hypotheses are the original full register `L`, table `S` with `S.Hierarchy`, the given chamber `V : Chamber S timeAxis`, its given slab family `A : Spread V`, `Steady V`, and `A.Laws D` for the original differential plan `D : DiffPlan S`. The conclusion is `Theme V A` on these same objects. No character or phase-uniqueness input occurs.

## 1. Testing a full operator against both complete exterior words

The source proof is [Work/B03.lean][b03]. Its `matrix_ext` starts with two bounded operators `U,W : V.H.Op` and the exact hypothesis

\[
\forall p,q:\mathrm{Future}\ L\ \mathrm{timeAxis},\qquad
\left\langle V.\mathrm{GNS.plant}\ p,
 U(V.\mathrm{GNS.plant}\ q)\right\rangle
=
\left\langle V.\mathrm{GNS.plant}\ p,
 W(V.\mathrm{GNS.plant}\ q)\right\rangle.
\tag{1.1}
\]

The inner product is conjugate linear in its first entry and linear in its second. Fix `q`. The source extends (1.1) to every finite linear combination in the first entry by `Finsupp.induction_linear`: zero gives zero; sums add; a scalar coefficient contributes its conjugate to both sides. `V.GNS.whole` says that these finite combinations have dense range. Equality against that dense range therefore gives

\[
U(V.\mathrm{GNS.plant}\ q)=W(V.\mathrm{GNS.plant}\ q).
\]

The original `V.GNS.by_bud` extends this equality from every complete positive-word plant to all of `V.H`. Hence `U=W`. Both dense-word arguments are required; the test is not restricted to the empty-word vector. [Original dense-span extension][gram]

For a complete word `w` with an actual proof `h : Slab timeAxis d w`, the source `read_matrix` gives

\[
\begin{aligned}
&\left\langle V.\mathrm{GNS.plant}\ p,
 A.\mathrm{place}\ d\ w\,(V.\mathrm{GNS.plant}\ q)\right\rangle\\
&\quad=
S.\mathrm{expect}\left(
 \mathrm{reflect}\ p.\mathrm{val}\ \mathrm{timeAxis}
 \mathbin{++}\mathrm{linked}\ \mathrm{timeAxis}\ d\ w\ q.\mathrm{val}
\right).
\end{aligned}
\tag{1.2}
\]

The complete first exterior is reflected, with the original reversed word and conjugated/reflected labels. The middle word remains in the strict slab `0 < time < d`; the complete second exterior is translated forward by `d`. The original `entering`, `appendsFuture` and `twoSides` prove distinctness of this whole combined word before the symmetry law is applied. [Slab readback][slabs] · [Full word conventions][words]

## 2. Permutations use one common strict slab

The source `dist_perm` proves that a permutation of a distinct word is distinct, by applying that permutation to the complete position list. `slab_perm` then preserves the original lower and upper time inequalities, since list membership is unchanged.

For valid slab words `v,w` of the same width with `List.Perm v w`, equation (1.2) and the original symmetric hierarchy law give

\[
A.\mathrm{place}\ d\ v=A.\mathrm{place}\ d\ w.
\tag{2.1}
\]

The list permutation acts only on the complete middle word; both complete exterior words are retained. `matrix_ext` turns the resulting equalities of full expectations into (2.1). This is `place_perm`.

The source-defined bounded complex-linear operator-space map is `compressL V`. Its exact action, with the original `V.D` and its original maps, is

\[
(\mathrm{compressL}\ V)(U)(x)
=V.D.\mathrm{orthogonalProjectionOnto}\bigl(U(x.\mathrm{val})\bigr),
\qquad x:V.D.
\tag{2.2}
\]

Its domain is all of `V.H.Op`, and its codomain is the original `V.VacuumOp`. This is the existing operation defining the slab elements of the original algebra; no new operator choice is introduced here.

Let `hp` and `hq` be the source proofs of distinctness of `v` and `w`. For the canonical whole-word elements `M A v hp` and `M A w hq`, the source chooses one valid shift and width for `v`. The same shift applied to `w` preserves the list permutation, and `slab_perm` supplies the same valid width. `Ground.overline` identifies each independently defined `M` with its value in this common slab. Applying the same map (2.2) to (2.1) proves

\[
\boxed{
\mathrm{List.Perm}\ v\ w
\Longrightarrow M\ A\ v\ hp=M\ A\ w\ hq.
}
\tag{2.3}
\]

This is `perm_m`. The chosen `hp,hq` are proofs of the original distinctness predicates; equality does not require the initial choices hidden in the definitions of the two `M` values to coincide. The all-placement identity `Ground.overline` is an explicit upstream input. [Canonical complete-word placement][compress]

## 3. Translation, empty word and adjoint identities

For a fixed translation `x`, the source `offset_m` first places `carry v x` in a valid slab using a further shift `s`. The whole-word translation law is

\[
\mathrm{carry}(\mathrm{carry}\ v\ x)\ s
=\mathrm{carry}\ v\ (x+s).
\tag{3.1}
\]

Using these same full words, `Ground.overline` reads both canonical elements in that common slab. The operator values are identical, giving

\[
M\ A\ v\ h
=M\ A\bigl(\mathrm{carry}\ v\ x\bigr)\bigl(\mathrm{still}\ h\ x\bigr).
\tag{3.2}
\]

For the empty word, `vacant_m` uses the valid width `1` and `Ground.spots`. `A.blank` identifies the empty slab operator with `V.flow.E 1`. Every `x : V.D` is fixed by that same heat semigroup. Thus

\[
\begin{aligned}
A.\mathrm{atom}\ []\ 1\ x
&=V.D.\mathrm{orthogonalProjectionOnto}
       \bigl(V.\mathrm{flow.E}\ 1\ x.\mathrm{val}\bigr)\\
&=V.D.\mathrm{orthogonalProjectionOnto}(x.\mathrm{val})\\
&=x.
\end{aligned}
\tag{3.3}
\]

`Ground.spots` therefore gives the literal source conclusion
`M A [] (locations.mpr (by simp)) = 1`. The displayed proof argument is exactly the original empty-word distinctness proof.

For the adjoint identity, `opposite_m` places the original complete word `w` by a shift `s` in a slab of width `d`. Its source-local translation is

\[
u=\mathrm{Ortho.move}(\mathrm{Signed.reflect}\ \mathrm{timeAxis})\ s
       +(d:\mathbb R)\,\mathrm{basis}\ \mathrm{timeAxis}.
\]

The exact full-word relation is

\[
\mathrm{opposite}\ \mathrm{timeAxis}\ d\ (\mathrm{carry}\ w\ s)
=\mathrm{carry}\bigl(\mathrm{reflect}\ w\ \mathrm{timeAxis}\bigr)\ u.
\tag{3.4}
\]

`mirrorsSlab` makes the left side a valid slab word. The original `A.adjoints` identifies the adjoint of the full slab operator with that opposite word, using the hierarchy's translation-invariance law. The adjoints of the two original subspace maps in (2.2) exchange them in the required order. For the source proofs `h : distinct w` and `h' : distinct (reflect w timeAxis)`, applying `Ground.overline` at the two displayed placements gives

\[
\boxed{
\operatorname{star}(M\ A\ w\ h)
=M\ A\bigl(\mathrm{reflect}\ w\ \mathrm{timeAxis}\bigr)\ h'.
}
\tag{3.5}
\]

The reflected complete label tuple, its conjugation, the reversed full word and the reflected shift in (3.4) are all part of this identity.

## 4. A distinguished insertion with both exterior words retained

The source `front_matrix` fixes a point `x`, a raw token `a`, a tail word `w` and an actual slab proof for `(x,a)::w`. For arbitrary complete positive words `p,q`, its literal local remaining word is

\[
r=\mathrm{reflect}\ p.\mathrm{val}\ \mathrm{timeAxis}
      \mathbin{++}\mathrm{linked}\ \mathrm{timeAxis}\ d\ w\ q.\mathrm{val}.
\tag{4.1}
\]

The full expectation in (1.2) contains this same `r` and the distinguished insertion `(x,a)` inside its middle word. The source `List.perm_middle` moves that insertion to the front of the entire combined word. Distinctness of the original combined word is proved before this permutation; `Ward.disjoint_table` then gives

\[
\mathrm{Points.cons}\ x\ (\mathrm{positions}\ r)
\in\mathrm{conf}(r.\mathrm{length}+1).
\]

The exact resulting identity is

\[
\begin{aligned}
&\left\langle V.\mathrm{GNS.plant}\ p,
 A.\mathrm{place}\ d\ ((x,a)::w)\,(V.\mathrm{GNS.plant}\ q)\right\rangle\\
&\quad=
S.\mathrm{read}\bigl(\mathrm{Points.cons}\ x\ (\mathrm{positions}\ r)\bigr)
             \bigl(\mathrm{Fin.cons}\ a\ (\mathrm{tokens}\ r)\bigr).
\end{aligned}
\tag{4.2}
\]

The token `a` in (4.2) is the original unreflected distinguished insertion. No extra complex conjugation appears on it: this operator insertion is in the second inner-product entry. The complete reflected first exterior remains inside `r`. [Original front-word identities][ward]

If `a = L.one k` at the original grade `k`, the original `S.Basic.unital` law removes this one unit token from (4.2). `slab_tail` provides the original valid slab proof for `w`. Applying (1.2) and `matrix_ext` yields

\[
A.\mathrm{place}\ d\ ((x,L.\mathrm{one}\ k)::w)
=A.\mathrm{place}\ d\ w.
\tag{4.3}
\]

For the canonical word elements, choose one shift and width for the longer word, retain the same shift and width for its tail, and apply (2.2) to (4.3). This proves `m_one_cons`:

\[
M\ A\ ((x,L.\mathrm{one}\ k)::w)\ h
=M\ A\ w\ hp,
\tag{4.4}
\]

where `h` and `hp` are the source proofs of distinctness of the complete longer word and its tail. The source `unital_m` uses `List.ofFn_succ` to identify the realized word with this exact first-insertion form, and its tail with `realize v (Points.tail x)`. This supplies `Theme.unital` on the full original point and label tuples.

## 5. Exact linearity through the original all-exterior class

The proof uses the original objects of [Euclid/Null.lean][null]. An `Exterior L` records an arbitrary finite exterior token tuple, all its positions together with the distinguished position, and distinctness of the complete configuration. `S.replies k` is the complex-linear map sending a raw reference to its complete one-head read against **every** such exterior. Its kernel is `S.null k`.

The source `S.Field k` is the quotient `L.Ref k / S.null k`; the literal source name `S.project k` denotes its quotient-class map. The source has already supplied a linear representative section with

\[
S.\mathrm{project}\ k\bigl(S.\mathrm{representative}\ k\ y\bigr)=y.
\tag{5.1}
\]

The original `S.spectra k` is the descended complex-linear reply map, with

\[
S.\mathrm{spectra}\ k\bigl(S.\mathrm{project}\ k\ b\bigr)
=S.\mathrm{replies}\ k\ b.
\tag{5.2}
\]

Only these original maps and their equalities are used here. In particular, equality of classes means equality against all the original separated exteriors, with no degree cap on the exterior.

Fix the full point and tail data of `place_linear_front`, and assume that the same `d` is a valid slab width for every raw head reference `b : L.Ref k`. The source-local operator family is

\[
T(b)=A.\mathrm{place}\ d\ ((x,\langle k,b\rangle)::w).
\]

For any fixed complete `p,q`, equation (4.2) gives one `z : Exterior L` such that

\[
\forall b,\qquad
\left\langle V.\mathrm{GNS.plant}\ p,T(b)(V.\mathrm{GNS.plant}\ q)\right\rangle
=S.\mathrm{spectra}\ k\bigl(S.\mathrm{project}\ k\ b\bigr)(z).
\tag{5.3}
\]

This same exterior `z` works for every `b`: its complete points and remaining tokens do not change with the head reference. The source constructs its distinctness proof using the raw head reference zero; distinctness itself depends only on positions.

The source now defines its local `f(y) = T(S.representative k y)`. Substitution of (5.1) into (5.3) gives

\[
\left\langle V.\mathrm{GNS.plant}\ p,f(y)(V.\mathrm{GNS.plant}\ q)\right\rangle
=S.\mathrm{spectra}\ k\ y\ z.
\tag{5.4}
\]

Since `S.spectra k` is complex linear, for arbitrary `y,y'` and `c : ℂ`,

\[
\begin{aligned}
S.\mathrm{spectra}\ k\ (y+y')\ z
&=S.\mathrm{spectra}\ k\ y\ z+S.\mathrm{spectra}\ k\ y'\ z,\\
S.\mathrm{spectra}\ k\ (c\,y)\ z
&=c\,S.\mathrm{spectra}\ k\ y\ z.
\end{aligned}
\tag{5.5}
\]

Linearity of the second inner-product entry makes the right sides exactly the matrix elements of `f(y)+f(y')` and `c • f(y)`. Applying `matrix_ext` to (5.4)–(5.5) proves that `f` is a complex-linear map into the **whole** bounded-operator space. Applying (5.1) once more to the class of an arbitrary `b` gives the source's exact `place_linear_front` conclusion:

\[
\boxed{
\exists B:\mathrm{LinearMap}\ \mathbb C\ (S.\mathrm{Field}\ k)\ V.H.\mathrm{Op},
\quad
\forall b,\quad T(b)=B(S.\mathrm{project}\ k\ b).
}
\tag{5.6}
\]

Here `LinearMap ℂ` is algebraic complex linearity, exactly the source's `→ₗ[ℂ]`. A boundedness claim for this parameter map is not needed by the proof.

For `m_linear_front`, the source `h` is a family of proofs that `((x,⟨k,b⟩)::w)` is distinct for every `b`. Choose one valid shift and slab width for the word with the raw head reference zero. That same shift and width works for every `b`, because the point tuple is unchanged. Equation (5.6), followed by the original map `compressL V`, gives the same linear dependence for the underlying values of the canonical elements `M`.

The range is contained in `A.algebra`: every `y : S.Field k` has a raw preimage by `S.onto`, and the value on that preimage is the actual canonical element `M A ((x,⟨k,b⟩)::w) (h b)`, already in the algebra. The source `codRestrict` therefore gives the exact conclusion

\[
\boxed{
\begin{gathered}
\exists B:\mathrm{LinearMap}\ \mathbb C\ (S.\mathrm{Field}\ k)
                                          A.\mathrm{algebra},\\
\forall b,\quad
M\ A\ ((x,\langle k,b\rangle)::w)\ (h\ b)
=B(S.\mathrm{project}\ k\ b).
\end{gathered}
}
\tag{5.7}
\]

The proof uses the same chamber and the same whole operators throughout. It does not apply a character, require commutativity, or infer linearity from vacuum expectations alone.

## 6. Every position, complete multilinearity and simultaneous class equality

The source `depot` is the actual full-word element at `x ∈ conf n`, and zero off `conf n`, as defined in `Bid.Phase`. Fix its caps `p`, complete raw tuple `t` and one insertion index `i : Fin n`.

If `x` lies off `conf n`, `depot_update` takes the zero linear map. If `n=0`, there is no such index `i`. In the remaining source case, write the arity as `n+1` and use the literal index permutation `σ = Equiv.swap 0 i`. It satisfies

\[
\sigma(0)=i,\qquad
\forall j:\mathrm{Fin}\ n,\quad\sigma(j.\mathrm{succ})\ne i.
\tag{6.1}
\]

The source local `f(z)(j) = (x(j),⟨p(j),z(j)⟩)` records the whole plant, with both its original position and full raw token. Its source tail is

\[
r=\mathrm{List.ofFn}\bigl(j\mapsto f(t)(\sigma(j.\mathrm{succ}))\bigr).
\tag{6.2}
\]

Replacing the raw reference at index `i` does not change any entry of (6.2), by (6.1). Thus the original realized word with tuple `update t i b` is a list permutation of

\[
(x(i),\langle p(i),b\rangle)::r.
\tag{6.3}
\]

Its complete point tuple remains distinct. Applying (2.3) and then (5.7) gives the exact arbitrary-position statement

\[
\begin{gathered}
\exists B:\mathrm{LinearMap}\ \mathbb C
             (S.\mathrm{Field}(p(i)))\ A.\mathrm{algebra},\\
\forall b,\quad
\mathrm{depot}\ V\ A\ x\ p\ (\mathrm{update}\ t\ i\ b)
=B\bigl(S.\mathrm{project}(p(i))\ b\bigr).
\end{gathered}
\tag{6.4}
\]

`array_m` now defines the multilinear map by its exact values `v ↦ depot V A x p v`. For the update-addition clause, the source variables `b,c` are raw references at the same grade. Equation (6.4) gives

\[
\begin{aligned}
&\mathrm{depot}\ V\ A\ x\ p\ (\mathrm{update}\ t\ i\ (b+c))\\
&=B\bigl(S.\mathrm{project}(p(i))(b+c)\bigr)\\
&=B\bigl(S.\mathrm{project}(p(i))b+S.\mathrm{project}(p(i))c\bigr)\\
&=\mathrm{depot}\ V\ A\ x\ p\ (\mathrm{update}\ t\ i\ b)
 +\mathrm{depot}\ V\ A\ x\ p\ (\mathrm{update}\ t\ i\ c).
\end{aligned}
\tag{6.5}
\]

For the separate update-scalar clause, the source `c` is a complex scalar and `b` is a raw reference. The computation is

\[
\begin{aligned}
&\mathrm{depot}\ V\ A\ x\ p\ (\mathrm{update}\ t\ i\ (c\,b))\\
&=B\bigl(c\,S.\mathrm{project}(p(i))b\bigr)\\
&=c\,\mathrm{depot}\ V\ A\ x\ p\ (\mathrm{update}\ t\ i\ b).
\end{aligned}
\tag{6.6}
\]

This constructs `Theme.array` for the complete original word, at every arity and every caps tuple, including the source's off-configuration convention.

For `pins_m`, suppose two complete raw tuples `v,w` obey the source's equality at every original grade,

\[
\forall i,\qquad
S.\mathrm{project}(p(i))(v(i))
=S.\mathrm{project}(p(i))(w(i)).
\tag{6.7}
\]

The source-local `t(s)` uses `v(i)` on a finite index set `s` and `w(i)` outside `s`. Initially `t(∅)=w`. When a new index `i` is inserted into `s`, the two tuples differ only by the replacement `w(i) ↦ v(i)`. Equation (6.4) and (6.7) make their entire `depot` values equal. Finite-set induction reaches the whole index set, where `t(univ)=v`, and proves

\[
\boxed{\mathrm{depot}\ V\ A\ x\ p\ v
       =\mathrm{depot}\ V\ A\ x\ p\ w.}
\tag{6.8}
\]

This is `Theme.pins`. It uses the actual all-exterior equivalence at every slot and retains the complete word on both sides.

## 7. One fixed shift and one fixed width give local operator-norm smoothness

The analytic input used by `steep_m` is exactly `A.Laws D.regular`:

\[
\mathrm{ContDiffOn}\ \mathbb R\ \infty
 \bigl(x\mapsto A.\mathrm{place}\ d\ (\mathrm{realize}\ v\ x)\bigr)
 \{x\mid\mathrm{Slab}\ \mathrm{timeAxis}\ d\ (\mathrm{realize}\ v\ x)\}.
\tag{7.1}
\]

This is smoothness into the full normed bounded-operator space. The source B03 does not manufacture (7.1) from scalar matrix-element smoothness. The actual B02 supplier remains an explicit upstream analytic proof.

For fixed complete labels `v` and `0 < d`, the source `slab_open` proves the exact equality

\[
\begin{aligned}
&\{x\mid\mathrm{Slab}\ \mathrm{timeAxis}\ d\ (\mathrm{realize}\ v\ x)\}\\
&\quad=\mathrm{conf}\ n
 \cap\bigcap_{i:\mathrm{Fin}\ n}
     \{x\mid 0<x(i)(\mathrm{timeAxis})<(d:\mathbb R)\}.
\end{aligned}
\tag{7.2}
\]

The original `conf_open` and the finitely many open time inequalities make this set open. The lower and upper inequalities are strict throughout this step.

Fix `x ∈ conf n`. The source `Spread.Resolution.place_exists` supplies a shift `s`, a width `d` and a proof of `Slab timeAxis d (carry (realize v x) s)` for the entire translated word. In the rest of this local proof, **both** `s` and `d` stay fixed. The literal source translation is

\[
\mathrm{tr}(y)=\mathrm{Points.across}\ s\ y
             =y+\mathrm{points}(i\mapsto s).
\tag{7.3}
\]

It is a smooth affine map. `carried_realization` is the exact complete-word identity

\[
\mathrm{carry}(\mathrm{realize}\ v\ y)\ s
=\mathrm{realize}\ v\ (\mathrm{tr}(y)).
\tag{7.4}
\]

Let `e` be the source open slab set in (7.2). The chosen validity gives `tr(x) ∈ e`. Equation (7.1), the openness of `e`, and (7.3) show that the source-local function

\[
f(y)=(\mathrm{compressL}\ V)
       \bigl(A.\mathrm{place}\ d\ (\mathrm{realize}\ v\ (\mathrm{tr}(y)))\bigr)
\tag{7.5}
\]

is smooth in operator norm at `x`. The map `compressL V` is bounded complex linear by its original definition, hence complex smooth and real smooth after restricting scalars. All these compositions keep the same original operator spaces.

Because `conf n` and `tr⁻¹(e)` are open neighborhoods of `x`, every sufficiently nearby `y` satisfies both `y ∈ conf n` and `tr(y) ∈ e`. For those `y`, `Ground.overline` applies at the **same fixed** shift and width. By (7.4),

\[
\begin{aligned}
&\bigl(\mathrm{depot}\ V\ A\ y
   (i\mapsto(v(i)).1)\ (i\mapsto(v(i)).2)\bigr).\mathrm{val}\\
&\quad=(\mathrm{compressL}\ V)
        \bigl(A.\mathrm{place}\ d\ (\mathrm{carry}(\mathrm{realize}\ v\ y)\ s)\bigr)\\
&\quad=f(y).
\end{aligned}
\tag{7.6}
\]

The locally equal functions have the same smoothness at `x`. Since `x` was an arbitrary point of `conf n`, this proves `Theme.steep`:

\[
\boxed{
\mathrm{ContDiffOn}\ \mathbb R\ \infty
\left(y\mapsto
\bigl(\mathrm{depot}\ V\ A\ y
 (i\mapsto(v(i)).1)\ (i\mapsto(v(i)).2)\bigr).\mathrm{val}\right)
(\mathrm{conf}\ n).
}
\tag{7.7}
\]

No derivative of a placement-choice function occurs. The proof concerns the distinct-point domain only; the zero convention outside that domain is not asserted smooth through collisions.

## 8. The actual Theme constructor and its consumers

The eight fields of `Theme V A` are supplied by the original `Work.B03.answer` as follows.

| Theme field | Actual source proof | Result on the same complete-word operators |
|---|---|---|
| `vacant` | `vacant_m` | Empty canonical word equals the algebra identity |
| `array` | `array_m` | Full multilinear raw-tuple map at every fixed position tuple |
| `unital` | `unital_m` | Actual unit insertion is removed at distinct positions |
| `changes` | `perm_m` | Complete-word permutation equality |
| `offsets` | `offset_m` | Translation equality for the entire word |
| `steep` | `steep_m` | Full operator-norm smoothness on configuration space |
| `opposite` | `opposite_m` | Adjoint equals the fully reflected complete word |
| `pins` | `pins_m` | Equality for every-slot all-exterior class equality |

`Bid.Looms` applies its B03 argument to the actual unselected hierarchy, chamber, slab family, `Steady` and slab laws. Its resulting `Theme` is then passed to the original B12 norm-density producer and the later all-character table suppliers. `Next.Phase.vacuum` binds that B03 argument to this exact `Work.B03.answer`. The construction of the compact representing measure and the subsequent B14 heat-selection argument use their separately reconstructed suppliers. [Original contract][bid] · [Actual assembly][market] · [Concrete original binding][assembly]

## 9. Explicit boundaries and recorded verification

The original chamber and bounded slab family, their dense Gram span, `Steady V`, and the full `Ground.overline`/`spots` placement identities are supplied. B03's norm-smoothness conclusion requires the original `A.Laws D.regular`, supplied by B02; that analytic proof is not reproduced here. The existing all-exterior quotient, its representative section and reply-map identities are retained exactly from `Euclid.Null`. Generic continuous-linear operator composition, finite linear combinations, dense equalizers and smooth composition are standard library inputs.

This unit reconstructs the complete B03 producer under those hypotheses. It does not assert a new commutativity theorem, phase-uniqueness input, mass gap, component-field expansion, or a selected-phase periodic-cutoff limit.

`word_theme_producer_source_registry.json` records exact source paths, literal tokens and lines, whole-file hashes, archive comparisons, inspected proof bodies, supplier references and the retained inputs. Its checker is lexical, not a Lean elaborator or mathematical proof checker; it does not authenticate remote Git history. The original full source replay and its queued formal audits remain separate acceptance gates.

[b03]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B03.lean
[gram]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Hilbert/Kolmogorov.lean
[slabs]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Slabs.lean
[words]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Words.lean
[compress]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ground/Compress.lean
[ward]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ward/Plants.lean
[null]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Null.lean
[bid]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Phase.lean
[market]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Market.lean
[assembly]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/PHASE/Assembly.lean
