# The actual compact character space and its faithful probability measure

Task: [#112, october-pure-reproduction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112). Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `pure_ym_replay`. Date: 25 November 2026. Project input: `682f6360f0271a86f725d44f710d76970e974520`. Source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, `submissions/openai-20261028/`.

This unit derives the measure-bearing part of `YM.OS.Ground.resolution`: the actual character space, its compatible metric, the vector-state measure, normalization, the separating-vacuum argument and full support. The complete source operators and words remain the objects of the argument. Commutativity, the dense vacuum orbit, norm separability, and the whole-word receiving interface are named inputs at the boundary specified below. The registry authenticates source identity and declaration locations; it does not execute Lean.

## 1. The algebra and the vacuum are the source objects

The local names `S`, `V` and `P` are those of `Ground.resolution`: `S` is the original limiting table, `V : Chamber S timeAxis` its chamber, and `P : Spread V` its slab-operator family. The chamber's `V.D` is the closed subspace fixed by its time semigroup, and `V.VacuumOp` is the complete space of bounded complex-linear operators on `V.D`.

The source retains every allowed complete word in its generators:

\[
\begin{aligned}
P.\mathrm{generators}
&=\left\{P.\mathrm{atom}(w,d):
 w\text{ is a complete source word},\ d\in\mathbb R_{\ge0},\quad
 \mathrm{Slab}(\mathrm{timeAxis},d,w)\right\},\\
P.\mathrm{algebra}
&=\overline{\mathrm{StarAlgebra.adjoin}
  (\mathbb C,P.\mathrm{generators})}^{\,\|\cdot\|}.
\end{aligned}
\]

Here `P.atom` is the source's bounded operator on `V.D` from `Phase/Mixture.lean`; its construction from the chamber is retained as an input to this unit. The bar in the second line is operator-norm closure. For every displayed slab, `P.slot w d h` is that same operator as an element of `P.algebra`, with `h` its slab proof. The underlying operator is written `p.val` when `p : P.algebra`. Multiplication is operator composition and the star operation is the Hilbert adjoint. All algebra arguments below concern entire operators on the source's `V.D`. [Actual algebra and slots][mixture]

The source vacuum is `V.omega0`, the chamber's empty-word vector regarded in `V.D`. The source's complex inner product is linear in its second entry. Empty-word normalization gives the exact calculation

\[
\begin{aligned}
\|V.\mathrm{omega0}\|^2
&=\|V.\mathrm{GNS.plant}(\mathrm{air}(\mathrm{timeAxis}))\|^2\\
&=\operatorname{Re}\left\langle
 V.\mathrm{GNS.plant}(\mathrm{air}(\mathrm{timeAxis})),
 V.\mathrm{GNS.plant}(\mathrm{air}(\mathrm{timeAxis}))
 \right\rangle\\
&=\operatorname{Re}S.\mathrm{gram}
 (\mathrm{timeAxis},[],[])\\
&=1,
\qquad \|V.\mathrm{omega0}\|=1.
\end{aligned}
\]

The last equality uses `S.Basic.trivial`, supplied by `S.Hierarchy.laws`; this is the proof of `nil_norm` used by `Ground.resolution`. [Empty-word norm][schwinger]

The following suppliers remain explicit inputs to this bounded unit:

| Exact input used below | Source producer and its scope |
|---|---|
| Every ground vector is fixed by transverse translations, `Steady V` | `Ground.inert`, using the same `S.Hierarchy` and the full oriented rotation law. |
| `p * q = q * p` for all `p q : P.algebra` | `Ground.adjunction`, via the separated-word moment limits and operator identities in `Ground/Permute.lean`. Its full commutativity proof is outside this unit. |
| `DenseRange (fun p : P.algebra => p.val V.omega0)` | `Ground.full`, using the same chamber's dense word-vector span and the complete slab operators. Its upstream chamber construction is retained as an input. |
| A sequence `u : ℕ → P.algebra` with `DenseRange u` | `Work.B12.answer`, passed by `Bid.Looms` to `Stall.characters`. This is norm separability of this algebra; its generator analysis is outside this unit. |
| Complete-word identities of the receiving phase tables | `Work.B07.state_expect/state_receives`, with `Ground.overline`. The source's `Theme` and its supplying slab estimates remain inputs. |

These are proof-producing declarations in the pinned source. Recording their names here does not independently reproduce their transitive analytic inputs. [Ground invariance][ground-inert] · [Commutativity][commutativity] · [Dense vacuum orbit][compress] · [Norm separability][separability] · [Actual assembly][market]

## 2. The compact spectrum and all of its characters

The closed algebra inherits its complex C-star algebra structure from `V.VacuumOp`; `Ground.resolution` supplies multiplication commutativity with `Ground.adjunction`. The source abbreviation is

\[
\mathrm{Ground.Theta}\,(X:=P.\mathrm{algebra})
=\mathrm{characterSpace}(\mathbb C,P.\mathrm{algebra}).
\]

A point of this space is a complex character of the entire algebra. The pinned Mathlib theorem `gelfandStarTransform` is a unital star-algebra equivalence onto all continuous complex-valued functions on this compact Hausdorff space:

\[
\mathrm{gelfandStarTransform}(P.\mathrm{algebra}):
P.\mathrm{algebra}
\simeq_{\mathbb C}^{*}
C\!\left(\mathrm{characterSpace}(\mathbb C,P.\mathrm{algebra}),\mathbb C\right).
\]

The symbol `≃*` here states complex linearity, multiplication, identity and adjoint preservation in both directions. Surjectivity onto the full continuous-function algebra is needed in the full-support argument below. This standard Gelfand theorem is an imported theorem at the pinned Mathlib revision, not reproved in this unit. [Pinned Gelfand equivalence][gelfand]

`Ground.view` is exactly evaluation of this transform:

\[
\begin{aligned}
\mathrm{Ground.view}(x)
&=\mathrm{ContinuousMap.evalStarAlgHom}(x)
 \circ\mathrm{gelfandStarTransform}(P.\mathrm{algebra}),\\
\mathrm{Ground.view}(x)(p)&=x(p).
\end{aligned}
\]

If `Ground.view x = Ground.view y`, the last equality gives `x(p)=y(p)` for every complete algebra element `p`, so `x=y`. Conversely, the algebra-homomorphism underlying any unital star-algebra homomorphism `P.algebra →⋆ₐ[ℂ] ℂ` has a corresponding point of `characterSpace` by `CharacterSpace.equivAlgHom`; equality on every `p` identifies its `Ground.view` with the original star-algebra homomorphism. This is precisely `Ground.bij`.

The source separately proves both continuities:

\[
p\longmapsto\mathrm{Ground.view}(x)(p)
\quad\text{is continuous for each }x,
\]

\[
x\longmapsto\mathrm{Ground.view}(x)(p)
\quad\text{is continuous for each }p.
\]

They are `Ground.view_cont` and `Ground.mark_cont`, respectively. The first is continuity of the character functional; the second is continuity of its Gelfand transform. [Actual characters and continuity][spectrum]

## 3. Why this actual compact space is metrizable

Use the source's supplied norm-dense sequence `u : ℕ → P.algebra`. The map used in `Ground.tiny` is

\[
x\longmapsto
\bigl(\mathrm{Ground.view}(x)(u(i))\bigr)_{i\in\mathbb N}
\in\mathbb C^{\mathbb N}.
\]

Every coordinate is continuous by `Ground.mark_cont`. If two such sequences agree, the two continuous characters agree on `range u`. Density and continuity extend the equality to every `p : P.algebra`, and `Ground.bij` gives equality of the two points. Thus this is a continuous injection from the compact character space into the Hausdorff countable product `ℂ^ℕ`. It is a closed embedding. The countable product is metrizable, so the character space is metrizable with its existing topology.

The source chooses the compatible metric by `metrizableSpaceMetric` and equips the space with its Borel sigma algebra. Its compact topology and the complete set of characters have been preserved. The only separability input in this step is the displayed dense sequence in the actual operator algebra. [Metric construction][spectrum]

## 4. The representing measure is constructed from the actual vector state

This subsection uses the literal local names of `YM/Compact/State.lean`: `X` is a compact Hausdorff space with its Borel sigma algebra, `H` a complex Hilbert space, `A : C(X,ℂ) →⋆ₐ[ℂ] H.Op` a unital star-algebra representation, and `v : H` its vector. For a real continuous function, `Rep.insert` is its inclusion as a complex continuous function. The source functionals are

\[
\mathrm{Rep.\Lambda}(A,v)(f)=\langle v,A(f)v\rangle,
\]

\[
\mathrm{Rep.\Lambda_0}(A,v)(u)
=\operatorname{Re}\langle v,A(\mathrm{Rep.insert}(u))v\rangle.
\]

For real `u`, the operator `A (Rep.insert u)` is self-adjoint. Therefore

\[
\begin{aligned}
\overline{\langle v,A(\mathrm{Rep.insert}(u))v\rangle}
&=\langle A(\mathrm{Rep.insert}(u))v,v\rangle\\
&=\langle v,A(\mathrm{Rep.insert}(u))v\rangle.
\end{aligned}
\]

This proves that the real part in `Rep.Λ₀` recovers the whole vector-state value on real functions.

If `u(x) ≥ 0` for every `x`, continuity of the square root gives the continuous function `Rep.insert (fun x => sqrt (u x))`. The pointwise identity is exact:

\[
\mathrm{Rep.insert}(u)
=\operatorname{star}\!\left(\mathrm{Rep.insert}(\sqrt u)\right)
 \mathrm{Rep.insert}(\sqrt u).
\]

Adjoint preservation and the inner-product convention give

\[
\begin{aligned}
\mathrm{Rep.\Lambda_0}(A,v)(u)
&=\operatorname{Re}\left\langle v,
 A(\mathrm{Rep.insert}(\sqrt u))^{*}
 A(\mathrm{Rep.insert}(\sqrt u))v\right\rangle\\
&=\left\|A(\mathrm{Rep.insert}(\sqrt u))v\right\|^2
\ge0.
\end{aligned}
\]

These are `Rep.real`, `Rep.squares` and `Rep.positive`. Consequently `Rep.Λ₀` restricts to the positive real-linear functional named `Rep.Lambda` on real compactly supported continuous functions. The source measure is defined by

\[
\boxed{\displaystyle
\mathrm{Rep.sees}(A,v)
=\mathrm{RealRMK.rieszMeasure}(\mathrm{Rep.Lambda}(A,v)).}
\]

The pinned Riesz–Markov–Kakutani theorem supplies a regular Borel measure. On this compact space the measure is finite, and every continuous function has compact support. Its defining real integral identity is

\[
\int_X u(x)\,d\mathrm{Rep.sees}(A,v)(x)
=\mathrm{Rep.\Lambda_0}(A,v)(u).
\]

For complex `f`, use its exact decomposition `f = Rep.insert (Re f) + I • Rep.insert (Im f)`. Here `Re f` and `Im f` mean the pointwise real and imaginary parts, and real functional values are included in the complex numbers in the next display. Both terms are integrable, and complex linearity gives

\[
\begin{aligned}
\int_X f(x)\,d\mathrm{Rep.sees}(A,v)(x)
&=\mathrm{Rep.\Lambda_0}(A,v)(\operatorname{Re}f)
 +i\,\mathrm{Rep.\Lambda_0}(A,v)(\operatorname{Im}f)\\
&=\mathrm{Rep.\Lambda}(A,v)(f)\\
&=\langle v,A(f)v\rangle.
\end{aligned}
\]

This is the source theorem `Rep.pairings`. The measure and its representation identity have been obtained from the positive vector functional. [Vector state and measure][state] · [Pinned real representation theorem][riesz]

## 5. Specialization to the complete ground algebra and exact normalization

In the source's private `receives_`, specialize its abstract algebra to `P.algebra`, its representation to the inclusion `P.algebra.subtype`, its Hilbert space to `V.D`, and its unit vector to `V.omega0`. The representation of continuous functions used there is exactly

\[
\bigl(P.\mathrm{algebra.subtype}\bigr)
\circ\bigl(\mathrm{gelfandStarTransform}(P.\mathrm{algebra})\bigr)^{-1}.
\]

The returned `Resolution`, named `U` in `Ground.resolution`, has

\[
\begin{aligned}
U.X
&=\mathrm{characterSpace}(\mathbb C,P.\mathrm{algebra}),\\
U.\mathrm{character}&=\mathrm{Ground.view},\\
U.\mu
&=\mathrm{Rep.sees}\!\left(
 P.\mathrm{algebra.subtype}\circ
 (\mathrm{gelfandStarTransform}(P.\mathrm{algebra}))^{-1},
 V.\mathrm{omega0}\right).
\end{aligned}
\]

For every full operator `p : P.algebra`, the inverse Gelfand map cancels its forward map. Substituting `gelfandStarTransform P.algebra p` in `Rep.pairings` gives

\[
\boxed{\displaystyle
\int_{U.X}U.\mathrm{character}(x)(p)\,dU.\mu(x)
=\langle V.\mathrm{omega0},p.\mathrm{val}(V.\mathrm{omega0})\rangle.}
\]

For the identity operator this becomes

\[
\begin{aligned}
(U.\mu).\mathrm{real}(\mathrm{Set.univ})
&=\int_{U.X}1\,dU.\mu\\
&=\|V.\mathrm{omega0}\|^2\\
&=1.
\end{aligned}
\]

Since the measure is finite, `isProbabilityMeasure_iff_real` gives `IsProbabilityMeasure U.μ`. This is an equality to one; the source does not insert a later normalization factor. [Actual specialization and normalization][spectrum] · [Measure mass formula][state]

## 6. The source vacuum separates the entire operator algebra

Take an arbitrary complete operator `p : P.algebra` and suppose

\[
p.\mathrm{val}(V.\mathrm{omega0})=0.
\]

For every `x : P.algebra`, multiplication commutativity yields

\[
\begin{aligned}
p.\mathrm{val}\bigl(x.\mathrm{val}(V.\mathrm{omega0})\bigr)
&=(p x).\mathrm{val}(V.\mathrm{omega0})\\
&=(x p).\mathrm{val}(V.\mathrm{omega0})\\
&=x.\mathrm{val}\bigl(p.\mathrm{val}(V.\mathrm{omega0})\bigr)\\
&=0.
\end{aligned}
\]

The set of vectors `x.val V.omega0` is dense in the full `V.D` by `Ground.full`. The continuous operator `p.val` therefore vanishes everywhere on `V.D`, so `p.val = 0` and then `p = 0`. This is `Ground.attains`; it derives the separating property from commutativity and the actual dense vacuum orbit.

The continuous-function representation in Section 5 has the corresponding property. If it sends `f` to an operator annihilating `V.omega0`, `Ground.attains` makes the inverse-Gelfand image of `f` zero. Applying the forward Gelfand equivalence then gives `f = 0`. This is the exact hypothesis passed to `Ground.supports`. [Separating-vacuum proof][spectrum]

## 7. Full support: the complete open-ball tent argument

The local names in `Ground.supports` are `D` for the compact metric space, `V : C(D,ℂ) →⋆ₐ[ℂ] H.Op` for its representation, and `v : H` for its vector. Its hypothesis is the separating property

\[
\forall f\in C(D,\mathbb C),\qquad V(f)v=0\Longrightarrow f=0.
\]

Let `U` be a nonempty open set and suppose `Rep.sees V v U = 0`. Choose the source's `x ∈ U` and `r > 0` with `Metric.ball x r ⊆ U`. The source's continuous complex-valued tent is

\[
f(i)=\bigl(\max\{0,r-\operatorname{dist}(i,x)\}:\mathbb C\bigr).
\]

For `i ∉ U`, the ball inclusion gives `dist(i,x) ≥ r`, hence `f(i)=0`. Because `U` has measure zero, `f=0` almost everywhere for `Rep.sees V v`. The exact norm identity following from `Rep.squares` and `Rep.pairings` is

\[
\begin{aligned}
\|V(f)v\|^2
&=\operatorname{Re}\langle v,V(\operatorname{star}(f)f)v\rangle\\
&=\int_D |f(i)|^2\,d\mathrm{Rep.sees}(V,v)(i)\\
&=0.
\end{aligned}
\]

Thus `V(f)v=0`. The separating hypothesis gives `f=0`, whereas at the chosen point

\[
f(x)=\bigl(\max\{0,r-0\}:\mathbb C\bigr)=r\ne0.
\]

This contradiction proves that every nonempty open set has positive measure, exactly `IsOpenPosMeasure`. The literal Lean proof expresses the same zero-norm step by the zero `L²` class `Rep.name (Rep.sees V v) f` and `Rep.reads`; `Rep.weight` proves the norm equality displayed above. The tentative open set is arbitrary, so the conclusion concerns the full character space. [Full-support tent proof][spectrum] · [Norm identity and its source implementation][borel]

## 8. All fields of `Resolution.Out` are accounted for

The actual constructor in `Ground.resolution` fills all seven fields:

| `Resolution.Out` field | Exact supplying argument |
|---|---|
| `abelian` | `Ground.adjunction`, retained at this unit's boundary. |
| `normalized` | `Rep.size`, `nil_norm`, and `isProbabilityMeasure_iff_real`; Section 5. |
| `support` | `Ground.attains`, inverse Gelfand equivalence, and `Ground.supports`; Sections 6–7. |
| `onto` | `Ground.bij`; Section 2. |
| `values` | `Ground.view_cont`; Section 2. |
| `weak` | `Ground.mark_cont`; Section 2. |
| `ground` | `Rep.pairings` after the exact Gelfand cancellation; Section 5. |

The same returned object already carries its compact compatible metric, Borel sigma algebra, measure and character map. The construction of these fields is the bounded result established here. [Complete constructor][spectrum]

## 9. Its whole-word meaning at the phase boundary

Assume the source's separate translation-invariance hypothesis `S.Homogeneous`. For the receiving tables `T : U.X → Table L`, `U.receives (T i) i` quantifies over every distinct complete word `w`, every translation `s`, and every admissible slab width `d`:

\[
(T(i)).\mathrm{expect}(w)
=U.\mathrm{character}(i)
 \bigl(P.\mathrm{slot}(\mathrm{carry}(w,s),d,h)\bigr),
\]

where `h` is the displayed slab condition on the translated whole word. `place_exists` supplies at least one such placement for every distinct word. With this placement fixed for all characters, the just-constructed measure gives

\[
\begin{aligned}
\int_{U.X}(T(i)).\mathrm{expect}(w)\,dU.\mu(i)
&=\int_{U.X}U.\mathrm{character}(i)
 \bigl(P.\mathrm{slot}(\mathrm{carry}(w,s),d,h)\bigr)\,dU.\mu(i)\\
&=\left\langle V.\mathrm{omega0},
 \bigl(P.\mathrm{slot}(\mathrm{carry}(w,s),d,h)\bigr).\mathrm{val}
 (V.\mathrm{omega0})\right\rangle\\
&=S.\mathrm{expect}(\mathrm{carry}(w,s))\\
&=S.\mathrm{expect}(w).
\end{aligned}
\]

The third line is `Spread.insertValue`; the fourth uses the original table's translation invariance. This is `Resolution.barycenter`. All operator and word arguments have been retained. [Receiving interface and barycenter][mixture]

The actual table supplier is `Work.B07.state`: it applies one character to `Theme.array` for the complete multilinear word. `state_expect` and `state_receives` connect it to the displayed interface. The remaining phase-hierarchy, common-countable-family and selected-vacuum arguments are subsequently assembled by `Bid.Looms` and `Org.Phase.Loom.cleanse`. Their full derivations, the physical slab estimates, and the original cutoff-to-table construction remain separate obligations. The formal replay is recorded independently under `../replay/`. [Whole-word supplier][state-table] · [Selection consumer][phase]

`Bid.Looms` is parameterized by `h : B07` and `m : B12`; the bindings to `Work.B07.answer` and `Work.B12.answer` occur in `Next.Phase.vacuum` and `Next.BOUNDARY.at_order`. The latter applies the same construction to `H.tables` and `H.basis`, calls `cleanse`, and places the resulting selection in `Spec.Final`. These actual assembly calls identify the suppliers used by the endpoint; the validity and construction of their `Grill`, `Seed`, `UV` and locality inputs remain outside this measure unit. [Actual answer bindings][phase-assembly] · [Final constructor using those bindings][boundary-assembly]

[mixture]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Phase/Mixture.lean
[schwinger]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Schwinger.lean
[spectrum]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Spectrum.lean
[state]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Compact/State.lean
[borel]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Compact/Borel.lean
[compress]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Compress.lean
[ground-inert]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Lean.lean
[commutativity]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Permute.lean
[separability]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/B12.lean
[state-table]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/B07.lean
[market]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Bid/Market.lean
[phase]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Org/Phase.lean
[phase-assembly]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/PHASE/Assembly.lean
[boundary-assembly]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/BOUNDARY/Assembly.lean
[gelfand]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/Analysis/CStarAlgebra/GelfandDuality.lean
[riesz]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/MeasureTheory/Integral/RieszMarkovKakutani/Real.lean
