# One common word horizon and almost-everywhere unique heat ground

Status: bounded reconstruction of the countable-horizon and heat-selection supplier used after the original compact-character resolution. The compact spectrum and representing measure are the already reconstructed inputs from `compact_character_measure_derivation.md`; their construction is not repeated here.

Committee source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, `submissions/openai-20261028`. Standalone comparison: `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

Author: ChatGPT, GPT-6 Astra Pro, `/root/pure_ym_replay`; human operator: Li Botao. Task: `october-pure-reproduction`, Issue 112. Project input: `682f6360f0271a86f725d44f710d76970e974520`.

The exact endpoint is `Cluster.lifts` followed by `Cluster.selects`: for a single family of chambers fixed before selection, unique heat ground holds for almost every character, and therefore at least one such character exists. No statement that every character has unique heat ground is made.

## 1. The common source family and the order of choices

The source `L` is the full register. For each natural arity `n`, `Caps n` is the source type `Fin n → ℕ`, and `L.Vector d` is the full tuple of raw references of the specified grades. Each original reference space `L.Ref (d i)` is finite dimensional over the complex numbers. The source keeps these spaces before any quotient belonging to an individual state.

Fix the original unselected table `S` with its `S.Hierarchy`, chamber `V : Chamber S timeAxis`, and slab family `P : Spread V`. The original `Steady V` is also supplied; section 7 identifies exactly where it enters. Let `R : P.Resolution` be the original compact metric character space with its probability measure `R.μ`, and let `R.Out` hold. Its character at `i : R.X` is the original star-algebra homomorphism

\[
R.\mathrm{character}\ i:P.\mathrm{algebra}\longrightarrow\mathbb C.
\]

The all-character family `T : R.X → Table L` must satisfy, for every `i`, the full hierarchy and the original `R.receives (T i) i` contract. The latter reads **complete words** as characters of their original whole-word algebra elements.

The source then fixes

\[
D(i):\mathrm{Chamber}\ (T(i))\ \mathrm{timeAxis}
\qquad\text{for every }i:R.X
\]

before selecting a character. The proof will construct one countable family of complete positive words whose linear span is dense in every `D(i)`. The family is not allowed to depend on a subsequently chosen character.

The original `omega0` is the normalized empty-word vector, as an element of the original heat-fixed space `D(i).D`. Its normalization follows from the arity-zero hierarchy law:

\[
\|D(i).\mathrm{omega0}\|=1.
\]

The source definition is

\[
D(i).\mathrm{UniqueHeat}
\Longleftrightarrow
\forall v:D(i).D,\ \exists z:\mathbb C,
\quad z\,D(i).\mathrm{omega0}=v.
\tag{1.1}
\]

This concerns the entire heat-fixed subspace of that chamber. It does not assert a positive spectral gap.

## 2. A parameter space independent of the character and hierarchy

The construction is [Work/B14.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B14.lean).

For a fixed original axis `a`, arity `n` and caps `d`, its source parameter space is

\[
\mathrm{Address}\ L\ a\ d
=\{x:\mathrm{Points}\ n\mid\mathrm{Pairing.single}\ x\ a\}
 \times L.\mathrm{Vector}\ d.
\tag{2.1}
\]

`Pairing.single x a` means that `x` is off all point diagonals and every point is strictly above the `a` plane. `mkFuture d` realizes the **entire** tuple of points and raw labels as a complete positive word:

\[
(\mathrm{mkFuture}\ d\ x).\mathrm{val}
=\mathrm{realize}
  \bigl(i\mapsto\langle d(i),x.2(i)\rangle\bigr)\ x.1.\mathrm{val}.
\tag{2.2}
\]

Every positive word is represented this way. In `addresses`, its arity is its actual length, its caps are the grades of its actual tokens, and its raw reference tuple is the actual token tuple. `rebuilt` gives exact equality with the starting word. This includes the empty word.

Each address space is separable: it is a subspace of the finite-dimensional point space, multiplied by a finite product of the finite-dimensional raw reference spaces. Neither the hierarchy `S` nor any character `i` appears in (2.1). Thus `exists_countable_dense` can be applied once to each `(n,d)` before any Schwinger space is supplied.

## 3. Continuity of the full plant map

For any `X : Schwinger S a`, the proof of `inner_plant_cont` uses the original full pairing identity in [Euclid/Pairing.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Pairing.lean):

\[
S.\mathrm{gram}\ a(\mathrm{realize}\ p\ x)(\mathrm{realize}\ q\ y)
=S.\mathrm{read}(\mathrm{closedUp}\ a\ x\ y)
                  (\mathrm{tied}\ p\ q\ a).
\tag{3.1}
\]

`closedUp` combines the reflected first point tuple with the second tuple using the original continuous linear pair isomorphism. `tied` applies `L.reflectedToken a` to the **entire first label tuple**, including its conjugation, and appends the second tuple. The source's symmetry law accounts for the reversal of the complete first word. Positivity puts the two point sets on opposite sides of the plane, so `Pairing.spans` proves that the combined tuple remains off all diagonals.

The source lemma `Work.B14.value_cont` supplies continuity of the full multilinear value under continuous changes of both positions and the full raw reference tuple, at fixed caps. Its exact hypothesis and conclusion are

\[
\begin{gathered}
S.\mathrm{Smooth},\quad
x:Y\to\mathrm{Points}\ n\text{ continuous},\quad
\forall y,\ x(y)\in\mathrm{conf}\ n,\\
v:Y\to L.\mathrm{Vector}\ d,\quad
\forall i,\ y\mapsto v(y)(i)\text{ continuous}\\
\Longrightarrow
y\mapsto S.\mathrm{value}\ d\ (x(y))\ (v(y))
\text{ continuous}.
\end{gathered}
\tag{3.2}
\]

This is an explicitly retained continuity supplier in this unit. Its source body was inspected; its finite-dimensional coefficient calculation is not rewritten here. The argument below uses the original complete multilinear value and does not introduce a field-coordinate decomposition.

Each reflected reference map is the source semilinear `L.adj`, a continuous finite-dimensional signed linear map after conjugation. Therefore (3.1)–(3.2) imply joint continuity of

\[
(x,y)\longmapsto
\left\langle X.\mathrm{plant}(\mathrm{mkFuture}\ d\ x),
              X.\mathrm{plant}(\mathrm{mkFuture}\ e\ y)\right\rangle.
\tag{3.3}
\]

The source `OS.ketC` converts these scalar pairings into Hilbert norm continuity. Its variables are a Hilbert-valued function `f` and a fixed parameter `u`. The exact calculation is

\[
\begin{aligned}
\|f(y)-f(u)\|^2
&=\operatorname{Re}\langle f(y),f(y)\rangle
 -\operatorname{Re}\langle f(y),f(u)\rangle\\
&\quad-\operatorname{Re}\langle f(u),f(y)\rangle
 +\operatorname{Re}\langle f(u),f(u)\rangle.
\end{aligned}
\]

Conjugate symmetry makes the two cross pairings continuous together. At `y = u`, this expression is zero; the continuous nonnegative square root gives `‖f(y)-f(u)‖ → 0`. Applying it to (3.3) proves `plant_cont` for each address space, on every Schwinger space with the stated symmetric smooth hierarchy.

## 4. One countable family spanning every such Schwinger space

The source-local `B n d` is the chosen countable dense subset of `Address L a d`. In `universal`, the source defines

\[
C=\bigcup_{n:\mathbb N}\ \bigcup_{d:\mathrm{Caps}\ n}
   \mathrm{mkFuture}\ d\ ''\ B\ n\ d.
\]

For each fixed finite `n`, the set of caps is countable. Hence `C` is countable. The proof inserts the original empty positive word `air a` to ensure a nonempty set and enumerates it by the source-local

\[
R:\mathbb N\to\mathrm{Future}\ L\ a,
\qquad
\operatorname{range}R=\{\mathrm{air}\ a\}\cup C.
\tag{4.1}
\]

The symbol `R` in this paragraph is the local word enumeration in `Work.B14.universal`; it is not the resolution of section 1.

After this choice, supply any `S`, its symmetry and smoothness, and any `X : Schwinger S a`. The source's `M` is the linear range of all finite combinations of the vectors `X.plant (R k)`. For a fixed `(n,d)`, the image of `B n d` under the continuous plant map lies in `M`. Density of `B n d` therefore gives

\[
\forall x:\mathrm{Address}\ L\ a\ d,
\quad X.\mathrm{plant}(\mathrm{mkFuture}\ d\ x)
\in\overline M.
\]

Every complete positive word has an address, so

\[
\operatorname{span}_{\mathbb C}
  (\operatorname{range}X.\mathrm{plant})
\subseteq\overline M.
\]

The left-hand span is dense by the original `Kernel.Gram.dense` field. Since `M` is a linear subspace and its closure is closed,

\[
\boxed{
\overline M=X.H.
}
\tag{4.2}
\]

The exact quantifier order of `universal` is therefore

\[
\boxed{
\exists R:\mathbb N\to\mathrm{Future}\ L\ a,\quad
\forall S,\ S.\mathrm{Symmetric}\to S.\mathrm{Smooth}\to
\forall X:\mathrm{Schwinger}\ S\ a,\quad
\mathrm{DenseRange}
 \left(\mathrm{Finsupp.linearCombination}\ \mathbb C
       (k\mapsto X.\mathrm{plant}(R(k)))\right).
}
\tag{4.3}
\]

It is the span of the plant vectors that is dense. No claim that their point set alone is dense is needed. The Hilbert spaces are not first assumed separable; (4.2) is proved from their actual Gram density and the common raw parameter spaces.

`Work.B14.answer` uses (4.3) with the original `C.book` and `timeAxis`, then specializes it to every hierarchy `p i` in the existing `Scripts` and every already chosen chamber `W i`. It supplies exactly the single common `Cluster.horizon` required by `Vendor.horizon`.

## 5. Heat norms as continuous scalar functions of the character

Return to the resolution `R`, family `T` and chosen chambers `D` of section 1. The remaining source is [Phase/Unique.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Phase/Unique.lean).

For one complete positive word `b`, `Cluster.amplitude V b` is the source's original image of `V.GNS.plant b` in `V.D`. This is the same original heat-limit vector used in the earlier units, with its value regarded in the heat-fixed subspace. The source `current` uses a natural time index `s`:

\[
\mathrm{current}\ S\ b\ s
=S.\mathrm{gram}\ \mathrm{timeAxis}
  (\mathrm{travel}\ b\ s).\mathrm{val}
  (\mathrm{travel}\ b\ s).\mathrm{val}.
\]

`magnitude` and `trail` give

\[
\mathrm{current}\ S\ b\ s
=\left(\|V.\mathrm{flow.E}\ s(V.\mathrm{GNS.plant}\ b)\|^2:\mathbb C\right),
\tag{5.1}
\]
\[
\mathrm{current}\ S\ b\ s
\longrightarrow
\left(\|\mathrm{amplitude}\ V\ b\|^2:\mathbb C\right)
\quad(s\to+\infty\text{ through }\mathbb N).
\tag{5.2}
\]

The natural-time subsequence is cofinal in the original nonnegative-real heat parameter, so (5.2) follows from `Core.emerges` on that same chamber.

For each fixed `s`, the complete Gram word is

\[
w=\mathrm{reflect}(\mathrm{travel}\ b\ s).\mathrm{val}
                       \ \mathrm{timeAxis}
  \mathbin{++}(\mathrm{travel}\ b\ s).\mathrm{val}.
\]

`twoSides` proves its distinctness. The full-word readback `track` identifies

\[
(T(i)).\mathrm{expect}\ w
=R.\mathrm{character}\ i(M\ P\ w\ h),
\]

where `h` is that original distinctness proof and `M P w h` is the original complete-word algebra element. `R.Out.weak` makes this scalar function continuous in `i`. The original barycenter identity applied to **this whole Gram word** gives `champ`:

\[
\begin{gathered}
i\longmapsto\mathrm{current}(T(i))\ b\ s
\text{ is continuous},\\
\int_{R.X}\mathrm{current}(T(i))\ b\ s\,dR.\mu(i)
=\mathrm{current}\ S\ b\ s.
\end{gathered}
\tag{5.3}
\]

No cross-character Hilbert bundle or measurability of the chamber choices is assumed. The scalar functions being integrated are fixed whole-word character evaluations.

## 6. The exact dominated-convergence calculation

The proof `exp_real` uses the source-local real functions

\[
w(i)=\|\mathrm{amplitude}(D(i))\ b\|^2,
\qquad
F(s)(i)=\operatorname{Re}(\mathrm{current}(T(i))\ b\ s).
\]

By (5.1), every value `F(s)(i)` is nonnegative. Heat norm monotonicity gives the same pointwise dominating function for every natural `s`:

\[
0\le F(s)(i)
=\|D(i).\mathrm{flow.E}\ s(D(i).\mathrm{GNS.plant}\ b)\|^2
\le F(0)(i).
\tag{6.1}
\]

The character space is compact and `R.μ` is a probability measure. Equation (5.3) makes `F(0)` continuous and hence integrable. Every `F(s)` is also continuous. The pointwise limit in (5.2) is exactly `w(i)`. This limit supplies the source's almost-everywhere strong measurability of `w`; the common domination supplies its finite integral. The original dominated-convergence theorem then gives

\[
\begin{aligned}
\int_{R.X}w(i)\,dR.\mu(i)
&=\lim_{s\to+\infty}
  \int_{R.X}F(s)(i)\,dR.\mu(i)\\
&=\lim_{s\to+\infty}
  \operatorname{Re}(\mathrm{current}\ S\ b\ s)\\
&=\|\mathrm{amplitude}\ V\ b\|^2.
\end{aligned}
\tag{6.2}
\]

The first equality is justified by (6.1); the second is exactly (5.3); the last uses the original unselected chamber's heat limit. No exchange of an unbounded family of word limits is used here: `b` is fixed throughout this step.

## 7. The second moment of the same whole-word character

For any original `u : P.algebra`, the source `at_M` applies the representing identity `R.Out.ground` to the full algebra product `star u * u`. Multiplicativity and preservation of the involution give

\[
R.\mathrm{character}\ i(\star u\,u)
=\overline{R.\mathrm{character}\ i(u)}\,
                R.\mathrm{character}\ i(u)
=\left(|R.\mathrm{character}\ i(u)|^2:\mathbb C\right).
\]

Thus, with the ordinary adjoint on the original bounded operators, the exact complex-valued equality is

\[
\begin{aligned}
\left(\int_{R.X}|R.\mathrm{character}\ i(u)|^2\,dR.\mu(i):\mathbb C\right)
&=\int_{R.X}R.\mathrm{character}\ i(\star u\,u)\,dR.\mu(i)\\
&=\langle V.\mathrm{omega0},u^*u\,V.\mathrm{omega0}\rangle\\
&=\left(\|u.\mathrm{val}\,V.\mathrm{omega0}\|^2:\mathbb C\right).
\end{aligned}
\tag{7.1}
\]

Injectivity of the real-to-complex embedding gives the corresponding equality of the real integral and the real squared norm. This is exactly `at_M`.

In `exp_real`, the source-local algebra element is

\[
k=M\ P\ b.\mathrm{val}\ b.\mathrm{property}.1.
\]

The full readback and `Ground.almost` give

\[
(T(i)).\mathrm{expect}\ b.\mathrm{val}
=R.\mathrm{character}\ i(k),
\qquad
k.\mathrm{val}\,V.\mathrm{omega0}
=\mathrm{amplitude}\ V\ b.
\tag{7.2}
\]

The second equality uses the original `Steady V`, whose producer is reconstructed in `slab_steady_producer_derivation.md`. It is the actual link between the unselected heat norm in (6.2) and the character second moment in (7.1).

## 8. Vanishing of the full Hilbert-vector defect almost everywhere

`Cluster.side` is the complete vacuum matrix element

\[
\langle D(i).\mathrm{omega0},
        \mathrm{amplitude}(D(i))\ b\rangle
=(T(i)).\mathrm{expect}\ b.\mathrm{val}.
\tag{8.1}
\]

Using the norm-one vacuum and an inner product linear in its second entry gives the exact `fits` identity:

\[
\begin{aligned}
&\left\|\mathrm{amplitude}(D(i))\ b
 -(T(i)).\mathrm{expect}\ b.\mathrm{val}\,
                         D(i).\mathrm{omega0}\right\|^2\\
&=\|\mathrm{amplitude}(D(i))\ b\|^2
  +|(T(i)).\mathrm{expect}\ b.\mathrm{val}|^2\\
&\quad-2\operatorname{Re}\left(
 (T(i)).\mathrm{expect}\ b.\mathrm{val}\,
 \overline{(T(i)).\mathrm{expect}\ b.\mathrm{val}}
\right)\\
&=\|\mathrm{amplitude}(D(i))\ b\|^2
  -|(T(i)).\mathrm{expect}\ b.\mathrm{val}|^2.
\end{aligned}
\tag{8.2}
\]

The source now defines its real defect function

\[
f(i)=w(i)-|R.\mathrm{character}\ i(k)|^2.
\]

Equations (7.2) and (8.2) show that `f(i) ≥ 0` at every character, since it is exactly the squared norm of the displayed full Hilbert-vector difference. The first term is integrable by (6.2); the second is integrable by continuity on the compact character space. Its integral is

\[
\begin{aligned}
\int_{R.X}f(i)\,dR.\mu(i)
&=\|\mathrm{amplitude}\ V\ b\|^2
 -\|k.\mathrm{val}\,V.\mathrm{omega0}\|^2\\
&=0.
\end{aligned}
\tag{8.3}
\]

A nonnegative integrable function with integral zero is zero almost everywhere. Therefore `exp_real` proves

\[
\boxed{
\text{for }R.\mu\text{-almost every }i,\quad
\mathrm{amplitude}(D(i))\ b
=(T(i)).\mathrm{expect}\ b.\mathrm{val}\,
                         D(i).\mathrm{omega0}.
}
\tag{8.4}
\]

This is proved separately for each complete positive word `b`. The next step explains why the source can use these statements coherently at one character.

## 9. Countable intersection, dense span, and the whole heat-fixed space

Let the source's `f : ℕ → Future L timeAxis` now denote the single common word enumeration delivered by section 4. This is the new local `f` in `Cluster.lifts`; the real defect function of section 8 is out of scope. The source hypothesis is

\[
\forall i:R.X,\quad
\mathrm{horizon}(D(i))\ f,
\]

meaning dense range of the full finite-combination map of `D(i).GNS.plant (f j)`.

Apply (8.4) to each `f j`. The index set is natural numbers, so `ae_all_iff` gives one event of full `R.μ` measure on which **all** these equalities hold. An uncountable intersection over all possible words is not used.

Fix one character in this full-measure event. The source writes `Q = D i` and

\[
U=\operatorname{span}_{\mathbb C}\{Q.\mathrm{omega0}\}
\subseteq Q.D.
\]

Every selected word's `amplitude Q (f j)` lies in `U`. The source's original continuous linear map from `Q.H` onto `Q.D` is onto because it fixes every vector already in `Q.D`. Composing it with the dense finite-combination map therefore has dense range in `Q.D`.

Linearity and all the simultaneous equalities (8.4) show that the image of each finite combination belongs to `U`: the zero combination belongs to `U`, sums remain in `U`, and multiplication by each complex coefficient remains in `U`. Thus `U` contains a dense subset of `Q.D`.

The span of one vector is finite dimensional and closed. Taking closures gives

\[
Q.D\subseteq U\subseteq Q.D,
\qquad
Q.D=\operatorname{span}_{\mathbb C}\{Q.\mathrm{omega0}\}.
\]

The vacuum has norm one, so this span is one dimensional. This is the original `UniqueHeat` property (1.1), and `lifts` has proved the exact almost-everywhere statement

\[
\boxed{
\text{for }R.\mu\text{-almost every }i,\quad(D(i)).\mathrm{UniqueHeat}.
}
\tag{9.1}
\]

The source `R.Out.normalized` gives `R.μ(R.X)=1`. A full-measure event under this probability measure is nonempty. Hence `selects` obtains

\[
\boxed{\exists i:R.X,\quad(D(i)).\mathrm{UniqueHeat}.}
\tag{9.2}
\]

Full support and bijectivity of the character parametrization belong to the supplied `R.Out`; they are not used to replace (9.1) by an every-character assertion.

## 10. The same selected character in the actual phase assembly

The source [Org/Phase.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Org/Phase.lean), `Loom.cleanse`, performs these operations in this order:

1. It realizes the unselected chamber `V`, obtains its actual `Spread A` and `Spread.Laws`, and obtains `Steady V` from the original full orthogonal covariance.
2. It constructs the compact-character resolution `R` and obtains the all-character tables `p` with their `Scripts`.
3. It chooses `D i : Chamber (p i) timeAxis` for **every** character using each table's original hierarchy.
4. `Vendor.horizon` supplies a single `q : ℕ → Future C.book timeAxis` for this whole chamber family. The concrete `Work.B14.answer` supplying it comes from the universal raw-word construction of section 4.
5. It calls `Cluster.selects A D q` with those exact choices and obtains `i,hi`.
6. It asks `Vendor.bags` for the selected chamber's actual slab family and laws, using that same `i` and `D i`.
7. It constructs `Selection S` with the already chosen unselected data, resolution, all-character family, selected `i`, selected chamber and selected slabs; its `Materializes` certificate contains this very `hi`.

The literal concrete suppliers are bound by `Next.Phase.vacuum` through `Bid.Looms`; `Next.Phase.material` invokes this original `cleanse`. The independent B13/B02 selected-slab construction and the actual corrected-trial detector transfer remain separate obligations. They are retained in the construction and are not inferred from unique heat ground.

The present result establishes the still-imported heat-selection step of the compact-character unit. It does not assert that the chosen table is itself an ordered periodic-cutoff limit, that all characters satisfy `UniqueHeat`, or that uniqueness yields an energy gap.

## 11. Remaining boundaries and recorded verification

The following inputs remain explicit: the already reconstructed compact-character resolution and its full-word barycenter; all-character hierarchies and exact `receives` supplied by the original B-series; the original chamber realization and heat limit; the original `Steady` and `Ground.almost`; and the fixed-caps joint-continuity lemma `Work.B14.value_cont`. General separability, finite-dimensional closedness, dominated convergence and nonnegative-zero-integral theorems are imported library facts.

`countable_phase_heat_selection_source_registry.json` records source paths, literal declaration tokens and lines, whole-file hashes, archive comparisons, inspected proof bodies, supplier references and these boundaries. Its checker is lexical; it does not elaborate Lean, verify semantic dependencies, or authenticate remote Git history. The ongoing original full replay remains a separate formal gate.
