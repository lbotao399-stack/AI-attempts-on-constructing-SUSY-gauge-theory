# Commutativity of the actual ground algebra from complete translated words

Task: [#112, october-pure-reproduction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112). Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `pure_ym_replay`. Date: 25 November 2026. Project input: `682f6360f0271a86f725d44f710d76970e974520`. Source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, `submissions/openai-20261028/`.

This unit derives `YM.OS.Ground.adjunction` from the source's complete-word train limit and chamber interfaces. It reconstructs the precise orthogonal change of ordering, the four-word matrix elements and the extension to the closed star algebra. `Ground.arcs`, the chamber construction, the `Steady` supplier and the dense whole-word vector span remain explicit inputs. The construction of the source operators on `V.D` is retained. All displayed products are complete bounded operators; no physical field or label is replaced by an individual direction.

## 1. Exact objects and inputs

The names are the source's local names: `S` is the unselected table, `V : Chamber S timeAxis` its chamber, `P : Spread V` its slab family, `H : Steady V`, `Y : S.Hierarchy`, `R : S.Rotation`, and `h : R.Oriented S`. `V.D` is the chamber's time-fixed subspace and `V.omega0` its normalized empty-word vector. A `Row.Core L` is a complete word together with a proof that its positions are distinct. [Source interfaces][mixture] · [Complete words][core]

For `w : L.Word` with proof `p : distinct w`, `M P w p` is the source's element of `P.algebra` defined by choosing a translated slab containing the whole word. `Ground.overline` gives its exact placement independence:

\[
M\,P\,w\,p
=P.\mathrm{slot}\,(\mathrm{carry}\,w\,s)\,d\,h
\]

for every `s`, `d` and slab proof `h : Slab timeAxis d (carry w s)`. Here `carry` translates every location in the word and retains every label. `P.slot` is the same complete source operator as `P.atom`, regarded in the norm-closed star algebra. The chamber and placement arguments proving this interface are retained at the boundary of the present derivation. [Actual whole-word operator][compress]

The source names the ordered finite product and its vacuum value as follows:

\[
\begin{aligned}
\mathrm{starU}\,P\,q
&=\prod_{i\in q}^{\text{list order}}M\,P\,i.\mathrm{val}\,i.\mathrm{property},\\
\mathrm{stage}\,P\,q
&=\left\langle V.\mathrm{omega0},
 (\mathrm{starU}\,P\,q).\mathrm{val}(V.\mathrm{omega0})\right\rangle.
\end{aligned}
\]

The product has its original order throughout the argument. The complex inner product is linear in its second entry. No commutativity hypothesis enters these definitions. [Ordered product][moments] · [Vacuum value][permute]

The source's orthogonal group `Ortho` is the real four-dimensional orthogonal group; `timeAxis` is axis `3`. `R.Oriented S` quantifies over every `K : Ortho` and acts on the complete label through `R.label`. It is therefore applicable to the exact time/axis-0 exchange used below. Its scope is stronger than invariance under transformations of positions alone. [Orthogonal convention][orthogonal] · [Time convention][indices] · [Full label covariance][rotation]

## 2. The complete train identity used by the proof

The source's `Car L` consists of a `Row.Core L` and a displacement sequence `ℕ → E4`. For a list `q` of these pairs,

\[
\mathrm{all}\,q\,n
=\operatorname{flatten}\!\left(
 q.\mathrm{map}\left(i\mapsto
 \mathrm{carry}\,i.1.\mathrm{val}\,(i.2(n))\right)\right).
\]

`flight f g` means that the scalar time separation `(g n - f n) timeAxis` tends to positive infinity. `line q` requires this condition for every earlier/later pair in the list. The precise supplier `Ground.arcs` gives both conclusions

\[
\mathrm{line}\,q
\Longrightarrow
\begin{cases}
\mathrm{distinct}(\mathrm{all}\,q\,n)
 &\text{for all sufficiently large }n,\\[2pt]
\displaystyle
\lim_{n\to\infty}S.\mathrm{expect}(\mathrm{all}\,q\,n)
=\mathrm{stage}\,P\,(q.\mathrm{map}\,\mathrm{Prod.fst}).
\end{cases}
\]

Every original label and every complete translated word is retained in this limit. Transverse displacements may depend on `n`; the hypothesis controls the time separations. The limit is an ordered operator product. `arcs` is proved upstream by `future_train`, the chamber's contraction/long-time argument and fixed placements of arbitrary words. Those analytic suppliers are not rederived here. [Exact train theorem and its hypotheses][moments]

For `K : Ortho`, the source's `orbit Y R h K` rotates a complete core word by `Ground.rotate`; `world Y R h K` applies this word operation and `Ortho.move K` to its displacement sequence. The exact whole-word identity is

\[
\mathrm{all}\bigl(q.\mathrm{map}(\mathrm{world}\,Y\,R\,h\,K)\bigr)n
=\mathrm{rotate}\,(\mathrm{all}\,q\,n)\,R\,K.
\]

This is `Ground.whirl`. It follows because orthogonal motion carries a translation of a complete word to the corresponding translation of its rotated word, and the map preserves concatenation. `Ground.trans` supplies

\[
S.\mathrm{expect}(\mathrm{rotate}\,w\,R\,K)
=S.\mathrm{expect}(w)
\]

whenever `w` is distinct. The source also proves that its rotated word is distinct. These statements include the full `R.label` action through `Ward.expose`; the labels are not frozen during the motion. [Whole-word rotation and covariance][ground-lean]

Now suppose `q.Perm v`, `line q`, and `line (v.map (world Y R h K))`. Permuting a list of complete words permutes its flattened word, so

\[
\mathrm{List.Perm}\,(\mathrm{all}\,q\,n)\,(\mathrm{all}\,v\,n).
\]

For all sufficiently large `n`, `arcs` makes the first word distinct, and permutation makes the second distinct. The hierarchy's permutation law and full orthogonal covariance give the exact equality

\[
\begin{aligned}
S.\mathrm{expect}\!\left(
 \mathrm{all}\bigl(v.\mathrm{map}(\mathrm{world}\,Y\,R\,h\,K)\bigr)n\right)
&=S.\mathrm{expect}(\mathrm{rotate}\,(\mathrm{all}\,v\,n)\,R\,K)\\
&=S.\mathrm{expect}(\mathrm{all}\,v\,n)\\
&=S.\mathrm{expect}(\mathrm{all}\,q\,n).
\end{aligned}
\]

Taking the two limits at the same `n` yields `Ground.alter`:

\[
\boxed{\displaystyle
\mathrm{stage}\,P\,(q.\mathrm{map}\,\mathrm{Prod.fst})
=\mathrm{stage}\,P\!\left(
 (v.\mathrm{map}\,\mathrm{Prod.fst}).\mathrm{map}(\mathrm{orbit}\,Y\,R\,h\,K)
 \right).}
\]

Both ordering hypotheses are used. This does not assert that an arbitrarily reordered train still satisfies `line`. [Permutation law][words] · [Exact limit comparison][permute]

## 3. Removing a common rotation while preserving time order

The source's `same_up` takes a vector `x : E4` such that

\[
x(\mathrm{timeAxis})>0,
\qquad
(\mathrm{Ortho.move}\,k\,x)(\mathrm{timeAxis})>0.
\]

For each position `i` in a list `q` of complete core words, it uses the car named `G i` in the source, with displacement

\[
G(i).2(n)=n\,i.\mathrm{val}\,x.
\]

If `i < j`, the time gap is exactly

\[
\bigl(G(j).2(n)-G(i).2(n)\bigr)(\mathrm{timeAxis})
=n\,(j.\mathrm{val}-i.\mathrm{val})\,x(\mathrm{timeAxis})
\longrightarrow+\infty.
\]

After the common orthogonal motion, the same calculation is

\[
n\,(j.\mathrm{val}-i.\mathrm{val})\,
(\mathrm{Ortho.move}\,k\,x)(\mathrm{timeAxis})
\longrightarrow+\infty.
\]

Thus the original train and its rotated train are both ordered. Applying `alter` with the identity permutation gives

\[
\boxed{\displaystyle
\mathrm{stage}\,P\,q
=\mathrm{stage}\,P\bigl(q.\mathrm{map}(\mathrm{orbit}\,Y\,R\,h\,k)\bigr).}
\]

This proves `same_up` under the two displayed strict inequalities. It does not require a time-order-reversing limit. [Source construction][permute]

## 4. The four complete words that force the middle exchange

The local `k` in `Ground/Permute.lean` is the signed permutation exchanging `timeAxis` and `0`, with every flip flag false. Its orthogonal motion satisfies

\[
(\mathrm{Ortho.move}\,k.\mathrm{ortho}\,p)(\mathrm{timeAxis})=p(0).
\]

The local car `W u v q` has complete word `q` and the full displacement vector

\[
(W\,u\,v\,q).2(n)
=n\bigl(u\,\mathrm{basis}(\mathrm{timeAxis})
       +v\,\mathrm{basis}(0)\bigr).
\]

For arbitrary complete core words `x,y,w,z`, the source chooses exactly

\[
\begin{aligned}
A&=W\,0\,0\,x,&
B&=W\,1\,2\,y,\\
C&=W\,2\,1\,w,&
D&=W\,3\,3\,z.
\end{aligned}
\]

Here `A,B,C,D` are the source's local names for these four cars, not new algebra elements. All six positive time separations are accounted for:

| Earlier/later pair in `[A,B,C,D]` | Original time gap | Pair in the permuted list `[A,C,B,D]` | Time gap after applying `world Y R h k.ortho` to both cars |
|---|---:|---|---:|
| `A,B` | `n` | `A,C` | `n` |
| `A,C` | `2n` | `A,B` | `2n` |
| `A,D` | `3n` | `A,D` | `3n` |
| `B,C` | `n` | `C,B` | `n` |
| `B,D` | `2n` | `C,D` | `2n` |
| `C,D` | `n` | `B,D` | `n` |

Each displayed gap tends to positive infinity. Hence `line [A,B,C,D]` and `line ([A,C,B,D].map (world Y R h k.ortho))` hold. The permutation exchanges only the two middle cars, so `alter` gives

\[
\mathrm{stage}\,P\,[x,y,w,z]
=\mathrm{stage}\,P\bigl([x,w,y,z].\mathrm{map}(\mathrm{orbit}\,Y\,R\,h\,k.\mathrm{ortho})\bigr).
\]

To remove the rotation, the source takes its local vector

\[
v=\mathrm{basis}(\mathrm{timeAxis})+\mathrm{basis}(0).
\]

Both required time values are exactly one:

\[
v(\mathrm{timeAxis})=1,
\qquad
(\mathrm{Ortho.move}\,k.\mathrm{ortho}\,v)(\mathrm{timeAxis})=1.
\]

Using `same_up` on `[x,w,y,z]` therefore gives the complete adjacent exchange

\[
\boxed{\displaystyle
\mathrm{stage}\,P\,[x,y,w,z]
=\mathrm{stage}\,P\,[x,w,y,z].}
\]

This is `Ground.exchanges`. The exchange concerns the two whole middle words inside arbitrary whole left and right words. [All four source cars and six ordering checks][permute]

## 5. From the vacuum identity to equality of complete operators

The source's `gens` now fixes `u v : Row.Core L`. For arbitrary positive-time complete words `i j : Future L timeAxis`, it uses the source whole-word vacuum vectors

\[
(M\,P\,i.\mathrm{val}\,i.\mathrm{property}.1).\mathrm{val}(V.\mathrm{omega0}),
\qquad
(M\,P\,j.\mathrm{val}\,j.\mathrm{property}.1).\mathrm{val}(V.\mathrm{omega0}).
\]

Their complex linear span is dense in `V.D`. This is the chamber-density input used inside `gens`, from the dense `V.GNS.stems` range and `Ground.almost`. Its construction from the chamber is outside this unit. The same fact also supplies the dense algebra-vacuum orbit used in the compact-character unit. No separability or chosen character is needed for this density statement. [Actual density argument and whole-word identification][compress] · [Its use in `gens`][permute]

The complete adjoint identity used on the left test vector is

\[
\begin{aligned}
&\left(M\,P\,
 (\mathrm{reflect}\,j.\mathrm{val}\,\mathrm{timeAxis}\mathbin{+\!+}[])
 (\mathrm{twoSides}\,j.\mathrm{property}\,(\mathrm{air}\,\mathrm{timeAxis}).\mathrm{property})
 \right).\mathrm{val}\\
&\hspace{25mm}=
\left((M\,P\,j.\mathrm{val}\,j.\mathrm{property}.1).\mathrm{val}\right)^{*}.
\end{aligned}
\]

Here `reflect` is the source's reflection of the whole word, including reversal and label conjugation; `++` is list concatenation. The source derives this identity using `Ground.slim` with the empty word and the exact empty-word slab action. The upstream slab-adjoint and chamber identities remain explicit inputs. [Reflected whole word][words] · [Source adjoint identity][compress]

Apply the four-word exchange with the full reflected `j` word on the left, `u,v` in the middle, and the full `i` word on the right. In the middle two lines below, the source's pair `⟨word, proof⟩` denotes that complete `Row.Core L`. The exact matrix-element calculation is

\[
\begin{aligned}
&\left\langle
 (M\,P\,j.\mathrm{val}\,j.\mathrm{property}.1).\mathrm{val}(V.\mathrm{omega0}),
 \bigl((M\,P\,u.\mathrm{val}\,u.\mathrm{property})
       (M\,P\,v.\mathrm{val}\,v.\mathrm{property})\bigr).\mathrm{val}
 \bigl((M\,P\,i.\mathrm{val}\,i.\mathrm{property}.1).\mathrm{val}(V.\mathrm{omega0})\bigr)
 \right\rangle\\
&\quad=\mathrm{stage}\,P\!\left[
 \left\langle
 \mathrm{reflect}\,j.\mathrm{val}\,\mathrm{timeAxis}\mathbin{+\!+}[],
 \mathrm{twoSides}\,j.\mathrm{property}\,(\mathrm{air}\,\mathrm{timeAxis}).\mathrm{property}
 \right\rangle,
 u,v,\left\langle i.\mathrm{val},i.\mathrm{property}.1\right\rangle
 \right]\\
&\quad=\mathrm{stage}\,P\!\left[
 \left\langle
 \mathrm{reflect}\,j.\mathrm{val}\,\mathrm{timeAxis}\mathbin{+\!+}[],
 \mathrm{twoSides}\,j.\mathrm{property}\,(\mathrm{air}\,\mathrm{timeAxis}).\mathrm{property}
 \right\rangle,
 v,u,\left\langle i.\mathrm{val},i.\mathrm{property}.1\right\rangle
 \right]\\
&\quad=
\left\langle
 (M\,P\,j.\mathrm{val}\,j.\mathrm{property}.1).\mathrm{val}(V.\mathrm{omega0}),
 \bigl((M\,P\,v.\mathrm{val}\,v.\mathrm{property})
       (M\,P\,u.\mathrm{val}\,u.\mathrm{property})\bigr).\mathrm{val}
 \bigl((M\,P\,i.\mathrm{val}\,i.\mathrm{property}.1).\mathrm{val}(V.\mathrm{omega0})\bigr)
 \right\rangle.
\end{aligned}
\]

The first value becomes the `stage` with order `[reflected j,u,v,i]` by moving the complete adjoint from the left inner-product argument. `exchanges` gives `[reflected j,v,u,i]`, and moving the same adjoint back gives the second value. These are whole-word descriptions of the exact core words in the displayed adjoint identity; they do not change the reflection convention.

Sesquilinearity extends this equality to every finite complex linear combination on both sides. Density of those combinations and continuity extend it to arbitrary test vectors in `V.D`. Nondegeneracy of the Hilbert inner product then gives

\[
\boxed{\displaystyle
(M\,P\,u.\mathrm{val}\,u.\mathrm{property})
(M\,P\,v.\mathrm{val}\,v.\mathrm{property})
=
(M\,P\,v.\mathrm{val}\,v.\mathrm{property})
(M\,P\,u.\mathrm{val}\,u.\mathrm{property}).}
\]

This is `Ground.gens`, equality of the complete operators in `P.algebra`. A scalar vacuum expectation without the arbitrary left and right complete words would not supply the density argument above. [Complete matrix-element proof][permute]

## 6. Actual generators, their adjoints and the closed algebra

Take any two source generators `P.atom w d` and `P.atom u t` with their complete slab proofs. `Ground.spots` identifies their `P.slot` elements with the corresponding `M` elements. Applying `gens` and then the subtype inclusion gives

\[
P.\mathrm{atom}(w,d)\,P.\mathrm{atom}(u,t)
=P.\mathrm{atom}(u,t)\,P.\mathrm{atom}(w,d).
\]

The source separately proves closure of the same generator set under adjoint:

\[
\operatorname{star}(P.\mathrm{atom}(w,d))
=P.\mathrm{atom}(\mathrm{opposite}\,\mathrm{timeAxis}\,d\,w,d).
\]

`opposite timeAxis d w` is the source's raised, reflected complete word. `mirrorsSlab` proves that it lies in the same width-`d` slab, and `P.adjoints` supplies the full slab-operator adjoint identity used in `Ground.star_mem`. Thus each generator commutes with every generator and with every generator's adjoint. No assumption that an individual generator is self-adjoint is used. [Full slab adjoints][slabs] · [Generator adjoint closure][permute]

The local `U` in `adjunction` is exactly `StarAlgebra.adjoin ℂ P.generators`. Pairwise generator commutation and the adjoint closure give

\[
\forall x,y\in U,\qquad xy=yx.
\]

This is the explicit application of `StarAlgebra.isMulCommutative_adjoin`: scalar coefficients are central, and finite sums, products and stars retain the complete generator identities.

To pass to the norm closure, first fix `y ∈ U`. The maps `x ↦ xy` and `x ↦ yx` are continuous on the complete bounded-operator space and agree on `U`, so they agree on its closure. Now fix any `x` in that closure. The maps `y ↦ xy` and `y ↦ yx` are continuous and agree on `U` by the first step; they therefore agree on its closure. Consequently

\[
\forall x,y\in\overline U^{\|\cdot\|},\qquad xy=yx.
\]

The source's `U.topologicalClosure` is exactly `P.algebra`, so the result is

\[
\boxed{\displaystyle
\forall x,y:P.\mathrm{algebra},\qquad x*y=y*x.}
\]

`U.commSemiringTopologicalClosure` implements the final closure argument in the source. `Ground.resolution` later uses this theorem to install the commutative C-star algebra structure needed by its Gelfand construction. [Exact final constructor][permute] · [Gelfand consumer][spectrum]

## 7. Boundary and status

| Item | Status in this unit |
|---|---|
| Literal source whole-word and train objects | Retained and identified. |
| Rotation/permutation comparison of train limits | Derived with both ordering hypotheses. |
| Four-car middle exchange | All four displacement choices and all six pair inequalities computed. |
| Equality of complete operator matrix elements | Derived for all positive complete left/right words, then extended by density. |
| Generator and adjoint commutation | Derived from those operator identities and the source slab-adjoint interface. |
| Commutativity of the full norm-closed algebra | Derived by the two continuity extensions. |
| `Ground.arcs`, `Ground.inert`, chamber density and source slab construction | Explicit upstream analytic inputs; not fully rederived here. |
| Source registry | Byte/declaration identity only; no new Lean execution or analytic certification. |

The source build and the official formal acceptance gates have their separate receipts under `../replay/`. This derivation is a bounded mathematical unit, not a claim that all analytic inputs or the complete October construction have been reproduced.

[mixture]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Phase/Mixture.lean
[core]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Axis/Word.lean
[compress]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Compress.lean
[moments]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Moments.lean
[permute]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Permute.lean
[ground-lean]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Lean.lean
[rotation]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Euclid/Stress.lean
[words]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Euclid/Words.lean
[slabs]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Slabs.lean
[indices]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Space/Index.lean
[orthogonal]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Space/Orthogonal.lean
[spectrum]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Spectrum.lean
