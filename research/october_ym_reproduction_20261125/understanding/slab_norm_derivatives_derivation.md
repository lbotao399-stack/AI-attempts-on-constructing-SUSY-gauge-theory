# Operator-norm differentiation of the original complete-word slabs

Status: bounded reconstruction of `Work.B02.answer`, including the
operator-norm arguments in its `Analysis` and `Slab` proofs. This fills the norm-regularity input retained by
the original-slab, whole-word algebra and norm-dense-algebra units. The input
`AllCopy` estimate and the original hierarchy's kernel derivatives retain
their own producers.

Committee source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028`. Standalone comparison:
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

Author: ChatGPT, GPT-6 Astra Pro, root. Human operator: Li Botao.
Task: `october-pure-reproduction`, issue 112. Project input:
`682f6360f0271a86f725d44f710d76970e974520`.

## 1. The same spread and its exact open domain

The source tables are `S` and `T`, the differential plan is `P : DiffPlan S`,
the chamber is `V : Chamber T a`, and `A : Spread V` is the given family of
bounded operators on the entire Gram Hilbert space `V.GNS.H`. In the final
bid the axis `a` is `timeAxis`. The source permits `S` and `T` to differ.
Its assumption `T.respects S` means that every all-exterior null relation
of `S` is also a null relation of `T`; it does not assert equality of their
null spaces. [Bid and laws][bid] [Slabs][slabs] [Class evaluation][lift]

For the source arity `n`, `Points n` is the real Euclidean space of complete
spacetime configurations, with its original Euclidean norm. The source
`conf n` consists of pairwise distinct positions. The geometric separation
`cubedist` is the source's maximum-coordinate distance; it is not substituted
for the Euclidean norm used in differentiation. A raw label tuple is
`v : Fin n → L.Token`; `realize v x` is the complete ordered word at `x`.

The width `d` is nonnegative. The source domain is

\[
\operatorname{region}(a,d,n)
=\{x\mid d>0,\ x\in\operatorname{conf}n,
             \ 0<x_i(a)<d\text{ for every }i\}.
\tag{1.1}
\]

The source `in_region` proves, for every full label tuple,

\[
\operatorname{Slab}(a,d,\operatorname{realize}(v,x))
\quad\Longleftrightarrow\quad
x\in\operatorname{region}(a,d,n).
\tag{1.2}
\]

In particular, changing labels does not change this domain. Pairwise
distinctness is open, and the finitely many strict inequalities in (1.1)
are open conditions. Hence `region_open` supplies one open domain for all
the derivative-label families. The width remains fixed throughout.
[Complete slab proof][b02slab] [Position norms][positions]

## 2. Exact local operator bounds, including changed labels

For a fixed valid word, `affordable` supplies its source grade cap `D`,
raw-label norm cap `R`, and buffer `r`, with

\[
0<r\le1,\qquad
r\le x_i(a)\le d-r,\qquad
r\le\operatorname{cubedist}(x_i,x_j)\quad(i\ne j).
\tag{2.1}
\]

The constants in `A.AllCopy D R` are the source positive `C` and natural
exponent `k`. Their bound is the original `Spread.radius`. Continuity of
the finitely many position and separation functions gives, for every
configuration `y` in a neighborhood of `x`, the buffer `r/2` and the same
strict slab. The cap on labels is unchanged because only positions vary.
Thus `place_bound` gives the exact bound

\[
\begin{aligned}
\|A.\operatorname{place}d(\operatorname{realize}(v,y))\|
&\le C^n\left(\frac{n}{r/2}\right)^{kn}\\
&=C^n\left(\frac{2n}{r}\right)^{kn}
=2^{kn}C^n\left(\frac nr\right)^{kn}.
\end{aligned}
\tag{2.2}
\]

These constants may depend on the complete fixed tuple of labels, its arity,
the starting configuration and width. No uniformity over unbounded labels
is inferred. If `n=0`, the bound is exactly `1`, with the source convention
that the zeroth power is `1`. [Buffer and bound][b02slab]
[Finite-word affordability][halves]

The source `nextToken P p j` raises the grade of the raw token `p` by one:
it first takes its class in the original `S` field, applies `P.deriv` in
direction `j`, and takes the original `S.representative`. Its normalization
is exactly that supplied by `P.deriv`. It uses the same `S` even when the
chamber belongs to `T`. The source `nextLabels P v b` changes exactly the
word slot specified by `b : Fin n × Axis`, keeping every other complete
token unchanged.

The source `columnD P A d v x` is the bounded real-linear map from
`Points n` to `V.GNS.H.Op` characterized on the source orthonormal
position directions by

\[
\begin{aligned}
&\operatorname{columnD}(P,A,d,v,x)
       (\operatorname{Points.direction}(b.1,b.2))\\
&\hspace{12mm}=
A.\operatorname{place}d
       (\operatorname{realize}(\operatorname{nextLabels}(P,v,b),x)).
\end{aligned}
\tag{2.3}
\]

This is the original finite-dimensional `columnD` construction and
`columnD_column` identity. All spacetime directions are retained and all
labels remain complete. The native `Points.flatten` is an invertible
linear isometry; its exact orthonormal-basis implementation is a recorded
source input, without expanding physical field components here.

For each of the finitely many `b`, `place_bound` applies to the entire
changed-label word. In `columnD_bound`, the source `k b` is a nonnegative
local bound for that word. The source `l b` is the fixed bounded linear
map inserting an operator into its corresponding position-direction
functional. Their complete finite norm estimate is

\[
\begin{aligned}
\|\operatorname{columnD}(P,A,d,v,y)\|
&\le\sum_b
 \|l(b)(A.\operatorname{place}d
       (\operatorname{realize}(\operatorname{nextLabels}(P,v,b),y)))\|\\
&\le\sum_b\|l(b)\|\,
 \|A.\operatorname{place}d
       (\operatorname{realize}(\operatorname{nextLabels}(P,v,b),y))\|\\
&\le\sum_b\|l(b)\|\,k(b).
\end{aligned}
\tag{2.4}
\]

The finite intersection of their neighborhoods is still a neighborhood
of `x`. No differentiability of `A.place` has been used in (2.4).

## 3. The complete-word matrix derivative

The original `P.Derivatives T` specifies the derivative of a kernel at its
first slot against every full exterior word. `DiffPlan.derivative_slot`
moves an arbitrary slot to the first by the source permutation, applies
that identity, and returns it by the chain rule. It uses `T.Symmetric`
and `T.Smooth` on separated configurations. For arity zero there is no
slot; the corresponding statement has no instance to prove.
[All-exterior differential identity][differential]

The source class evaluation obeys, on `conf n`,

\[
S.\operatorname{useAt}T\,x\,(S.\operatorname{classTokens}\circ v)
=T.\operatorname{read}x\,v.
\tag{3.1}
\]

This is `at_project`, using `T.respects S`. Its proof changes complete raw
representatives one slot at a time and uses the all-exterior null relation
in that slot. The right-inverse identity `S.rep` ensures that the changed
raw token has exactly the prescribed class. Equality throughout the open
configuration neighborhood permits `Analysis.GermD`, yielding `raw_slot`:

\[
\begin{aligned}
&\operatorname{Analysis.D}
  (\operatorname{Points.direction}(b.1,b.2))
  (y\mapsto T.\operatorname{read}y\,v)(x)\\
&\hspace{12mm}=T.\operatorname{read}x
                  (\operatorname{nextLabels}(P,v,b)).
\end{aligned}
\tag{3.2}
\]

Here the source `Analysis.D u f x` is the real Fréchet derivative of `f`
at `x` applied to `u`. The equation has no extra sign or scalar multiplier.
The arbitrary representative is used only in this unchanged source
evaluation construction. [Raw-slot proof][b02slab] [Derivative convention][jets]

For complete positive-time words `p` and `q`, their Gram vectors are
`V.GNS.plant p` and `V.GNS.plant q`. The source `observe u v` is the
bounded real-linear functional on operators

\[
\operatorname{observe}(u,v)(Z)=\langle u,Zv\rangle_{\mathbb C},
\tag{3.3}
\]

with the inner product conjugate-linear in its first argument. The
original `Spread.reads` and Gram identity give

\[
\begin{aligned}
&\operatorname{observe}(V.\operatorname{GNS.plant}p,
                       V.\operatorname{GNS.plant}q)
  (A.\operatorname{place}d(\operatorname{realize}(v,x)))\\
&=T.\operatorname{expect}
  (\operatorname{reflect}(p,a)\mathbin{++}
    \operatorname{realize}(v,x)\mathbin{++}\operatorname{raised}(a,d,q)).
\end{aligned}
\tag{3.4}
\]

The notation `++` is the source ordered-list concatenation. Reflection
retains its full label conjugation and reversed word order.

`exteriorWord d p q` is exactly
`reflect p a ++ raised a d q`. Its positions and labels stay fixed.
The complete left exterior lies strictly below time zero, the moving
word lies strictly between zero and `d`, and the right exterior lies
strictly above `d`. Distinctness within each word and these strict ranges
prove distinctness of the entire concatenation. The complete-word
permutation in `observed_placement` then rewrites (3.4) as

\[
\begin{aligned}
T.\operatorname{read}
  (\operatorname{headPoints}(x,
        \operatorname{positions}(\operatorname{exteriorWord}(d,p,q))))
  (\operatorname{Fin.append}
        (v,\operatorname{tokens}(\operatorname{exteriorWord}(d,p,q)))).
\end{aligned}
\tag{3.5}
\]

The source `headPoints` concatenates the moving configuration with the
fixed exterior configuration. Its derivative is the original linear
inclusion `headL`; there is no derivative of the exterior word or of the
width. Equations (3.2) and (2.3), applied to every position direction,
identify the full scalar derivative in `plant_deriv` as follows. The
source `fderiv ℝ` is the bounded real-linear Fréchet derivative.

\[
\begin{aligned}
&\operatorname{fderiv}_{\mathbb R}
  \bigl[y\mapsto\operatorname{observe}
    (V.\operatorname{GNS.plant}p,V.\operatorname{GNS.plant}q)
    (A.\operatorname{place}d(\operatorname{realize}(v,y)))\bigr]_x\\
&=\operatorname{observe}
    (V.\operatorname{GNS.plant}p,V.\operatorname{GNS.plant}q)
       \circ\operatorname{columnD}(P,A,d,v,x).
\end{aligned}
\tag{3.6}
\]

This derivative identity holds for every pair of complete exterior words.
It does not yet assert differentiability of the operator-valued map.
[Full observed-word proof][b02slab]

## 4. From all word sums to an operator-norm remainder

The generic source proof uses a Gram realization `J`, with Hilbert space
`J.H`, word vectors `J.plant`, and the linear map `J.stems` from finite
formal word sums into that Hilbert space. Its range is dense by `J.whole`.
Every norm below is the norm after applying `J.stems`, including when a
nonzero formal word sum represents the zero Hilbert vector. [Gram data][gram]

The exact observing-functional estimate is

\[
\begin{aligned}
|\langle u,Zv\rangle|
&\le\|u\|\,\|Zv\|
\le\|u\|\,\|Z\|\,\|v\|,\\
\|\operatorname{observe}(u,v)\|
&\le\|u\|\,\|v\|.
\end{aligned}
\tag{4.1}
\]

For the source nonnegative `C`, suppose a bounded operator `Z` obeys

\[
|\langle J.\operatorname{stems}u,
          Z(J.\operatorname{stems}v)\rangle|
\le\|J.\operatorname{stems}u\|\,
     \|J.\operatorname{stems}v\|\,C
\tag{4.2}
\]

for every pair of finite word sums. The inequality defines a closed set
in the two Hilbert-vector variables. Dense range in both variables extends
it to all `u,v : J.H`. In particular, taking its first argument to be
`Zv` gives

\[
\|Zv\|^2\le\|Zv\|\,\|v\|\,C.
\tag{4.3}
\]

If `Zv=0`, then `‖Zv‖≤C‖v‖` immediately. Otherwise `‖Zv‖>0`, and
cancellation in (4.3) gives the same inequality. Consequently

\[
\boxed{\|Z\|\le C.}
\tag{4.4}
\]

This is `norm_le_of_stem_bounds`; it requires no chosen finite-dimensional
subspace of the Hilbert space. [Generic norm proof][b02analysis]

The generic source function is `f : E → J.H.Op`, where `E` is a real
normed vector space. Its supplied candidate derivative is
`f' : E → E →L[ℝ] J.H.Op`; the prime is part of the source name and does
not assume that it is already the derivative. Assume that every word-pair
matrix element has derivative `observe` composed with `f'`.

`stem_derivs` extends this identity to both finite word sums. Addition and
scalar multiplication in the right word use ordinary linearity; in the
left word scalar multiplication uses the complex conjugate. All
coefficients remain constant during differentiation. Thus, for every
pair `u,v` of finite word sums, the full derivative is

\[
\operatorname{fderiv}_{\mathbb R}
 [y\mapsto\operatorname{observe}(J.\operatorname{stems}u,
                                 J.\operatorname{stems}v)(f(y))]_z
=\operatorname{observe}(J.\operatorname{stems}u,
                         J.\operatorname{stems}v)\circ f'(z).
\tag{4.5}
\]

In the source `norm_remainder`, `s` is convex, `x,y∈s`, `B` is a fixed
bounded real-linear map from `E` to `J.H.Op`, and

\[
C\ge0,\qquad \|f'(z)-B\|\le C\quad(z\in s).
\tag{4.6}
\]

Composition of bounded maps and (4.1) give, with every word sum retained,

\[
\begin{aligned}
&\|\operatorname{observe}(J.\operatorname{stems}u,
                           J.\operatorname{stems}v)
                         \circ(f'(z)-B)\|\\
&\le\|\operatorname{observe}(J.\operatorname{stems}u,
                              J.\operatorname{stems}v)\|
      \|f'(z)-B\|\\
&\le\|J.\operatorname{stems}u\|\,
     \|J.\operatorname{stems}v\|\,C.
\end{aligned}
\tag{4.7}
\]

The scalar mean-value inequality on the segment from `x` to `y` now
applies to (4.5), after subtracting the fixed linear map. It gives

\[
\begin{aligned}
&\left|\operatorname{observe}(J.\operatorname{stems}u,
                              J.\operatorname{stems}v)
       (f(y)-f(x)-B(y-x))\right|\\
&\le\|J.\operatorname{stems}u\|\,
     \|J.\operatorname{stems}v\|\,C\,\|y-x\|.
\end{aligned}
\tag{4.8}
\]

The constant is uniform in the observing vectors once their actual
Hilbert norms are included. Applying (4.4) to this entire remainder gives

\[
\boxed{\|f(y)-f(x)-B(y-x)\|\le C\,\|y-x\|.}
\tag{4.9}
\]

No norm continuity of `f` was assumed to obtain (4.9). The imported scalar
mean-value theorem is exactly the pinned Mathlib convex-set derivative
remainder inequality; its subtraction and segment reduction have been
read, while the underlying general calculus library remains an input.
[Original remainder proof][b02analysis] [Pinned mean-value theorem][meanvalue]

## 5. Continuity, Fréchet differentiation and every finite order

First suppose `f'` is locally bounded by the source `C≥0` near `x`, and
the word-pair derivative identity holds there. A sufficiently small open
ball about `x` is convex and satisfies both hypotheses. Setting `B=0`
in (4.9), for any two points of that ball,

\[
\|f(y)-f(z)\|\le C\,\|y-z\|.
\tag{5.1}
\]

Hence `continuousAt_of_plant_derivs` proves norm continuity. Applied to
`f(y)=A.place d (realize v y)`, its two inputs are exactly (3.6) and (2.4).
This proves `cont_place` for every full raw-label tuple.

The source `columnD` is a finite sum of fixed bounded linear maps applied
to those changed-label placements. Their just-proved norm continuity
therefore proves norm continuity of `columnD` itself. There is no
circular invocation of operator differentiability.

For the second use of (4.9), assume `f'` is norm continuous at `x`. Given
the source arbitrary `c>0`, choose a convex ball where the complete
word-pair derivatives hold and

\[
\|f'(z)-f'(x)\|\le c.
\tag{5.2}
\]

Putting `B=f'(x)` and `C=c` in (4.9) gives, for every `y` in that ball,

\[
\|f(y)-f(x)-f'(x)(y-x)\|\le c\,\|y-x\|.
\tag{5.3}
\]

Because this holds for every positive `c`, it is precisely the Fréchet
derivative remainder condition. `hasFDerivAt_of_plant_derivs` and then
`deriv_place` establish the full operator-norm equality

\[
\boxed{
\operatorname{fderiv}_{\mathbb R}
 [y\mapsto A.\operatorname{place}d(\operatorname{realize}(v,y))]_x
=\operatorname{columnD}(P,A,d,v,x).
}
\tag{5.4}
\]

The zero increment in (5.3) is zero on both sides; the proof never divides
by it. Combining (5.4) with (2.3) recovers the exact positional identity

\[
\begin{aligned}
&\operatorname{Analysis.D}
 (\operatorname{Points.direction}(b.1,b.2))
 [y\mapsto A.\operatorname{place}d(\operatorname{realize}(v,y))](x)\\
&\hspace{12mm}=A.\operatorname{place}d
    (\operatorname{realize}(\operatorname{nextLabels}(P,v,b),x)).
\end{aligned}
\tag{5.5}
\]

For each natural `k`, `columnD_contDiff` states: if every complete-label
placement is `k` times continuously Fréchet differentiable on the common
open region, its `columnD` is also `k` times continuously differentiable.
This follows by finite sums and composition with the fixed bounded
linear insertion maps. The induction quantifies over every label tuple,
so the changed labels are available at each step.

The initial case `k=0` is `cont_place`. In the successor case, (5.4)
identifies the derivative on the same open region, and the induction
supplies its `k`-fold regularity. Therefore `smooth_place` proves

\[
\operatorname{ContDiffOn}\mathbb R\,\infty
 (x\mapsto A.\operatorname{place}d(\operatorname{realize}(v,x)))
 (\operatorname{region}(a,d,n)).
\tag{5.6}
\]

Here `ContDiffOn ℝ ∞` is the source predicate for all finite orders of
continuous real Fréchet differentiation, in operator norm. For `d=0`
the strict region is empty. For `n=0` the derivative map is zero and the
placement is independent of the unique configuration, consistently with
the original empty-word heat operator. [Regularity bootstrap][b02slab]

## 6. Exact endpoint, two uses and remaining inputs

`Work.B02.answer` returns the three fields of `Spread.Laws` for the same
given `A`: the supplied `AllCopy` cap, (5.6) on the slab domain via (1.2),
and (5.5) with the original `S` derivative labels. Its minimal direct
analytic inputs in the expanded proof are

- `T.Symmetric` and `T.Smooth`;
- `T.respects S` and `P.Derivatives T`;
- the original `Spread.reads` and `A.AllCopy`;
- the Gram dense-span identities and the standard scalar calculus library.

The formal bid also carries both hierarchies and `S.Symmetric`; its answer
does not separately use the unused original hierarchy or symmetry inputs.
It takes `T.Smooth` from `T.Hierarchy`. No derivative of the slab width,
boundary extension at collisions, or contact-term extension is asserted.
[Exact answer][b02]

The actual `Bid.Looms` uses B02 twice. First, B01 produces a spread on the
unselected chamber and B02 with `T=S` supplies its laws. Later B13 supplies
a spread on each character chamber; B02 is invoked with that character
table as `T`, its hierarchy, `Scripts.sees` and `Scripts.deriv`, retaining
the original differential plan of `S`. The second use requires only the
forward null inclusion already present in `Scripts.sees`. In `cleanse`,
chambers for every character table are fixed before the character is
selected; `bags` then supplies the spread for that selected chamber.
[Assembly binding][market] [Phase materialization][phase] [Actual supplier][assembly]

The all-copy bounds and the analytic production of `P.Derivatives T` are
upstream boundaries. The associated original-slab unit reconstructs the
immediate all-copy producer subject to its mixed-cell inputs. This unit
does not reconstruct those mixed-cell estimates, the entire character
hierarchy producer, or the whole general Hilbert/calculus library. The
native position-basis implementation is recorded without a physical
component expansion. The registry authenticates exact local source bytes
and declaration tokens only. No additional Lean command was run; complete
formal acceptance remains with the unchanged official replay.

[bid]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Phase.lean
[b02]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B02.lean
[b02analysis]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B02/Analysis.lean
[b02slab]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B02/Slab.lean
[slabs]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Slabs.lean
[halves]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Halves.lean
[lift]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Lift.lean
[differential]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Differential.lean
[positions]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Space/Configurations.lean
[jets]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Analysis/SmoothJets.lean
[gram]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Hilbert/Kolmogorov.lean
[market]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Market.lean
[phase]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Org/Phase.lean
[assembly]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/PHASE/Assembly.lean
[meanvalue]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/Analysis/Calculus/MeanValue.lean
