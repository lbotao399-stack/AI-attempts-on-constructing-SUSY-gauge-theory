# Independent review: the complete-word train limit

Task [#112][task], `october-pure-reproduction`.
Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, agent `identify_october_source`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, agent `pure_ym_replay`.
Date: 25 November 2026.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.

**Decision: accepted within the source-level scope stated below.**
No mathematical correction or author-note edit was required.

## 1. Exact accepted snapshot

| Artifact | SHA-256 |
|---|---|
| `understanding/whole_word_train_limit_derivation.md` | `ab78bc2d6c56e2e9fb92b114cae0c1429abb55ffe60b132d2dda1a6a45fde774` |
| `understanding/whole_word_train_source_registry.json` | `8c7675bcf85812dae81ac0f49ce5242e908e8a173b450dcfdcfa0e1134125188` |
| Author receipt `understanding/whole_word_train_source_registry_check.json` | `b89ff25d3d7ca4ed5c6e288bc0b2bb67ee6da4436b9c91e758113acd8a91b0de` |
| Independent receipt `review/whole_word_train_limit_source_registry_independent_check.json` | `b89ff25d3d7ca4ed5c6e288bc0b2bb67ee6da4436b9c91e758113acd8a91b0de` |

Source pins:

- Committee: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
  `submissions/openai-20261028/`.
- Original: `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

The independent checker passed **12 files, 65 exact declarations,
12 original-archive comparisons and 37 supplier references**.
The registry records 35 definition/contract inspections and
30 direct statement/proof-body inspections. Those counts are the
author's recorded categories; the checker tests file identity,
declaration location and referential integrity. It does not verify
the mathematics of an edge or execute Lean.

## 2. Direct reading performed for this review

I read the complete derivation and the complete source files
`OS/Core.lean`, `Ground/Moments.lean`,
`Ground/Compress.lean`, `OS/Slabs.lean`,
`Phase/Mixture.lean`, `OS/Dynamics.lean` and
`OS/Schwinger.lean`.

I additionally checked the exact `OS.Flow.Semigroup` interface,
the `Heat/Lift.lean:SEP` definition, the whole-word
`carry`, `distinct`, `Positive`, `expect` and `gram`
definitions and relevant bodies in `Euclid/Words.lean`,
the final `Ground/Lean.lean:inert` supplier statement and body,
and the complete `Ground/Permute.lean:alter` consumer body.

This is a review of the derivation and these named direct suppliers.
It is not a new audit of every transitive source imported by the
twelve registry files. The upstream contraction, chamber existence,
rotation and slab-bound producers retain their stated boundaries.

## 3. Strong-time limit and the exact norm calculation

The time variable in `Semigroup.emerges` ranges over
\(\mathbb R_{\geq0}\), and its convergence is in the norm topology
of the Hilbert space for each fixed input vector. The
`Semigroup` interface separately states strong continuity of the
time and transverse actions on each vector. The note does not
upgrade either statement to convergence in operator norm.
[Semigroup interface][flow] · [Complete time-limit proof][core]

With the original local names \(f(t)=S.E(t)x\) and
\(c=\inf_t\|f(t)\|^2\), the source proof and the derivation agree on

\[
\langle f(u),f(v)\rangle
=\langle x,f(u+v)\rangle
=\left\|f\!\left(\frac{u+v}{2}\right)\right\|^2,
\]

where the real last quantity is included in \(\mathbb C\).
Self-adjointness and the semigroup law justify the equality; the
nonnegative time half-sum remains in the domain.

For \(u\leq v\), antitonicity at the half-sum gives exactly

\[
\|f(u)-f(v)\|^2
\leq\|f(u)\|^2-\|f(v)\|^2
\leq\|f(u)\|^2-c.
\]

The infimum is bounded below by zero. The choice
\(\|f(N)\|^2<c+\varepsilon^2\) supplies the stated Cauchy
bound for every \(N\leq u\leq v\); exchanging \(u,v\)
covers the other order. Completeness, continuity of each bounded
operator \(S.E(t)\), and the cofinal time shift make the limit
time-fixed. The fixed-vector pairing calculation agrees with the
source's identification of the existing map `S.orth`.
No positive gap or decay rate is used in these steps.
[Direct proof and its endpoint characterization][core]

## 4. Arbitrary transverse displacement

In `Ground.receives`, the source quantifies over an arbitrary
\(s:\mathbb N\to\mathrm{Cross}(\mathrm{timeAxis})\).
Its values need not stay bounded or converge.
The exact hypothesis `H : Steady V` fixes the target
\(V.\mathrm{flow.orth}(x)\) for each of these translations.
Isometry then gives the source's two-term estimate

\[
\begin{aligned}
&\left\|V.\mathrm{flow.U}(s(i))
 \bigl(V.\mathrm{flow.E}(u(i))v(i)\bigr)
 -V.\mathrm{flow.orth}(x)\right\|\\
&\quad\leq
 \|v(i)-x\|
 +\left\|V.\mathrm{flow.E}(u(i))x
       -V.\mathrm{flow.orth}(x)\right\|.
\end{aligned}
\]

Each term has its own eventual \(\varepsilon/2\) bound.
There is no displacement-dependent constant. The proof does not
need a continuity assertion for the varying sequence \(s(i)\).
The supplied `Steady` condition is essential to fixing this
particular target. [Actual direct proof][moments]

The separate `Ground.inert` statement takes
\(S.\mathrm{Hierarchy}\), a source rotation object, and its
\(\mathrm{Oriented}\) receipt. The note correctly leaves that
rotation argument upstream. [Exact upstream statement][inert]

## 5. Anchoring, time order and the complete operator product

I checked the recursive definitions of `flight`, `line`,
`all`, `starU` and `door`, followed by every branch
of `future_train`. The induction holds for each fixed finite
list of complete distinct words. `line` retains the earlier/later
ordering of the list. The argument never rearranges its factors.

In the cons step, the actual gap and displacement are the source's

\[
Y(i)=v.2(i)-w.2(i),\qquad
p(i)=Y(i)(\mathrm{timeAxis}),\qquad
D(i)=\mathrm{Real.toNNReal}(p(i)-d).
\]

The width \(d\) is chosen once for the fixed first positive word.
The condition \(p(i)\to+\infty\) gives both \(D(i)\to+\infty\)
and the eventual identity \((D(i):\mathbb R)=p(i)-d\).
Together with the source \(\mathrm{SEP}\), the displacement
calculation is exactly

\[
(D(i):\mathbb R)\,\mathrm{basis}(\mathrm{timeAxis})
 +(b(i)).\mathrm{val}
 +(d:\mathbb R)\,\mathrm{basis}(\mathrm{timeAxis})
=Y(i).
\]

On the intersection with the induction hypothesis's positive-word
tail, the source's full `entering` word therefore equals the
anchored concatenation. The otherwise-empty branch of `door`
does not enter those eventual identities.
[Whole induction][moments] · [Exact displacement map][lift]
· [Slab positivity and concatenation][slabs]

The bounded operator \(\mathrm{P.place}(d,w.1.\mathrm{val})\)
is fixed during this limit. Its continuity is therefore sufficient;
no operator bound uniform over all word lists is being asserted.
The calls to `atBirth`, `across` and `reads`
identify its input with the same actual word vector.

The source `squeezed` and `standing` identities then preserve
the full ordered product acting on \(V.\mathrm{omega0}\).
Their use in the induction is valid under the original
`Steady V` premise. I checked their bodies and the
`future_reach`, `coming`, `overline` and `spots`
connections. The result retains every whole-word factor of
\(\mathrm{starU}\).
[Original operator identifications][compress]

## 6. Vacuum pairing, fixed placements and the final consumer

For the empty train, `inside` uses the hierarchy's actual
zero-arity normalization and `nil_norm`. For a nonempty
positive train, eventual positivity yields eventual distinctness
of the original full train after translating back.
Only then is the table's translation-invariance law applied.
The Gram equality pairs the complete anchored word with the
actual empty-word vector. Its limiting scalar is

\[
\left\langle V.\mathrm{omega0},
(\mathrm{starU}\,P\,(q.\mathrm{map}\,\mathrm{Prod.fst}))
 .\mathrm{val}(V.\mathrm{omega0})\right\rangle.
\]

There is no step that factors this expression into individual
scalar expectations. In particular, this calculation imposes
neither `UniqueHeat` nor a one-dimensional time-fixed space.
[Positive-train pairing][moments] · [Normalization and Gram law][schwinger]

The `place_exists` body makes one fixed translation of each
complete word, then chooses one finite positive slab width for that
translated word. Its choice precedes the train parameter \(i\).
The compensating displacement subtraction in `fix` leaves
each translated car exactly unchanged. For an earlier/later pair,
the new time gap is the old time gap plus the fixed number
\(a(\mathrm{timeAxis})-b(\mathrm{timeAxis})\), preserving
its divergence.

I checked `fixes`, `fixes_M`, `fixes_y`,
`fixes_star` and the final `arcs` substitution.
The product identity is proved by list induction with the same
factor order. Finally, `Ground.alter` calls `arcs`
on the two actual trains before comparing their expectation limits.
This verifies the stated downstream placement of the train theorem.
[Placement existence][mixture] · [Exact final train theorem][moments]
· [First downstream consumer][permute]

## 7. Accepted scope

The note correctly reconstructs the norm-limit calculation,
the arbitrary-transverse two-term estimate, the anchored whole-word
induction, scalar pairing and fixed-placement reduction.
It correctly keeps the following as supplied inputs:

- the actual hierarchy and chamber;
- the existence and bounds of the original slab family;
- the rotation argument supplying `Steady V`;
- the original ground-space maps and complete-word operator construction.

The result is pointwise in each fixed finite train, with its stated
time-separation hypotheses. No uniform rate over arbitrary trains,
spectral gap, scalar factorization or new formal-replay result is
claimed by this acceptance.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[flow]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Flow.lean
[core]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Core.lean
[moments]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Moments.lean
[inert]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Lean.lean
[lift]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Heat/Lift.lean
[slabs]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Slabs.lean
[compress]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Compress.lean
[schwinger]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Schwinger.lean
[mixture]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Phase/Mixture.lean
[permute]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Permute.lean

