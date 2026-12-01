# Independent review: slab operator norm derivatives

Decision: accepted unchanged within the stated bounded scope.

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/pure_ym_replay`.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Human operator: Li Botao. Date: 25 November 2026.
Task: `october-pure-reproduction`, issue 112.

## Frozen objects

| Object | SHA-256 |
| --- | --- |
| `understanding/slab_norm_derivatives_derivation.md` | `f2a5ab476dedfcd493edf45bd19f194c383cbc151744b5537730c92d94a77419` |
| `understanding/slab_norm_derivatives_source_registry.json` | `2d83497efc2fce097ecbe9fc5e94902b1dd3b1f4c5f021aacea57eef6cb52b97` |
| Author registry receipt | `0c59813b3d3373c495596ff47318fbc99c395811d33230d9a00c1053f20d11dc` |
| `review/slab_norm_derivatives_registry_independent_result.json` | `0c59813b3d3373c495596ff47318fbc99c395811d33230d9a00c1053f20d11dc` |

The review uses committee source
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
package `submissions/openai-20261028`, and the local comparison archive
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
Project input is `682f6360f0271a86f725d44f710d76970e974520`.

## Reading and identity checks

I read the complete mathematical note and all of `Work/B02.lean`,
`Work/B02/Analysis.lean` and `Work/B02/Slab.lean`. I separately read the
critical definitions and proof bodies for `DiffPlan.derivative_slot`,
`Table.agrees` and `at_project`, the full reflected-word ordering and Gram
identities, `affordable`, `Spread.AllCopy` and `Laws`, and the Gram
`stems`/`whole` dense-range argument. I checked the original position norm,
`Points.flatten` and the native position-direction convention, without
replacing the complete field labels by components.

I also read both B02 applications in the complete `Bid.Looms` proof, the
`Scripts`/`Vendor` contracts, the complete `Loom.cleanse` proof, and the
actual `Next.Phase.vacuum` and `material` bindings.

The independent registry invocation passed 20 whole-file identities,
142 exact declaration locations, 20 standalone-archive comparisons and
114 referential supplier checks. Its inspection classifications are
70 definitions/contracts, 67 proof bodies and 5 explicit imported
boundaries. The negative controls passed. Its receipt is byte-identical
to the author's receipt. These are lexical and identity checks, not Lean
elaboration or automatic semantic proof verification.

The separately recorded pinned Mathlib file
`Mathlib/Analysis/Calculus/MeanValue.lean` has SHA-256
`27a7aeff2b82764662161e427cd5cafa977430af16a3b24b2495f76c3ba36a97`.
I independently recomputed this hash and read the direct segment reduction
in `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le` and the
fixed-linear-map subtraction proof in its primed variant. This library
file is additional to the 20 project files counted by the registry.

## Mathematical checks

1. **Common open domain and exact buffer.** The equivalence between
   `Slab a d (realize v x)` and `region a d n` retains positive width,
   distinct positions and every strict time inequality. The domain is
   independent of the labels. From the original buffer `r`, the nearby
   bound uses `r/2` with unchanged label caps and the exact radius
   \[
   C^n\left(\frac{n}{r/2}\right)^{kn}
   =2^{kn}C^n\left(\frac nr\right)^{kn}.
   \]
   No additional power of two or unstated uniformity over raw labels is
   introduced. The empty word gives radius exactly one.

2. **The same original class system in every chamber.**
   `nextToken P p j` uses `S.project`, `P.deriv` and
   `S.representative` even when the Gram chamber belongs to `T`.
   `T.respects S` supplies only forward inclusion of all-exterior null
   relations. The finite replacement proof of `at_project` and the exact
   right-inverse equality `S.rep` justify the raw evaluation identity.
   No reverse inclusion or null-space equality is assumed.

3. **Whole-word derivative and fixed exteriors.** The arbitrary-slot
   identity is transported from the first slot by the original swap and
   its chain rule. In `observed_placement` the complete left reflected word
   and complete shifted right word stay fixed. The three strict time
   ranges ensure distinctness before the original whole-word permutation
   is used. The source reflection retains its position reflection,
   reversed order and full reflected-label action. `headL` differentiates
   only the moving configuration. The resulting `plant_deriv` has exactly
   `observe.comp columnD` as its real Fréchet derivative.

4. **Actual Gram norms before density.** `stem_derivs` extends the
   identities to all finite word sums, with complex conjugation on the
   left coefficients and ordinary complex linearity on the right.
   The bound uses `‖J.stems u‖‖J.stems v‖`, including null formal sums,
   rather than a norm on their coefficient lists. The closed two-variable
   inequality extends by `J.whole` to every pair of Hilbert vectors.
   Testing its first argument at `Z v`, with the zero case separated,
   gives the full operator norm bound. No smaller test space is
   substituted for the entire Gram Hilbert space.

5. **The remainder establishes continuity.** Composition norms and the
   fixed-linear-map mean-value inequality give
   \[
   \|f(y)-f(x)-B(y-x)\|\le C\|y-x\|
   \]
   from the scalar derivatives and the candidate bound
   `‖f'(z)-B‖≤C` on a convex set. The constant is uniform in the observing
   vectors after their actual Hilbert norms are included. Setting `B=0`
   establishes local Lipschitz continuity in operator norm. The proof
   does not assume that continuity in order to obtain the remainder.

6. **No circular differentiability argument.** The candidate
   `columnD` has a finite local bound from full changed-label placements.
   First every label placement becomes norm continuous. Their finite
   linear combination then makes `columnD` norm continuous. Applying the
   remainder again with `B=f'(x)` and every positive `c` gives the genuine
   Fréchet derivative, with the zero increment included and no division
   by its norm. Induction quantifies over all complete raw-label tuples,
   so every changed-label tuple is available at the next order. The
   resulting `ContDiffOn ℝ ∞` is the asserted all-finite-order operator
   norm regularity on the strict open slab domain.

7. **Endpoint and both actual uses.** `Work.B02.answer` returns the same
   spread's supplied cap, regularity and exact positional field. Its
   proof obtains smoothness from `T.Hierarchy` and does not separately
   use the unused original `S.Hierarchy`/`S.Symmetric` arguments. In
   `Looms.first` the input is the unselected spread with `T=S`. In
   `Vendor.bags` it is B13's spread on a character chamber with
   `Scripts.sees` and `Scripts.deriv`, still using the differential plan
   of `S`. `cleanse` fixes all character chambers before the common
   horizon and selected character, then asks for the selected chamber's
   spread. The note states this binding order correctly.

## Acceptance boundary

No correction to the frozen note or registry was required. Acceptance
covers the displayed argument and its recorded original source
suppliers. The all-copy estimate's mixed-cell production, production of
the original kernel derivative identities, and the underlying general
Hilbert and calculus libraries remain explicit inputs. There is no
claim of regularity across coincident positions or slab boundaries,
derivatives of width, or a new supersymmetric result.

I did not run any additional Lean command for this review. The original
official replay and its supplementary queues continue unchanged. This
source/mathematical review is separate from, and does not certify
completion of, the pending formal acceptance gates.
