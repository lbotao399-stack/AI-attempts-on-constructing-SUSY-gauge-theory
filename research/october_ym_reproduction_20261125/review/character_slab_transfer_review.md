# Independent review: sharp slab transfer to every character

Decision: accepted unchanged within the recorded scope.

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/pure_ym_replay`.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Human operator: Li Botao. Date: 25 November 2026.
Task: `october-pure-reproduction`, issue 112.

## Frozen bindings

| Object | SHA-256 |
| --- | --- |
| `understanding/character_slab_transfer_derivation.md` | `92b07f986f61bf150e12ab73cf3db939c69942e33fa56f2c05a3e9311f6b72d7` |
| `understanding/character_slab_transfer_source_registry.json` | `d5b9a3b2e8284b6fa74204b0e5508e8c02f1703f9663e27292a0e025cad73536` |
| Author registry receipt | `4ac7b3005e2ce588ed9ce572424af3ec9a94c386d8dde19f075d86bc4a3dfbdc` |
| `review/character_slab_transfer_registry_independent_result.json` | `4ac7b3005e2ce588ed9ce572424af3ec9a94c386d8dde19f075d86bc4a3dfbdc` |

Committee source:
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
package `submissions/openai-20261028`. Standalone comparison:
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.

## Read scope and independent checks

I read the complete frozen note, all of `Work/B13.lean` and
`OS/Train.lean`, the original `Ground.X`, `standing` and `slim` bodies,
`Retain.pops`, the complete-word Gram and reflected-word contracts,
the original slab multiplication/adjoint proofs, and the dense
`Gram.by_bud`/`by_bound` extension arguments. I checked B13's exact
`Bid.Looms` use, its subsequent B02 invocation and the character-chamber
choice order in `cleanse`.

The independent registry run passes 13 whole-file identities, 68 exact
declaration locations, 13 standalone-archive comparisons and 59 supplier
references. Inspection counts are 37 definitions/contracts, 26 proof
bodies and 5 explicit imported boundaries. The negative controls pass.
The independent receipt is byte-identical to the author's.

The additional pinned Mathlib file
`Mathlib/Analysis/InnerProductSpace/Adjoint.lean` has independently
recomputed SHA-256
`3a03237e322f46818a05cee6d872516914748edb53e697776277f26305522056`.
I read the direct proof of `ContinuousLinearMap.norm_adjoint_comp_self`:
composition gives one inequality and the adjoint inner-product identity
plus the norm bound gives the converse. This is an additional manually
checked library file, outside the 13 project files.

## Mathematical conclusions checked

1. **Train order and exponents.** One complete `ride` step applies
   the original insertion and then its reflected insertion. The operator
   order is exactly `u.adjoint.comp u`. The whole `Ground.X` map remains
   a map from `V.D` to the full `V.H`. Its norm grows by `D^(2*n)`.
   The two appearances of that map in the complete Gram diagonal give
   exactly `D^(4*n)`. The base case and the case `D=0` in these estimates
   agree with the source.

2. **One fixed character, complete words.** `P.receives` and
   `Retain.pops` evaluate the whole reflected word followed by the
   whole positive word. `Ground.slim` gives its exact full adjoint
   product. The resulting train constant is
   \[
   \|f\|\,\|\operatorname{Ground.X}(A,v)\|^2.
   \]
   It may depend on the fixed character and the full exterior `v`;
   it is independent of the train length. The proof requires continuity
   of the character, with no premise `‖f‖≤1`, uniform bound over all
   characters, measure-support argument or character-order transfer.

3. **All finite word sums before extension.** The original `fed`
   and `size` proofs first give the power growth for each scalar
   multiple of a complete word, then for every finite formal sum.
   `Drive.against` uses the adjoint relation on those sums and their
   actual Gram Hilbert norms. Its normalized supremum obeys
   \[
   d(n)^2\le\|Xv\|d(2n)\le\|Xv\|s,\qquad
   s\le\sqrt{\|Xv\|s},\qquad s\le\|Xv\|.
   \]
   The final full-span bound is `‖X(Av)‖≤D‖Xv‖`. It kills null
   inputs and invokes the original dense extension. The fixed
   character/exterior growth constant disappears from this final bound.
   It is never replaced by a coefficient norm.

4. **One operator, sharp bound including zero.** `actual` first
   chooses `U` using the strictly positive trial bound `c+1`, where
   `c=‖A.place d w‖`. For every sharper `D>c`, the new operator has
   identical action on all complete word vectors, so `by_bud` makes it
   equal to that same `U`. If `‖U‖>c`, choosing
   `c<D<‖U‖` contradicts its norm bound. Hence `‖U‖≤c`, also for
   `c=0`. No division by `c` or limit of different operators is used.

5. **Choice before all caps.** `answer` chooses one operator for
   each width and complete word before taking the grade and raw-label
   norm caps. Invalid arguments receive zero and have vacuous readback
   obligations. Valid arguments obey the sharp comparison. Thus the
   same original `K,J` from `A.Laws.cap D R` work for the entire new
   spread and all valid words, widths and buffers. These witnesses can
   be reused in every supplied character chamber.

6. **Actual quantifiers and assembly.** The result applies to each
   character table supplied with its hierarchy and whole-word readings,
   before almost-everywhere unique-heat selection. `Looms` next applies
   B02 to this very spread using the same original differential plan,
   `Scripts.sees` and `Scripts.deriv`. The note correctly distinguishes
   this all-character bound from the later almost-everywhere uniqueness
   conclusion and from a cutoff-limit assertion for a selected table.

## Scope of acceptance

No mathematical or editorial correction was requested. The original
unselected all-copy estimate, Steady condition, complete-word identities,
character-table construction and resolution remain explicit suppliers.
The general Hilbert and completion library is not reproved here.

This is a distinct source and mathematical review of the frozen unit.
The source checker verifies local bytes and declaration locations;
it does not elaborate Lean, authenticate remote history or prove supplier
semantics. No additional Lean command or source modification was made.
The original official replay continues, so this acceptance does not
claim completion of any still-pending formal replay gate.
