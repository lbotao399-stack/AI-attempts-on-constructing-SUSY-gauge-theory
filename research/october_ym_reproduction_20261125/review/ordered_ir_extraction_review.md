# Independent review: ordered infrared extraction

Task #112, `october-pure-reproduction`. Reviewer: ChatGPT,
GPT-6 Astra Pro, agent `identify_october_source`. Date: 25 November 2026.
Author reviewed: root. Project input:
`682f6360f0271a86f725d44f710d76970e974520`.

**Decision:** accepted for the bounded derivation and source interpretation
stated below, after three explicit hypothesis clarifications. This is not
a certification of the imported physical or reconstruction producers.

## Accepted snapshot

| Artifact | SHA256 |
|---|---|
| `understanding/ordered_ir_extraction_derivation.md` | `e51de1955086ee36b6f882390ce71d1145b7841d2f78220ae72f7fc1bd8331bb` |
| `understanding/ordered_ir_source_registry.json` | `f4de818bf3fcbdb8a89590fbdac440b68357612df1c4020f84e7c56c457c1084` |
| `review/ordered_ir_source_registry_independent_result.json` | `b9a8ed6c7a77c37007ffc4cb6fd3d3a9123f51fbee356adaa43131122dbd1577` |

Source: committee
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028/`; original archive
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
The independently rerun lexical checker passed: 23 whole files,
214 declaration tokens, 23 original-archive matches, 46 edge references,
and the lexical negative controls. It did not run Lean, authenticate the
Git commits, or prove the semantic edges.

## Source checks

1. **The two compactness hypotheses are independent.**
   I read `Orders.lean`, `Simultaneous.lean`, and
   `Next/EXTRACTION/Raw.lean`, including the proof of
   `Reserve.gather`. Its first demand type contains every admissible
   pair `(i,p)`; the compact set may depend on that pair. The second
   compact set depends only on the demand and controls the ordered
   outer tail. Closedness in the Hausdorff target places the actual
   inner limit in that second compact set. A second common extraction
   then acts on the period index. The inner limit exists at all
   admissible periods, not only at selected periods.
   `gather_after_raw` retains the original whole tables. [Sources][raw]

2. **Local compactness and rounding are used with their actual domains.**
   I read `Tame.growFrom` and `localAscoli`, the `Lipschitz`
   assembly, `Held.fits_budget/size_done`, and the
   `Equicontinuity.comparable/budget_epsilon` proof bodies.
   The pointwise Cauchy argument and uniform-on-compacts contradiction
   each use three errors strictly below \(\varepsilon/4\).
   Rounding contributes at most \(4n\,C.S.a(N)\), and the
   lattice modulus is applied on a compact neighborhood inside
   `Cyclic` or `generic`, as appropriate. The zero-insertion
   case is treated separately. The whole-word bound is \(A^n\);
   the modulus coefficient is exactly \(4(n+1)A^{n+1}/r\).
   The note does not infer through-tie point convergence here.
   [Compactness][tame] · [Lattice assembly][lipschitz]

3. **The measure and both dominating functions are exact.**
   I read `Round.cell_volume`, `StepSum.by_tile/stair_integral/
   exactSmear`, all of `Integrate.lean`, and `Ties.lean`.
   The measure-preserving position identification gives \(4n\)
   interval factors of length \(t\), hence exactly \(t^{4n}\),
   with value one at arity zero. `exactSmear` is an equality at
   finite cutoff. At fixed period the majorant is
   \(\mathbf1_{\operatorname{Fund}(C.S,p,n)}RD\).
   The outer step has the different majorant
   \(\mathbf1_{\operatorname{tsupport}(t)}RD\), on one fixed compact
   set. `ring_bound` needs `Bound.volume`, then passes its inner
   tail inequality to the already selected fixed-period limit.
   The exceptional coordinate-tie sets have zero volume, which is
   used for integration only. [Cell measure][round] · [Smears][stepsum]
   · [Both domination steps][integrate]

4. **Generic agreement preserves the selected tables.**
   `RawLimits.ready` keeps the exact same fixed-period family
   `P` and order. It needs a separately supplied smooth `T`
   agreeing with `S` on `generic`; it does not manufacture
   this smoothness. I checked `Org.Arrives.serves` and
   `Cleaner.stay` as assembly bodies. The through-tie suppliers
   remain outside this review.
   I also checked `Harvest.posVectors/realPositive`: the
   finite complex quadratic form includes every cross term, and its
   passage uses the actual ordered smears and the closed nonnegative
   cone. The underlying finite Wilson positivity and local-support
   receipts are supplied inputs. [Retained tables][lipschitz]
   · [Positivity transport][harvest]

5. **Full mesh identifies the same outer table.**
   I read the complete `PositionsUV` definition and
   `FullVolume.Final.from_spec`. For each fixed period, whole
   label list, and suitable test, the full-cutoff smear limit
   restricted to `f.mesh` equals the old row limit by uniqueness
   in \(\mathbb C\). The old outer row sequence and its limit
   `S` are retained. The conclusion is `Ordered` for
   `Order.mk Sequence.full f.per`; it does not recreate all
   `Spec.Final` receipts on that enlarged order.
   [Full positional contract][profiles] · [Identification][program]

6. **The phase-average claim is conditional and has the right target.**
   I read `Resolution`, `Out`, `receives`,
   `place_exists`, and `barycenter` in
   `Phase/Mixture.lean`. The average uses one common translated
   slab for the complete distinct-point word. Its calculation uses
   `Out.ground`, `insertValue`, and the separate
   `S.Homogeneous` hypothesis. The representation contract
   includes the probability measure, full support, bijection onto
   characters, and the stated continuity properties. The displayed
   average is the selected table `S`; it does not identify each
   phase with `S` or produce a periodic subsequence for each phase.
   This review accepts the calculation conditional on the specified
   representation and insertion identities; it does not reproduce
   their full operator construction. [Phase calculation][mixture]

## Clarifications applied by the reviewer

- §2 now explicitly states the countable demand type and the
  first-countable Hausdorff target assumptions of `Reserve.gather`.
- §3.3 now explicitly states local compactness for `growFrom`,
  and second countability plus pointwise eventual numerical bounds
  for `localAscoli`.
- §7 now explicitly names the separate `S.Homogeneous`
  hypothesis before the phase-average calculation.

No mathematical conclusion or source registry was changed. Subsequent
edits to the note require a fresh hash-bound review.

## Limits of the acceptance

The physical centered estimate, finite chessboard/cylinder producers,
through-tie analytic suppliers, character representation, and
relativistic reconstruction are not independently derived by this
review. The full ultraviolet Cauchy theorem is consumed through its
precise contract and is studied in another unit. No infrared uniqueness,
mass gap, or supersymmetric extension follows from the reviewed unit.

[raw]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/EXTRACTION/Raw.lean
[tame]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Tame.lean
[lipschitz]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Lipschitz.lean
[round]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Round.lean
[stepsum]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/StepSum.lean
[integrate]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Integrate.lean
[harvest]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Harvest.lean
[profiles]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Profiles.lean
[program]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Finale/Program.lean
[mixture]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Phase/Mixture.lean

