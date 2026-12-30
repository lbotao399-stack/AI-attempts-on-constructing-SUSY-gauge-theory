# Construction Lean Coverage Map

For the adjoint-overlap route, [task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), crosswalk and verification.
This research index tracks what still has to be proved in Lean. It leaves the
[reviewed assessment](../../milestones/CONSTRUCTION_SCOPE_CURRENT.md#L8-L21)
and the [ledger](../../milestones/ledger.json) unchanged.

**[Read the 103 gates](GATES.md)** · [Inspect the Lean statements and premises](PROOFS.md) ·
[Search the 322 acceptance clauses](CLAUSES.tsv) · [Follow the five seed inputs](SEED.md)

## Reading a row

Start with the remaining obligation, then open the declaration in the linked
proof table. The clause numbers are one-based within each atomic gate.
The original acceptance text, parent ID, scope boundary and route amendments
are preserved in the clause table. A route amendment can apply to the whole
gate. Its repetition beside the clauses adds no new items to the count.

| Stage | Evidence required here |
| --- | --- |
| Unmapped | No qualifying proof has been linked to this item in the inspected set. Other formal work can exist. |
| Conditional | A checked component is linked with an explicit account of what it proves and what it retains. This includes algebraic steps and partial results with no remaining hypotheses of their own. |
| Physical inputs discharged | All clauses and route amendments are realized for the same specified physical data. Each remaining hypothesis has an upstream supplier with matching domains and limits. |
| End-to-end kernel replay | The instantiated chain from the original regulator through this gate is assembled and replayed in the kernel, including the interfaces between suppliers. |

The present generator only emits the first two stages. The higher stages
require new evidence and review of the assembled statement. No promotion
is inferred from filenames, citations, compilations, axiom counts or the
number of declarations. **No whole gate is certified here.** The fraction
of the construction completed in Lean is unknown.

## Audit scope

The snapshot is [0592fd543](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/0592fd543e3046637c38069e0917481e4c576747).
The official 1.40.0 ledger has 2,169 adjoint-overlap closure citations to
773 distinct revision and path pairs. Only D01.2 and E07.2 cite Lean
files directly, eleven in all. That count answers a question about the
ledger. Finding Lean work published elsewhere requires reading the actual
statements and checking their premises.

This first pass links **55 distinct theorems across 30 gates**. Some are
downstream implications. For instance [D08](PROOFS.md#d08) derives spectral
support given a charge algebra and a representation, while [D12](PROOFS.md#d12)
identifies criteria for an extreme state in a representation. Neither theorem
constructs that representation. [D01.2](PROOFS.md#d012) retains the reviewed
sequence of **positive** residual masses tending to zero, with its prescribed
subtractions. An estimate at a fixed stage does not control the sequence.

The [witness manifest](witnesses.tsv) records Git blob IDs, declaration lines
and the axiom sets reported for the checked objects. `none` denotes an empty
set. The origin column separates the following checks.

* `ledger` uses direct sources in the closure records. `note` uses the
  measured equations and conditional actions identified through cited notes.
* `finite` uses the finite SU(2) and projected-row dependency chain of
  [SeaRoots](../overlap_d01_root_orthogonality_20261230/README.md).
  `algebra` uses the individual finite identities in the repository's
  top-level Lean directory. Their constants and axiom reports were inspected
  in the corresponding build environments.
* `products` uses the independent statement and replay of
  [ordered charge products](../overlap_ordered_charge_products_20261230/README.md).
  `continuum` uses the joint [spectrum replay](../overlap_sector_spectrum_20261230/README.md#verification)
  and dependency traversal on the matched objects. The selected implications
  avoid the full `GoT.SYM` hypothesis. Their smaller premises still matter.

This selection is deliberately incomplete. The catalogue does not certify
the external review status or a mass gap. Other routes and independent gap
reductions have their own hypotheses.

## Reproduce the crosswalk

Run with Python 3.10 or later from this directory in a full source checkout.

~~~sh
python3 -I -B -W error coverage.py --check
~~~

The check recomputes the population and all three outputs, checks the
ledger digest and the source blobs, verifies the local declaration anchors
and rejects stale tables. It checks recorded metadata. It does not run Lean
or verify the mathematical interpretation of a row. Use the linked proof
packages for kernel replay. For an update, review the gate obligations in
[interfaces.tsv](interfaces.tsv), add verified declarations with their
hypotheses to [witnesses.tsv](witnesses.tsv), regenerate with `coverage.py`
without `--check`, and review the changed rows.
