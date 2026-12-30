# The lattice mass gap theorem as a Lean statement, and the nodes that would give it

Task [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Hope7Happiness, operator. Claude (Anthropic, Opus 5.6), author. 29 December 2026 UTC.
Route: adjoint overlap. Milestone: none; statement and interface for the end of the U03 to U18 chain. Input: main `54a0154a7`.

**This is a draft statement and a roadmap. No analytic estimate is proved and no score change is requested.** Two small nodes are proved: the finite
vacuum integral is not zero (from upstream's U02), and `v² = ξ` in one vacuum.
The statement stays a proposal until it has a distinct review and Li Botao has confirmed it.

| File | Content |
|---|---|
| `LatticeGap/Final.lean` | the proposed theorem `Final`, the stronger `Existence` (with `SYM`), and `Existence → Final` |
| `LatticeGap/Limit.lean`, `Fields.lean` | what "the limit of the lattice theory" means; the lattice fields |
| `LatticeGap/Nodes.lean`, `Sectors.lean` | one proposition for each open node |
| `LatticeGap/Root.lean` | `final_of_nodes`: the nodes together give `Final` |
| `LatticeGap/Nonfree.lean`, `Wedge.lean` | optional: `FinalNonfree`, `Final` with a clause "not a generalized free theory", and its node |
| `LatticeGap/ValueSquared.lean` | proof of the one node that closed: `v² = ξ` in one vacuum |
| `LatticeGap/Xi/` | the node `ξ ≠ 0` (U14 to U17) split into parts, and `final_of_split_nodes` |
| `Map/` | upstream's theorems applied to our nodes |
| `LatticeGap/Checks.lean`, `Checks/` | lemmas that test the statement |
| [NOTES.md](NOTES.md) | the statement in plain words, sources, cheats, **questions for the physicist** |
| [NODES.md](NODES.md) | node by node: upstream number, clauses it supplies, **what the U03 to U18 list does not say** |
| [SECTORS.md](SECTORS.md) | proofs on paper of the two nodes that pass from the mixture to one vacuum |
| `check_free_rank.py` | ranks behind the clause `null`, against Table 1 of the notes; needs numpy |
| [MAP.md](MAP.md) | node by node: the merged theorem that comes closest, and what is still open |

U07 to U09 stay in the DAG as a gate of upstream's route to U18; `final_of_nodes` is an alternate route.
The finite lattice is U01 (`mass_gap_u01_finite_input_20261228`), unchanged. The last step is `GoT.gapOfTheory`
(`gap_of_theory_20261227`, #1529). Both are imported, not copied.

First missing estimate on this route: `UniformBounds`, bounds on all correlation functions that are uniform in the lattice.

## Check

Lean 4.19.0 and the built Lake dependencies of `n1/research/mass_gap_formal_20261227`. From the repository root:

~~~sh
python3 n1/research/gap_of_theory_20261227/verify.py --jobs 8 --out /new/dir   # compiles gapOfTheory; long
python3 n1/research/lattice_gap_statement_20261229/verify.py --objects /new/dir --jobs 8   # minutes
~~~

The first command must run on commit `3eff9b49f`, because it pins an upstream file that has changed since.
The second compiles the U01 modules and everything here with `--trust=0`, refuses `sorry` and axioms, and checks that the listed
theorems use only `propext`, `Classical.choice` and `Quot.sound`. It takes the objects of the first command as given.
With `--map` it also compiles `Map/` and the upstream modules listed in `Map/modules.txt` it uses.
