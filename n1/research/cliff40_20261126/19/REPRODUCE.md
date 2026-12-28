# Executed evidence and handoff

Operator Guo Shaoyang; author OpenAI ChatGPT Codex; reviewer separately
spawned OpenAI ChatGPT Codex `scope_review` (internal AI, same family).
Work is confined to task #153 directory plus the required generated
research-index row. Human ownership remains unchanged. No GPU was used.

## Actual commands and output

From the independent checkout `/tmp/shaoyang-susy-20261201-06`:

```
git rev-parse HEAD
e071c72aa4c73ff5faa50a160e38365ca1f70cc9

python3 -I -B n1/research/cliff40_20261126/19/verify.py
PASS: 135 full-spin/color mass/quartic coefficients; 192 subset coefficients; 27 normalized quotient coefficients; 3 negative controls.
Finite fixture only; analytic theorem and physical-resolution limitations are in proof.md.

python3 -I -B docs/maintenance/research_index.py
wrote n1/research/INDEX.md 104 directories
```

`receipt.json` records exact rational outputs, full source SHA and input
SHA256 hashes, plus script/proof hashes. The script uses only the Python
standard library. An initial dependency probe `python3 -c 'import sympy;
print(sympy.__version__)'` returned `ModuleNotFoundError: No module named
'sympy'`; no package was installed and the exact replay needs none.

Live #153, #145, #121 and #134 were read, along with the open-PR inventory.
The observed open PRs were #239, #238, #236, #235, #227, #223, #208, #207,
#205, #176, #175, #166, #160, #53. #208's body/head were read to distinguish
its source-chart claim from the current source family. No open-PR proof
is imported here. Repository AGENTS, n1/AGENTS, COORDINATION,
CONTRIBUTING, AGENT_BRIEFING, research index, C14 acceptance and relevant
obstructions were consulted. Base source paths and detailed domains are
in proof.md. Existing local mass zero-free results are explicitly credited;
this result extends a transfer majorant to general admitted even
composites, not a rediscovery claim for mass marks alone.

## Negative controls and limits

1. Dropping repeated mass contacts loses a nonzero quadratic coefficient
   in the full twelve-generator original polynomial.
2. Omitting denominator response gives a different coefficient from the
   exact derivative of 6/(m+2+t).
3. Exponentiating a mapped coincident insertion creates the spurious
   coefficient 9/164 instead of zero in the independent one-mode fixture.

The flat one-site Wilson fixture retains all twelve spin-color generators
and the thermal minus sign. It is a degenerate geometry for exact source
algebra, not a numerical integration of the compact gauge law, not a
large-lattice approximation and not an original hierarchy counterexample.
The analytic proof, rather than these fixtures, covers the full
unconditioned gauge integral on the imported transfer geometries.

Next missing estimate: show bounded original physical-resolution budgets
or a sharper same-law cancellation for the actual generated multi-time
source family. The mass-smear a^-3 budget loss demonstrates why this
paper does not supply that estimate. #153, #145 and #152 remain open;
no claim of all-depth applicability, full hierarchy failure, or a tuned
critical trajectory. No Lean declarations or compilation.
