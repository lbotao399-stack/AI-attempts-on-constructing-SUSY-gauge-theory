# Author receipt: complete original Ward numerator

- Human operator: Li Botao.
- Actual author and local verifier: ChatGPT, GPT-6 Astra Pro, `/root/mass_domain_research`.
- Scientific input: `30810e06fc34b9fec1fdde22d1fe6f96723cf292`, open PR 166, Issue 149.
- Intended repository directory: `n1/research/cliff40_20261126/15/b08_numerator_conditioning/mass/`.
- No remote writes, canonical ledger edits, or score changes were made by this author.
- This is an author receipt, not an independent analytic review or external referee report.

## New proved statement, conditional only on the pinned accepted inputs

For every allowed period and every inverse coupling at least four, the complete original Ward numerator has exact degree `12*N**4-2*t`, with highest coefficient `-2*B(t-1)*E(t-1)` and explicit positive lower bound
`288*exp(-48*beta*N**4)/(10816*beta**2)**(2*N/3)`.

The numerator of its exact quotient mass derivative has degree
`24*N**4-4*t-2`, highest coefficient `8*B(t-1)*B(t)*E(t-1)**2`, and lower bound
`884736*exp(-96*beta*N**4)/(10816*beta**2)**(4*N/3)`.

The new calculation is the complete `S_0` highest coefficient and its substitution in the original numerator. Transfer signs and absolute constants are imported from the accepted determinant theorem. Exact defect coefficients follow from the complete original Ward identity, including its cubic term.

## Failure boundary

No physical common-root exclusion has been proved. The explicit algebraic fixture preserves all calculated coefficients, original Ward algebra and source degree bounds, but it has a common zero with a nonzero removable quotient. It is not presented as a Wilson model or a replacement field calculation.

The normalized estimate in equation (22) is an imported-calibration corollary. It does not establish that the actual tuning mass lies in the calibrated interval, or that the normalized numerator is sufficiently small there, or that the required interacting running trajectory exists. No additional score credit is requested.

## Review correction applied

The distinct conditioning reviewer requested the inherited qualification that the Berezin mass-derivative identity applies to insertions with no explicit mass dependence. The proof now states that qualification. The original currents used for the numerator satisfy it; no coefficient or conclusion changed. The 36-check replay below was repeated after the correction.

## Executed verification

Command, from this directory:

```sh
python3 -I -B verify_full_ward_numerator_calibration.py --output verification.json
```

Observed exit code: zero. Runtime: Python 3.12.14, SymPy 1.14.0.
Result: **36 declared exact finite checks passed**. These include all 72 complete `S_0` plane/readout traces, 72 complete original `chi` traces and 36 complete `T_0` traces. Trace entries are not counted as separately declared tests. All six immutable dependency copies passed byte count, SHA-256 and Git blob checks.

The finite verifier does not execute the compact gauge integral or establish the analytic full-transfer theorem. Its algebraic obstruction fixture is separately identified in its output.

## Frozen author files

| File | Bytes | SHA-256 |
|---|---:|---|
| `full_ward_numerator_calibration.md` | 15486 | `5a1ae0486b6a85c8a820f0b79307e6d11bfc9a8360bd40194cf8246e6b393aa7` |
| `verify_full_ward_numerator_calibration.py` | 16461 | `794583160d1cc7ddb03c116b76a386897963ce3b08a665a1bbbb88d258ab06b0` |
| `source_registry.json` | 5520 | `59aaae6c682ba27c319b5d7e5fced13377ef0c16c74a16639b1cba50f3a2d14c` |
| `verification.json` | 3793 | `ad5ba721278ca1b8ee23054cb8c9b04af3177caecb843e0c5cb7c63d335915cf` |

Any post-review modification to these files requires a new replay and an updated receipt; no checker outcome is claimed for different bytes.
