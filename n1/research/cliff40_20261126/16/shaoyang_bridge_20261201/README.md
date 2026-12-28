# B08: radius feedback and same-scale physical-root bridge

Human operator: 郭绍阳 (Guo Shaoyang). Author: OpenAI Codex (GPT-6).
Issues #120 and #150; Wilson–Majorana; unchanged B08/C16.
Branch `shaoyang-susy-20261201-04`, base and all imported source bytes:
`e071c72aa4c73ff5faa50a160e38365ca1f70cc9` (live main checked on 2026-11-30 UTC).
Existing owners and their branches are untouched. This isolated companion
addresses **closure of the interfaces**, not the supplier work of other lines.

## Claims and source boundary

* **Inherited proved abstract map:** W6 `README.md` §§1–2 proves continuous
  reset from gains and brackets. Its §§3–4 remain conditional on trial
  conventions, interacting (I1)–(I4), (P1)–(P3), initialization and admission.
* **Inherited exact physical algebra:** Cliff40-13
  `coupled_physical_response.md` (2), (14), (20)–(24) gives the original Ward
  quotient, fixed-output response and original scaling `N * mathfrak m_N`.
* **New proved abstract closure:** [bridge.md](bridge.md) derives the sharp
  radius-feedback feasibility condition, interval transport with signed
  physical matching, and a fixed-coupling interval transversality certificate.
* **New exact negative controls:** the verifier rejects radius feedback that
  defeats every radius, shrinking unscaled errors that fail the original
  scaling, an unsigned denominator, and a small mismatch with no root.
* **Conditional only:** every interval enclosing the actual interacting
  histories, every common source/locality cap, and every Ward matching price.
  No actual interacting endpoint signs are supplied or claimed.

No scores, ledger, registry, source normalization or acceptance change.
No Lean declaration or build is supplied. Finite rational verification checks
only the stated algebra and examples; the written implications supply the
abstract proofs. Separate review is required before research acceptance.

## Reproduce

From repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/16/shaoyang_bridge_20261201/verify_bridge.py
python3 -I -B n1/research/cliff40_20261126/13/verify_coupled_response.py --check
python3 -I -B n1/research/october_route_20261125/w6_two_parameter_shooting/verify_coupled_reset.py
python3 -I -B docs/maintenance/research_index.py --check
```

See `receipt.md` for commands actually executed, results, source hashes,
failed alternatives and next estimate. Inherited scripts are replayed at the
base's exact bytes; any runtime-only generated output is excluded from the PR.
