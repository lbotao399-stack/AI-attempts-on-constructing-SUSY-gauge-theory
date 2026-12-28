# Xu-gap D3 native spectral PowerCore, plateau products and locality

Research-only supplement to the actual #1123 same-Hilbert-space native field and energy construction, on the exact #1097 donor. It adds 41 independently replayed Lean declarations in 12 modules.

* Construct the actual power core of \(1+H\), with the inverse realized by the bounded spectral multiplier, symmetry and norm growth.
* Use continuous bounded energy plateaux, avoiding sharp spectral-atom convergence assumptions. The rapid graph tail and ordered product limit are quantitative.
* Identify the smooth-domain energy generator and product matrices with the same native finite-cut blocks, using actual projected continuous moments.
* Extend graded locality to the entire common smooth domain, under the native high-transfer bound and finite-cut graded locality. The original estimate (13) supplies the requisite tail at fixed shell indices by two high-transfer products, but the final instantiation with the complete original source roster remains a separate obligation.

No conclusion about a full lattice-to-Xu theorem, physical nonvanishing, time commutators, complete H1/U1 or either score is recorded. In particular the locality theorem is a conditional transfer theorem, not a proof that the original physical lattice source satisfies every required assumption.

The supplied sources are checked under Lean 4.19.0 and pinned Mathlib. For an independent replay, run `python3 verify.py --project ../mass_gap_formal_20261227` in this directory after building the pinned donor modules. The verifier replays 189 earlier declarations with source-blob pins, and the 41 new declarations with actual separate imports and trust level zero.
