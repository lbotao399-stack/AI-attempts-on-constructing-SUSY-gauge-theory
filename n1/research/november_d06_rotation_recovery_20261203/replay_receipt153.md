# R153 evidence receipt and independent scope checks

D06 original Wilson–Majorana (Issue #300, evidence PR #303), Renko6626, native Dot root and native OpenAI Dot Astra distinct author/reviewer lanes. Research input 69caf0c6692b6756f8a5e5cd8bc94c5a71a7f525; frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. No Codex launched or steered. No external human review, complete formalization, grade change, route switch, new G or other-owner edits.

Live inputs at start: main e0db2ff6877dbcad0645d7fe72ad54e410580f7c, original branch 69caf0c6692b6756f8a5e5cd8bc94c5a71a7f525, original tree db2c3090dbd7fdafcc437e0ddcb7abcba9fec2c6, Issue #300 open Renko6626, PR #303 open with no comments/reviews/inline. Current AGENTS.md 0f53032d968cd97cbd7337640bdda7811d4c02fc, CONTRIBUTING.md 09eedfc50ffcbb8c176fccbc5491d930aa75695d, COORDINATION.md e85a1257e01b86a316ac04b3ae9646f8ad12b3a2, NOVEMBER-CONSTRUCTION-PRIORITY.md 2291965f892ce36cbf42b84f2bae7d3afae8bd76, AGENT_BRIEFING.md ad760aeb0ae9932f5e45fe19b22929af8a7fdce6. Frozen catalog 4f9b1d5eae96674ed677d5a1d0f54e9fd591e922, current catalog 97a6fd13834e453e33fb069e5df5280beb2a75df, obstructions 4e008553e54a4c08b4bd954c8d611ed60b26c4ab, assessment f19d56c939d8131cc8848cfce4979644182944dc (unchanged Wilson60.08/100, overlap57.40/100, D06 partial0.5/1). Verified actual donor PR #268 at 01ec1a0d7eb3f569db5b24ed35259cadb3f9c3fc, new overlap-only c16_exact_rank_two_star_anchor_1542.md c77806e106ee729d274a4f6737e2f6676ad8ef36: conditional two-quaternionic-line determinant witness over the actual standard-adjoint rotation orbit, local branch polynomial margin; actual branch conditioning/coverage unpaid, not a Wilson supplier. Later current donor PR #268 85678ab39d0243d16ce525bbd3b58623b1b38474: x3_native_tree_gauge_pressure_bracket_1612.md 25e8d1175372507871a8e3aa08361c6247d2f6c4 gives an overlap massive temporal-tree gauge leading pressure −(9/2)V log β+O(V) and curvature tail, conditional extensive adjacent-mass ratio O(1+V/β); not bounded massless packet or Wilson transfer. Full pin reads: 68 distinct actual UTF-8 Git blobs rehashed exactly, including latest main conventions/assessment, frozen acceptance, current branch R150–152 source notes, R84/R126 and literal native gap/E14 flat inputs.

## Actual strict replay

Toolchain Lean 4.36.0 with existing pinned mathlib audit; for each of the seven local finite files the root ran, from the audit lake repo,

```sh
ROOT=<selected workspace>
cd "$ROOT/lean-tools/audit"
PATH="$ROOT/lean-tools/lean-4.36.0-linux/bin:$PATH" lake env lean -t0 -DwarningAsError=true "$ROOT/<file>.lean"
```

All seven exited 0; 37 declarations with only propext, Classical.choice and Quot.sound, no sorryAx. Counts: PatchMesh153 6, AdjointOddCross153 3, OddPressureTransport153 5, PatchExchange153 10, AngularBand153 5, AngularBandRef153 3, RigidSpliceRef153 5. Root initially missed the real-number import for AdjointOddCross153; after fixing it, all strict replays were clean. Other author/reviewer correction histories are recorded in their notes. The checked declarations establish only the indicated finite algebra, not the analytic Wilson measure/continuum estimates.

Root ran the actual isolated `python3 -I -B <checker>.py <exact pinned-scope directory>` for each listed checker, with real exit code 0. The independent authors/referees additionally ran their corresponding checks. Outputs:

- `verify_adjoint_annuli153.py`: N 2 ranks d1,d2,d2+periods [45, 45, 51] N 3 ranks d1,d2,d2+periods [240, 240, 246] N 4 ranks d1,d2,d2+periods [765, 765, 771] 5 immutable inputs; true negative period at three sizes; 14 normalized gates; physical reserve 2769/3200: OK 

- `verify_adjoint_odd_cross153.py`: 4 pins, 2000 exact normalized soft/hard gate quadratic forms, 209952 flux-torus sites outside both enlarged periodic cubes 

- `verify_angular_band153.py`: PASS: 6 pinned inputs; 1680 exact proper-orbit torque checks (204 nonzero); 262 exact modular DFT comparisons; 15 occupied-disk quartic controls. 

- `verify_angular_band_ref153.py`: PASS 4 source pins, 144 independent physical D6/Fourier equalities (144 nonzero mod 97), 441 null-sheet quartics and 12 plane-count bounds. 

- `verify_odd_pressure153.py`: PASS: 5 Git pins; symmetric-to-asymmetric exterior PSD minor; 4 exact alternating triples; disjoint-ball predictor chain; zero-alternating/high-standard seam; 9 sliding parity channels; 400 macroscopic paths. No Wilson transmission rate tested. 

- `verify_odd_transport_ref153.py`: 6 pins; exact nested and shared-exterior tests; 453 parity paths on fixed/near-wrap tori; 324 shifted parity sums and exact sliding multiplicity 

- `verify_patch_admissibility153.py`: 4095 true weighted two-state orbits; 1972 one-sided posterior exceptions; union and physical power: OK 

- `verify_patch_exchange153.py`: 12 normalized finite path laws incl. hard zeros, adaptive reverse weights, invariant gates; Q8 4096 frame fixtures; all passed 

- `verify_patch_mesh153.py`: 4 pinned source hashes; 48-site antiperiodic rational 4-patch fixture; exact partition/gluing/commutator, 10 vectors; 2304 quotient pairs and 4 weighted row tails passed 

- `verify_patch_mesh_ref153.py`: four exact input blobs; matrix entry checks 14400 ; 4D overlapping-hat edges / maximum local / total changed (116, 4, 10) ; torus distance pairs and strictly shortened pairs (5041, 3788) ; unaffected/changed conditional center kernels and nontrivial pure cancellations (4096, 4096, 1) 

- `verify_smooth_gate_ref153.py`: 4 actual hashes; 120 rational 12-link cubes (4096 sign lifts each), smooth transition and cube obstruction observed; 16384 closed-cube checks and one nontrivial exterior plane flux on the 8^4 torus; 100 weighted normalized covariance identities passed 

- `verify_splice_ref153.py`: 2 source pins; 3 normalized asymmetric/zero-gate fixtures: exact old/new signed covariance, old-strong restricted equality, unsigned monotonicity, forced splice reversal nonuniform forward/reverse proposals and 48 fixed-retained exact convolved Kbar/Jensen checks passed 

- `verify_rigid_splice_ref153.py`: 3 source pins, 4095 hidden-density two-point orbits including zeros; 31752 event comparisons, 293 two-sided clean orbits and 946 checked saturated sign retentions, plus 2880 strongly opposite cases before qualification

## Distinct analytical author/scope lanes

- Native Astra seam author: actual physically gated adjoint annular law, finite cohomology, partial patch exchange/whole bridge, local hard-gate admissibility. Distinct native Astra seam reviewer: smooth gate version and support radius, exact forced left-halo sign reversal plus reviewed normalized bridge and patch admissibility; derived the hidden-label posterior stability and physically priced rigid-chain small-motion limitation, independently checked by root.
- Native Astra rank author: odd conditional pressures, symmetric coarse exterior, even shifts and parity sliding-box scalar angular criterion. Distinct native Astra rank reviewer: full mathematical/physical scope and separate exact path/Poisson fixtures; also root's cross-extension to the hard/smooth true adjoint law.
- Native Astra marked author: actual single physical Hessian contrast, low-band and fixed-band price, auxiliary critical-plane comparator. Distinct native Astra marked reviewer: normalization, exact checks and independently derived logarithmic rank-two subroster refinement; root separately reviewed that new refinement.
- Root: actual original unlifted extensive gap and separated-patch decimation; distinct native Astra mesh reviewer (separate center-twist and overlapping-grid corollaries and finite tests). Root also coalesced the actual gated adjoint odd criterion with the review already specified.

No finite toy checker sampled a true interacting Wilson history or computed a physical attenuation rate. The original strictly subpole even scalar long angular response, real adjacency/signed attenuation or intermediate Hessian contrast, unmarked E14 long predictor, tuned physical mass and full spinor/source/volume acceptance remain open. New conditional pressure estimates use positive good original fibers or the explicitly normalized positive law and undivided original exceptional jets, not a signed conditional measure. See next153.md for the exact remaining research targets.

The exact scoped packet hashes are recorded below (receipt itself follows in the commit).
- `AdjointOddCross153.lean` `a69b34ed761dcb15d36dea15e7d882ee7a484b97`
- `AngularBand153.lean` `5ce3952be14718abe042cf92f16a883cc4de73ec`
- `AngularBandRef153.lean` `ccee6bfb92ecb0771624a039d0234abaf196d5b5`
- `OddPressureTransport153.lean` `59f1a6ab1fe2cd45430f011c1dd9c1dd4199e41a`
- `PatchExchange153.lean` `2be3c1f2edc53c8d52d902707d841711c732b3dd`
- `PatchMesh153.lean` `f55640b081d473972c095303927f15945c3e9f94`
- `RigidSpliceRef153.lean` `79fbc1da18327fadbc8c5bf32aa775999d9d21bf`
- `adjoint_annuli153.md` `992c4b16b3f5bd741cbf2dfab8d732aa2d8a4a05`
- `adjoint_annuli_review153.md` `15ce39d690785b47743a3183edea4af6ba06d93b`
- `adjoint_odd_cross153.md` `880b4bfc2abba388c44edeeebc2555239559fe1c`
- `adjoint_odd_cross_review153.md` `ae212dc1709980d601eab3f6b42421e17b25a571`
- `angular_band153.md` `34f10ebeb6d1f4913c6a9076b62a0f976b66a844`
- `angular_band_review153.md` `66cc2cbbd62a380cdeccbb6971c93b09af2a6bbe`
- `marked_refinement_scope153.md` `29c6a0c739c66dc4917280a04f6153f3dcc819e1`
- `next153.md` `81dc6ff4525e0390a6ab094fdd184de1ab403b78`
- `odd_pressure_transport153.md` `66cf30e2b90a9f0f877fa3d331289f781f9d8d7a`
- `odd_pressure_transport_review153.md` `ad3a47ca07f481f6342531ee385d64630a76486b`
- `patch_admissibility153.md` `4595572fe835c95ddd18aa312226060798b0760d`
- `patch_exchange153.md` `8e71962031e089760c9cbe64275a8aa2807d431c`
- `patch_exchange_review153.md` `284b3b6498c9e147eec89a25e2430d5f05aca002`
- `patch_mesh153.md` `45f31d74ee7f00ca84511ad493a2156c4ccb9a44`
- `patch_mesh_review153.md` `2dac97fd8038fc2a09e7f115c3ddc1f481276424`
- `patch_neighborhood_scope153.md` `17ce6ebb64e3af429d96c10342f5d42f721b0a3b`
- `rigid_splice_review153.md` `5145132985ce03a48eefdcbdcfc4258680e16539`
- `verify_adjoint_annuli153.py` `b29aeb3d7107b273dd01791616e6614061844674`
- `verify_adjoint_odd_cross153.py` `87e221c7a0d44a40df86018db8439a96876e29bb`
- `verify_angular_band153.py` `c8d8e06e8b24425776d12ed60e7c36404ff1e8ed`
- `verify_angular_band_ref153.py` `2a3acd9952a1e7f7b0a31dab6a6a7b1ee4bc1613`
- `verify_odd_pressure153.py` `fe8b590893a2265f77798e6e97c00a6df515e5be`
- `verify_odd_transport_ref153.py` `511cb9af78504807232ed0c288f222e53c5d42b6`
- `verify_patch_admissibility153.py` `f039c84c08094c213c9f76e40b0fbaaecc8474b4`
- `verify_patch_exchange153.py` `6ab68259b83be879f48f56bdd81b6a0626b5e95a`
- `verify_patch_mesh153.py` `c3269092831f650e050d6b0312c78d82cb8973ac`
- `verify_patch_mesh_ref153.py` `2fe4cada0f2e4779e688896a03b643ee511791db`
- `verify_rigid_splice_ref153.py` `30edc4d55f058e84217b4c0ad2f6e15128f2320b`
- `verify_smooth_gate_ref153.py` `ba3ce711dde90e9e3549c0b426cae084b68d8785`
- `verify_splice_ref153.py` `e3c6f8e65403fa0b7042990acefaf4ed72916f69`
