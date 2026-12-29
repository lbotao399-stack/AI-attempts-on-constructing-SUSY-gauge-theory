# Independent implementation review: Map 1.36.0

Decision: ACCEPT
Reviewer: Anthropic Claude Opus 5.6 /root/claude_map136_review
Candidate: 6276f9b825557682c7439257a1fc3f2954a293d7
Candidate tree: 2553731ca3d17990c720a9aff4eee99d46aeb3fe

This accepts the recording of one existing decision: adjoint_overlap D01.2, weight 8/5, partial grade 1/2 to 3/4, with full completion held. The reviewer did not write the candidate and worked in a separate clone. It judges the bookkeeping and the wording, not the truth of the proofs.

## What was checked

The signed comment. GitHub issue comment 8175491898 on PR #1305 was fetched from the public API on 29 December 2026 UTC. Its body, id, link, author id and login, and both timestamps equal the archived record; the body SHA-256 and the record's Git blob equal the pinned values. It accepts 1/2 to 3/4 for D01.2 on adjoint_overlap and explicitly holds full completion. The commits and trees it names exist as stated and are ancestors of the assessed main. No later public comment read on PR #1305, PR #1302 or Issue #305 withdraws it.

The grade basis. It was compared with the comment, with the frozen acceptance text, with sections 1 and 4 of spectral_sources_1_11.md, and with the Physical, Diagonal, Edges, Sharp Lines and Mixed Rows notes. The stated result and the listed open parts agree with those texts. Nothing in it claims completion.

The rules. D01.2 was an existing default partial; 3/4 is an allowed partial grade; the research notes are by OpenAI GPT-6 and the scientific reviewer signs as Google Gemini. All 30 sources have the pinned blobs on the assessed main and also on the main commit the scientific reviewer inspected. None of their paths or blobs occurs in the parent ledger's evidence.

The ledger. A script that does not use the repository's programs compared the parent and candidate ledgers. One atom record changed, D01.2 on adjoint_overlap, and only by a grade, a grade basis, a grade review and appended closure evidence. Apart from that record, the version, date and assessed-main fields, 30 appended evidence entries, one appended main commit, the new scoring revision and the old one appended to its history, the two ledgers are identical. The recomputed route score goes from 391/4 to 1963/20; completed weight stays 463/5; the other three routes and all criteria and weights are unchanged.

The programs. The diff of the two engines, the two managers and the test was read line by line. Every change of behaviour applies only to version 1.36.0. On the archived ledgers and project files of maps 1.14.0 to 1.35.0 the candidate programs render exactly the archived README, catalog, assessment, obstruction register and coordination page; the parent programs do the same for 1.14.0 to 1.34.0. This compares rendering, not a full replay. Twenty-six tampered trees were tried, covering the grade, status, weight, atom, route, grade basis, archived comment, proof file, source blob, hold, reviewer family, ledger, frozen folder and project pin. Each was rejected, all but one by both engines; the altered project pin concerns only the coordination check, which rejected it.

The frozen folder. All 25 files of history/map_1_35_0 equal the parent's files in blob and mode.

Commands run on the candidate with Python 3.11 in isolated mode, all passing: n1/milestones/manage.py check --candidate, coordination/manage.py check --candidate, and n1/milestones/test_grade_transition.py --candidate (22 tests). Without the candidate flag both checks refuse the unreviewed map, as they should.

## What was not checked

The proofs, the analytic estimates they import and the finite checkers were not verified or rerun. The full history replay was not run here. No hosted CI result was seen. The later publication commit, with its final pins and rendered files, is outside this receipt.

## Reservations

The proof notes state their results conditionally on named analytic inputs, including the November manuscript. The signed comment does not repeat this, and the grade basis says only that the previously assessed analytic hierarchy is an input. The grade should be read as conditional in the same way as the rest of this route.

The U07-U09 review of 28 December keeps 1/2 for U09, on a separate diagnostic scale, because of the same open low-partition error. It says it infers no D01.2 decision, so it does not forbid this grade, but it is a less favourable reading of closely related evidence. The plan does not mention it, although the signed comment does. The packets of PR #1410 and PR #1468, cited here as supporting evidence, also asked for no score change when they were integrated.

The scope review registered in the ledger is a same-family note that recommended grade 1. The plan says so and does not adopt it. The cross-family decision itself rests on the archived comment. That comment was posted from the repository owner's account, so the Gemini authorship is self-declared; hashes prove the bytes, not the identity.

The unchanged D01.2 fields for remaining work and next action still ask for opposite-Weyl propagation, which the new basis counts as covered. Earlier partial grades left these fields frozen too. The engines' test that evidence is new compares identifiers containing the new main commit, so it could not detect reused files by itself; the separate comparison by path and blob above fills that gap for this map.

## Exact independently reviewed candidate files

- `.github/workflows/coordination.yml` 7e46969d3ee0e54d4666bfaff6f291ee6de811f7
- `coordination/grade_transition.py` 592aa7e4639e0d63fc2652ca3487846492b3542c
- `coordination/manage.py` 3e1c5ceb1d1b7ce248400c1906f5c07fd7921fe7
- `coordination/project.json` c49a329ca3bbdba62041e3ed882436ed55c327f1
- `n1/milestones/assessment.json` a603c493d04654d73f8f1bd93dd0eb9576177945
- `n1/milestones/grade_transition.py` 2e73d225276b4d0e98e5349a8440167b0fbda8ce
- `n1/milestones/grade_transition_pin.py` d269b6bbe0c29c596d2e2a36e1f3c9835ff96b39
- `n1/milestones/grade_transitions/map_1_36_0.json` a64ce91ee17593e724eba47f7e7d557cd0253cb1
- `n1/milestones/grade_transitions/map_1_36_0_scientific_comment_1305.json` c7955e50b66426d62dbbb22bb651dcbdf5d0b0fe
- `n1/milestones/grade_transitions/map_1_36_0_sources.json` ff5e4b65fb7d2105fdb0d60dd652b879bbdb2ed4
- `n1/milestones/history/map_1_35_0/COORDINATION.md` ceb537c4a5bad382076e9be47b72e441de4c5779
- `n1/milestones/history/map_1_35_0/README.md` f0c56443698680f41a11c95d4e91a2742e4c232b
- `n1/milestones/history/map_1_35_0/assessment.json` aa7455530b486e0cf62566c908dddc4699cd3b34
- `n1/milestones/history/map_1_35_0/catalog.md` b007dc5e95d9b7c18fc324723ae16345f685c1ff
- `n1/milestones/history/map_1_35_0/coordination_assessment.json` aa7455530b486e0cf62566c908dddc4699cd3b34
- `n1/milestones/history/map_1_35_0/ledger.json` a153a8402ec12376b1d7a91bffa40a8e2e0154c2
- `n1/milestones/history/map_1_35_0/obstructions.md` 4e008553e54a4c08b4bd954c8d611ed60b26c4ab
- `n1/milestones/history/map_1_35_0/programs/.github/workflows/coordination.yml` 7e46969d3ee0e54d4666bfaff6f291ee6de811f7
- `n1/milestones/history/map_1_35_0/programs/coordination/grade_transition.py` 45766d3571fc52d2c89d2dc0bd4cefefb0b8a667
- `n1/milestones/history/map_1_35_0/programs/coordination/manage.py` 8f7a5ded05fe03362370039716ffa24a6a0955f2
- `n1/milestones/history/map_1_35_0/programs/n1/milestones/grade_transition.py` 777f2dab2a31ca10616957982cdf6d216dcf6f3d
- `n1/milestones/history/map_1_35_0/programs/n1/milestones/grade_transition_pin.py` d269b6bbe0c29c596d2e2a36e1f3c9835ff96b39
- `n1/milestones/history/map_1_35_0/programs/n1/milestones/manage.py` d7cbd6a0de2d9833ed9af0f9e25c88947016f1d2
- `n1/milestones/history/map_1_35_0/programs/n1/milestones/overlap_partial_grade_1_13.py` df617b7b9b328431237fc1486904d72fcda76b37
- `n1/milestones/history/map_1_35_0/programs/n1/milestones/partial_grade_published_pin.py` 2f5e985f09bf29340a85269e3b38164940d67b5e
- `n1/milestones/history/map_1_35_0/programs/n1/milestones/published_pin.py` cf0ad2edb03450f5b0f0a7ff5c170e5cdf2cd065
- `n1/milestones/history/map_1_35_0/programs/n1/milestones/replay_grade_history.py` 30ee38eff4cd9327c58f42bfcfc851e59c8ecf24
- `n1/milestones/history/map_1_35_0/programs/n1/milestones/test_grade_transition.py` f353e5c9b40b7de0992f51b763a64d87ca8be969
- `n1/milestones/history/map_1_35_0/programs/n1/milestones/test_graded_scoring.py` 512730bb88907b6d58c58ef8cce9cf6b6fd38f93
- `n1/milestones/history/map_1_35_0/programs/n1/milestones/test_overlap_partial_grade.py` d9dd07a46a2df00c0b2d40669c808af0f1611fa8
- `n1/milestones/history/map_1_35_0/programs/n1/milestones/test_overlap_spin.py` 8827b674e846a6f5a36958e536602f0e109962e3
- `n1/milestones/history/map_1_35_0/project.json` 875df806c4fda714e9af70d149bca38f5c7c6888
- `n1/milestones/history/map_1_35_0/revisions.md` b599674cb6026eff1488e0250b7171cf04b2fcb8
- `n1/milestones/history/map_1_35_0/scope_audit.md` 60abec1e5d9c2cded2b44fb6f3363892da8b632f
- `n1/milestones/history/map_1_35_0/workflow.md` ce8d36082677f15ad6485ba8a945665b91471dec
- `n1/milestones/ledger.json` 739fcad0afce1039b855b661eeec6a0b72e06068
- `n1/milestones/manage.py` 8333c5477eee7af13b53ab446ea9886e97af214b
- `n1/milestones/overlap_partial_grade_1_13.py` df617b7b9b328431237fc1486904d72fcda76b37
- `n1/milestones/partial_grade_published_pin.py` 2f5e985f09bf29340a85269e3b38164940d67b5e
- `n1/milestones/published_pin.py` cf0ad2edb03450f5b0f0a7ff5c170e5cdf2cd065
- `n1/milestones/replay_grade_history.py` 30ee38eff4cd9327c58f42bfcfc851e59c8ecf24
- `n1/milestones/test_grade_transition.py` 3b01f164cb7c0d916aa635a157a77fa38a1bcd46
- `n1/milestones/test_graded_scoring.py` 512730bb88907b6d58c58ef8cce9cf6b6fd38f93
- `n1/milestones/test_overlap_partial_grade.py` d9dd07a46a2df00c0b2d40669c808af0f1611fa8
- `n1/milestones/test_overlap_spin.py` 8827b674e846a6f5a36958e536602f0e109962e3
- `n1/research/mass_gap_d01_native_directional_loss_20261229/directional.md` d77f6f29c714389d67ca4b26fd81a46734c565dc
- `n1/research/mass_gap_d01_native_directional_loss_20261229/pressure.md` 5b6ece8ee55df620ceaf3b138a2bcaac9652ea1e
- `n1/research/mass_gap_d01_native_directional_loss_20261229/spectrum.md` 06c90387d6b88bd9c14b134c60079a61acf7ad63
- `n1/research/mass_gap_d01_sharp_lines_20261229/mixed_rows.md` c22a173acabe5ce4105ffd4e25899313eece8365
- `n1/research/mass_gap_d01_sharp_lines_20261229/sharp_lines.md` b64c7b4ddf3110781e0f5daa069daf546a54ccb4
- `n1/research/overlap_adjoint_20261205/check_overlap_window_borders_dec28.py` 95fee49a69275957dd07a9cb1598fee612ffbbd1
- `n1/research/overlap_adjoint_20261205/check_overlap_window_bridge_dec28.py` f9906e806d20a1d0e1f865add6f5bca1412af29a
- `n1/research/overlap_adjoint_20261205/check_overlap_window_companion_dec28.py` c36a417bd807de81862b490cbc4b5023c5429554
- `n1/research/overlap_adjoint_20261205/check_overlap_window_edges_dec28.py` 6de8e41ba239b290241d9c32c97dd152d170282e
- `n1/research/overlap_adjoint_20261205/check_overlap_window_gain_dec28.py` 8daa215cc708f84580ce15b72129db2070fda4d2
- `n1/research/overlap_adjoint_20261205/overlap_opposite_calibration_dec27.md` d7003188eb3d09a7a48ea8044471a571736f8497
- `n1/research/overlap_adjoint_20261205/overlap_window_contacts_dec28.md` 4bf5a09c6d9dd1be0739f04e8f591e97778f6e3a
- `n1/research/overlap_adjoint_20261205/overlap_window_diagonal_dec28.md` d8adad42298f4da48c52a905b464f65924775871
- `n1/research/overlap_adjoint_20261205/overlap_window_edges_dec28.md` 075f21161c9518960b90aede9aac5b3ad52c527c
- `n1/research/overlap_adjoint_20261205/overlap_window_gain_dec28.md` b22d6216e7af67f689ecfa384c6203fe47a5f08b
- `n1/research/overlap_adjoint_20261205/overlap_window_interval_dec28.md` 813d57fed03586e065210e45446d9dc5c73369c2
- `n1/research/overlap_adjoint_20261205/overlap_window_isometry_dec28.md` e5e39506ee4c2425cce3bf2e9c3134696f238e59
- `n1/research/overlap_adjoint_20261205/overlap_window_joined_dec28.md` 3d2c3a4e01ddec1c6dc19bc15b65e5a335cc0e6b
- `n1/research/overlap_adjoint_20261205/overlap_window_measured_dec28.md` c0cbf87df7ad44c92be9fb75138ccce1c4e0abba
- `n1/research/overlap_adjoint_20261205/overlap_window_odd_dec28.md` bece035261b49dfe6869f1fc7a34ea21c4510a37
- `n1/research/overlap_adjoint_20261205/overlap_window_physical_dec28.md` 3dabc0bb7b975fbe47e36ae078568bd1b378174c
- `n1/research/overlap_adjoint_20261205/overlap_window_pin_dec28.md` 2086c159a64fd006823f4f9ff6baa161dc4a0755
- `n1/research/overlap_adjoint_20261205/overlap_window_probe_dec28.md` 90621c1d3cae139592526bc8cb0ccfd48105dca5
- `n1/research/overlap_adjoint_20261205/overlap_window_product_dec28.md` 4774b4c3854cf5ecaeb64a7b9c8e9f87d5cc4264
- `n1/research/overlap_adjoint_20261205/overlap_window_residue_dec28.md` e08b59dfaa21e4ccb333578842df85f11ac1c89e
- `n1/research/overlap_adjoint_20261205/overlap_window_return_dec28.md` f1d7825d4e8fa289f9b020d3557fb16fbfb5080a
- `n1/research/overlap_adjoint_20261205/overlap_window_rows_dec28.md` b11e4cf115877af6003019e9922ba34fba8ebaf1
- `n1/research/overlap_adjoint_20261205/overlap_window_tangent_dec28.md` 50e9ee7f6f6be6e8ea8f33d042fa987b5dd20228
- `n1/research/overlap_adjoint_20261205/overlap_window_thread_dec28.md` 9dd6cd74c44df61fbc8a841018c1d9833b64a798
- `n1/research/overlap_adjoint_20261205/window_physical_scope_dec28.md` 6b8f6b09b8dcd8c7216acd75ae0647e31b507072

Signed: Anthropic Claude Opus 5.6 /root/claude_map136_review, 29 December 2026 UTC. This is an AI review by a separate Claude Opus 5.6 agent of the same model family as the implementer. It is not a scientific review of the proofs and not human refereeing.
