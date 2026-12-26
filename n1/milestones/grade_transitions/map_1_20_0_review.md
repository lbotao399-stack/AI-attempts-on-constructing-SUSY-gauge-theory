# Independent implementation review: Map 1.20.0

Decision: ACCEPT
Reviewer: OpenAI Dot GPT-6 /root/882_replay
Candidate: 5ee01dcb752254886e0fa4e1439ee96618ce502d
Candidate tree: 02a139817977365c0c940996dc30f88026c49ba7

Exact amended candidate independently reviewed against previous Map 1.19 and actual source main 2ceab7367bc3dd79ec7c26d7ad9fa9b5a3629250. All 47 listed paths and all 40 changed paths (51 unique reviewed/changed paths) match actual Git tree and local bytes; all 25 frozen predecessor paths match their exact original bytes. Primary and independent coordination candidate checks passed, all nine regression tests passed (23.462 s). Separate exact synthetic decreasing historical commits exercised one direct reset and six unchanged archived wrappers; actual HEAD/origin-main/tree/blob identity held at each depth without combined-stderr warnings; invalid object rejected. New runner only changes object visibility, not original archived programs, ref pins, suite or archive comparisons. Candidate's only scientific state change is adjoint_overlap F02 3/4 partial to complete at weight 2 (new mathematical increment 1/2, completed-weight 2), prospective 87.50/61.40. All original criteria, weights and all other states unchanged. Scientific decision and source reviews are separate (#903). Required full actual Git-backed CI remains mandatory. No publication claim.

- `.github/workflows/coordination.yml` be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52
- `coordination/grade_transition.py` afa416494f46eeeb06ee33a543189100557faa05
- `coordination/manage.py` 03b75d7c4485eedd178b06f61b6124d33541e0fc
- `coordination/project.json` e7fa6656e066c5f20bc933b453464ce74f6aa9d5
- `n1/milestones/assessment.json` 6853d98d15193e21d3db669e4880a4ad368a0d32
- `n1/milestones/grade_transition.py` 897fb6f769d300f2ab4fb02c92ddf57035ef1764
- `n1/milestones/grade_transition_pin.py` d269b6bbe0c29c596d2e2a36e1f3c9835ff96b39
- `n1/milestones/grade_transitions/map_1_20_0.json` 6db73540ed5f8a82e7c49153bfe1aa7a99fd0e13
- `n1/milestones/grade_transitions/map_1_20_0_sources.json` ff12a5b92bb93cf217f8f079ed354998822af306
- `n1/milestones/history/map_1_19_0/COORDINATION.md` 1dd1c0c43106f6150bf124087ed477013c3beff5
- `n1/milestones/history/map_1_19_0/README.md` 1baed2d9f82f3e26a30655f5fe8e2806e507475f
- `n1/milestones/history/map_1_19_0/assessment.json` 520d5ac1df134026eddd19f3295979ec93ca3613
- `n1/milestones/history/map_1_19_0/catalog.md` 9deee4770c1a8565d6f4695a3e8ef82e1b3c3f82
- `n1/milestones/history/map_1_19_0/coordination_assessment.json` 520d5ac1df134026eddd19f3295979ec93ca3613
- `n1/milestones/history/map_1_19_0/ledger.json` 6e9ff5dd26a59322efdf35b0c972bca5fb08ff75
- `n1/milestones/history/map_1_19_0/obstructions.md` 4e008553e54a4c08b4bd954c8d611ed60b26c4ab
- `n1/milestones/history/map_1_19_0/programs/.github/workflows/coordination.yml` be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52
- `n1/milestones/history/map_1_19_0/programs/coordination/grade_transition.py` ef81ead3621a478cb1c6846c727624edf9cc947c
- `n1/milestones/history/map_1_19_0/programs/coordination/manage.py` 9c91d0f4a2225dbaa406a566cdd4797f71fd3124
- `n1/milestones/history/map_1_19_0/programs/n1/milestones/grade_transition.py` 759beb1914b67e8beec336ae8470c98df86bdf41
- `n1/milestones/history/map_1_19_0/programs/n1/milestones/grade_transition_pin.py` d269b6bbe0c29c596d2e2a36e1f3c9835ff96b39
- `n1/milestones/history/map_1_19_0/programs/n1/milestones/manage.py` 2bb22cfe1f0d11d2edce1969c6737128b5cecc52
- `n1/milestones/history/map_1_19_0/programs/n1/milestones/overlap_partial_grade_1_13.py` df617b7b9b328431237fc1486904d72fcda76b37
- `n1/milestones/history/map_1_19_0/programs/n1/milestones/partial_grade_published_pin.py` 2f5e985f09bf29340a85269e3b38164940d67b5e
- `n1/milestones/history/map_1_19_0/programs/n1/milestones/published_pin.py` cf0ad2edb03450f5b0f0a7ff5c170e5cdf2cd065
- `n1/milestones/history/map_1_19_0/programs/n1/milestones/replay_grade_history.py` c716f57aa31a75bce6b953c3ddc04da282edca84
- `n1/milestones/history/map_1_19_0/programs/n1/milestones/test_grade_transition.py` c05a62b9cca66f56e1b5d431a07cc63c4972d9a8
- `n1/milestones/history/map_1_19_0/programs/n1/milestones/test_graded_scoring.py` 512730bb88907b6d58c58ef8cce9cf6b6fd38f93
- `n1/milestones/history/map_1_19_0/programs/n1/milestones/test_overlap_partial_grade.py` d9dd07a46a2df00c0b2d40669c808af0f1611fa8
- `n1/milestones/history/map_1_19_0/programs/n1/milestones/test_overlap_spin.py` 8827b674e846a6f5a36958e536602f0e109962e3
- `n1/milestones/history/map_1_19_0/project.json` ce28d053934a70b58a8b0c35475eed52b06006c4
- `n1/milestones/history/map_1_19_0/revisions.md` b599674cb6026eff1488e0250b7171cf04b2fcb8
- `n1/milestones/history/map_1_19_0/scope_audit.md` 60abec1e5d9c2cded2b44fb6f3363892da8b632f
- `n1/milestones/history/map_1_19_0/workflow.md` ce8d36082677f15ad6485ba8a945665b91471dec
- `n1/milestones/ledger.json` 079c19af4430947b5298887caa0ef1a6188b2031
- `n1/milestones/manage.py` 16a81fb6a12d6fecb3ee3d92a2946177c8cdd48b
- `n1/milestones/overlap_partial_grade_1_13.py` df617b7b9b328431237fc1486904d72fcda76b37
- `n1/milestones/partial_grade_published_pin.py` 2f5e985f09bf29340a85269e3b38164940d67b5e
- `n1/milestones/published_pin.py` cf0ad2edb03450f5b0f0a7ff5c170e5cdf2cd065
- `n1/milestones/replay_grade_history.py` 16bc14e29d3723c4fdcdce63f9203fe7c5cee3cf
- `n1/milestones/test_grade_transition.py` 2fa2974fcbe0810460874785c7b4d4c13dd32f5c
- `n1/milestones/test_graded_scoring.py` 512730bb88907b6d58c58ef8cce9cf6b6fd38f93
- `n1/milestones/test_overlap_partial_grade.py` d9dd07a46a2df00c0b2d40669c808af0f1611fa8
- `n1/milestones/test_overlap_spin.py` 8827b674e846a6f5a36958e536602f0e109962e3
- `n1/research/overlap_adjoint_20261205/overlap_generation_dec26.md` 665ec8161370442f24ec4a74efc49f2925192fb7
- `n1/research/overlap_adjoint_20261205/overlap_norm_charge_completion_scope_dec26.md` e259cba225831478bf21012d8125b1bba5dc8fd0
- `n1/research/overlap_adjoint_20261205/overlap_norm_charges_dec26.md` 1e98715c10fbfb5ad50f63ccba0405e9e37b9994
