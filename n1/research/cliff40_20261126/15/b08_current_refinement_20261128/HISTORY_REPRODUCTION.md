# Complete map1.4 source references

The immutable input is
`a539cdbd386742764ec36ba1e963eb8bededdca7`, complete tree
`b35ef6f10718326a06236506beaf14146032525e`.

The file `candidate_sources/n1/milestones/history/map_1_4_0_manifest.json`
enumerates all210 original files under `n1/milestones/`. For each entry:

- immutable source path: `n1/milestones/` followed by its `path`;
- adoption destination: `n1/milestones/history/map_1_4_0/` followed
  by that same `path`;
- required bytes: the recorded byte count, SHA-256 and Git blob.

The source paths include every earlier nested history directory. They
are a complete snapshot of the original milestone tree, not a selection
of only its ledger and assessment. The snapshot already exists and was
checked byte for byte in the isolated implementation candidate.

The preparatory research publication references these actual input
blobs and does not duplicate all210 files. Actual adoption introduces
the complete copied archive at the declared destination. None of the
existing historical paths is changed. The seven existing map1.4 tests
retain their expectations and read the new explicit frozen map1.4
fixture. The new preservation test verifies every archived file and
every existing historical file against this full manifest.

The input ledger SHA-256 is
`8feca2eab013148d6b22f8c331ddc541571ff76b660a23d1c5339564cbfde07d`.
The exact source bytes and all prior accepted scoring revisions and
assessment updates remain available at the immutable input commit.
