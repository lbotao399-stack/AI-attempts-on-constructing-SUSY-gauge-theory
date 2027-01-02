# Strict native graph-core replay

Exact original donor graph file copied unchanged from pinned main; actual source-specific import still pending. Shared genuine Lean 4.32.0/mathlib environment. Commands (with actual library paths set):
  lean -j1 --trust=0 -DwarningAsError=true -o ActualOriginalMixedPacking944.olean ActualOriginalMixedPacking944.lean
  lean -j1 --trust=0 -DwarningAsError=true -o ExternalRootGraphCore.olean ExternalRootGraphCore.lean
Both exited 0. No sorryAx. Exact source SHA-256:
db7af82fd4f8486581da18bf4508461238be9598689fa997e4328090bc539f32  ActualOriginalMixedPacking944.lean
e042ad53377717698580af5c239368b39e077754480b649a92169a5a4e931bd3  ExternalRootGraphCore.lean

Literal printed axioms:

'XuGap.mixedActualComponentsDisjoint944' depends on axioms: [propext, Classical.choice, Quot.sound]
'XuGap.mixedPackingPartitionUnique944' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step17Source.Occupied.Marked.externalRootOldAdj' depends on axioms: [propext, Quot.sound]
'Step17Source.Occupied.Marked.externalRootOldReachable' depends on axioms: [propext, Quot.sound]
'Step17Source.Occupied.Marked.externalRootHit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step17Source.Occupied.Marked.externalRootNotJoinedDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step17Source.Occupied.Marked.externalRootCrossDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
