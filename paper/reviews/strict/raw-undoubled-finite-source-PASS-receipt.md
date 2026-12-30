# Exact standalone raw target one-hop source receiver, author-pinned Lean v4.32.0
Baseline: D01 exact old author baseline complete, 8740 jobs; this independent module imports Paper.Theory via UndoubledFiniteSource. No edits to author files, no assertion that a raw odd native doubled step equals the new stochastic auxiliary history. Paper.Target's raw latticeIntegral functional on Grassmann N is used directly, with explicit Weight density=wilsonWeight assumption. The corrected later -6 observable can be inserted as an arbitrary Tame F; current 8a changed closure is separately replayed by D01.

Compiler exact v4.32.0, normal author default trust, one job, --root=t11-receipt; do not label trust=0. UndoubledFiniteSource earlier PASS, then final RawUndoubledTarget compile began 2026-12-30T13:37:16Z, PASS 13:38:42Z, axiom audit EXIT0/pass13:39:01Z. First two failed attempts were Lean matrix type elaboration and final projection simplification; final exact source fixes both, no warnings emitted.

```
'Paper.source_push' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.actual_undoubled_reentry' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.actual_undoubled_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.rawTargetSource_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.rawTarget_marked_undoubled_reentry' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Exact SHA256 bytes:
```
8f2e9996a2149f9fbf95da95a23695b51ff1cf06ef355608d5de22a06670be29  RawUndoubledTarget.lean
af5aa943375f0a13ce1144ff4bf04d2976d51f268f137b1e6f53ed8ca8a81376  RawUndoubledTarget.olean
cfd908777cced98e7f1fab98c04d8e4e5ffebb6d310b059361e7b0f0e6f5d66a  UndoubledFiniteSource.lean
12f3dd3df4653038dee3cf273e20f3ef616af53aa3700936377dc3321e0f2ec0  UndoubledFiniteSource.olean
d625ab98b5afa5f07eb070bba2749b3fdff36a15989227d1f4408667f5a64f9e  UndoubledSourceAudit.lean
```

The source_push theorem gives exact coefficient-wise push of a finite linear source on arbitrary finite measure and actual measurable source map. rawTargetSource_value identifies the true raw lattice integral; rawTarget_marked_undoubled_reentry retains the original ordered arbitrary fine F(U) before the actual fermionLinks map and integrates one common scalar with the marked source, not conditional division. actual_undoubled_step permits the actual chosen source response and noise variables precomposed on the same one-link lattice. This is a finite structural proof, not proof of normalized scalar lower, all-order analytic marked transfer, continuous rotations, full Wightman theory or score.
