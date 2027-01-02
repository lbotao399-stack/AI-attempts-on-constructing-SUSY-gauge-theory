# Native import pending — no score credit

`Step18Native.lean` is the actual article-bound candidate source. It imports `Paper.Target`, calls the literal `Paper.latticeCorrelation`, and is not yet kernel-replayed with that import. The common clean `Paper.Target` build is still waiting on its upstream `Paper.Step02` closure at the time of this packet. Do not register it in `paper/claims.json` or any formal receipt. Source SHA-256 `6cfae6c8a5a5b82f7e2e22aa3663e1da9e5ebb21d98b663150a9a27d79d42588`. 

A separate **development-only interface syntax check** was run by replacing the `Paper.Target` import with Mathlib Schwartz-space/Euclidean-space imports, using the same finite `Field` constructors but substituting an abstract `Array.read` and taking `conjugation` as an argument. The actual `Step18Native` proof body after those explicit interface substitutions was unchanged (the native candidate subsequently gained only this explicit pending-status source comment). The independent core was imported. The fresh strict check (`lean -j1 --trust=0 -DwarningAsError=true`) exited 0 and printed:

```
'Paper.Step18InterfaceCheck.step18' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.Step18InterfaceCheck.step18_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.Step18InterfaceCheck.Family.margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.Step18InterfaceCheck.Family.ofWords' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.Step18InterfaceCheck.time_reflection_def' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Development interface source SHA-256 `51e2e65ca35ae85055d742927f2c8eb1497d3fb6caea90eb05f0d2cbb1c01806`; log SHA-256 `5749243a5ed60d8725b342831510dc0e261e74702801d779650cb7b94cec3bd8`. This test is not included as a production target; these checks do not establish the real `Paper.Target` import, the previous physical steps, or any score increase.
