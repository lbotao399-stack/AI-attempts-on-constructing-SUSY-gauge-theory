# Five abstract real-flux analysis modules (and one independent Gram lemma)

Independent research-only extracts from exact #1933 head `21ccd3b8ed614dd6cb2329987acbcebc0157bd36` and #1941 head `1eba3a58911c5e3ee32fef9f7f17af50754dc8f6`. No draft ancestry or typed DAG leaf is imported.

The five RealFlux modules have only Mathlib and internal dependencies. Independent scientific review accepts compact holomorphic integration and uniqueness on an axis; divergence-free time-slice flux with origin cutoff; the horizontal strip current identity; compact shell uniform bound; and regulated smearing. Its explicit abstract hypotheses `Current`, `Sides`, `Profile` remain essential. OneVacuum.Gram (separate import-closed Mathlib module) gives the ordinary Gram-isometry and inner-product bound on a closed span.

The author reported the original Lean replays; the standalone source-lock checker below independently verifies all six exact Git blobs, SHA256 and import closure. A fresh root build is not claimed by this source-only check. The physical `LatticeDag.Energy.FluxAtRealTime`, physical reconstruction of the abstract sides, central measure/fibres and sector-vacuum leaf are not imported or proved by this extraction. No score or physical scope change.

```sh
python3 -I -B -W error n1/research/flux_real_time_20261230/verify_standalone_abstract.py
```

For a separate Lean reproduction, stage the six exact sources under their declared module paths and use Lean 4.19.0 with the pinned Mathlib libraries of the original gap verifier.
