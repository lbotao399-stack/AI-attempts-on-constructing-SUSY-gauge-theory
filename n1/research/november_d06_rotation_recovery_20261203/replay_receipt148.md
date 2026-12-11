# R148 native replay receipt

Immutable source head eb28bc12da489694e1d42b580605cab77db2d821; tree 51a8bc2b5961cb18daa4fe1a94aa0bee465f7c43. All 26 source files below freshly retrieved by Git blob from the actual pinned tree and each recomputed locally by git hash-object. No earlier untracked file used in the final Python replay (explicit directory argument). Native Lean 4.36.0, actual audit mathlib project. For every module: lake env lean -t0 -DwarningAsError=true /absolute/packet/file. For every Python: python3 -I -B /absolute/packet/file /absolute/pinned/source/directory. All per-process exits 0 (combined exit 0). Six Lean modules / 35 finite declarations; six isolated exact programs. Only standard propext, Classical.choice and Quot.sound in reported axioms. These are structural checks, not formalization of all compact-law estimates.

## Fresh pinned originals
- `actual_sobolev_r96_review.md` `2bd23678a515f096c9ea632c9e8154470646583c`
- `cartandef_contact147.md` `beec64242dcfc1059cb776c0877d11ff67c6a789`
- `clip_entropy134.md` `910b34a068585baa255d1135b4571d86ac7204f4`
- `explicit_contact147.md` `945b64549efb7bda36b931f7402ac250882a6dc6`
- `gauss_ward143.md` `02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4`
- `good_domain141.md` `bbcd78327307c00b1669b5a4bc9eeeb2e4fec4d0`
- `hessian_curl146.md` `412644792fbfac8be6261f400ff0116c4184d62a`
- `hessian_referee146.md` `a1911cc586c53d645999b7efc6ff184ae6f0ed46`
- `hodge139.md` `7951a9720f66e1c92a2437038609ba90fe35262b`
- `hodge140.md` `14ef665f9fa9043de0063f0fdf6adea6184abf99`
- `hodge141.md` `eea11f616385cf6e5717621754a39960232c3547`
- `hodge_split141.md` `e2508aa9cb796b5814513d84c1e1ade6c1736f31`
- `hodge_static142.md` `8c3c379bef44cd5e3f5e801d45583a260f5b7e80`
- `killed_floor145.md` `d2e7853fa55f19446ecaae4f10c875db93f56736`
- `majority_filter144.md` `b09ad564b18290551eb7f5c71b4dab076d420d54`
- `mass_selected_variance.md` `6e375e82bda22bd6461ccc709a09c4aae4006424`
- `next147.md` `f9e228d1ee82f9b19f92f9cfb4a8974169e07e10`
- `terminal_comb145.md` `bc85aa9ca5daf630531bcaa7e7852ab9ce19909e`
- `trap_inverse_filter144.md` `76cda2b4b8ca17a345885f74b41152d0899f986c`
- `vertical_traps144.md` `014188c5e228daeebf1a093f66a024f5c2c180b7`
- `ward141.md` `39ee8a6a75d999ead31524edeff52e23edb398d1`
- `ward_locality_split142.md` `f50d2d14176a51ef8f130b0529c3809096e87ad4`
- `ward_radial143.md` `19968dcd04c41c5cb153ebab174f652e394b979c`
- `ward_radial_referee143.md` `75ba50f0e20a22a651872d483afbcfd98ff1ec3c`
- `ward_remaining144.md` `a5d5c39168f18c2c26eedb7a034864fe1b6e5e49`
- `ward_slow142.md` `101030f9bf6adcc7dce9a929df64f8cbfd9ba11a`

## Exact strict logs

### CollarPrice148.lean.log

```text
'D06CollarPrice148.exterior_innovation' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06CollarPrice148.static_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06CollarPrice148.predictor_price' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### MidpointRef148.lean.log

```text
'D06MidpointIndependent148.remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06MidpointIndependent148.signed_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06MidpointIndependent148.midpoint_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06MidpointIndependent148.diag_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06MidpointIndependent148.signed_axis_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06MidpointIndependent148.signed_orbit_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06MidpointIndependent148.selected_clock' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06MidpointIndependent148.primitive_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06MidpointIndependent148.right_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06MidpointIndependent148.left_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### RootRelative148.lean.log

```text
'D06RootRelative148.windowExpansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06RootRelative148.smoothWindowPrices' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06RootRelative148.torusNoWrap' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06RootRelative148.relativeMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06RootRelative148.commonAnchor' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06RootRelative148.cancelProjectedEnd' depends on axioms: [propext]
'D06RootRelative148.sourceTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06RootRelative148.moveBudget' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06RootRelative148.wardBudget' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### ShiftCone148.lean.log

```text
'D06ShiftCone148.arc_guards' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06ShiftCone148.terminal_guard' depends on axioms: [propext, Quot.sound]
'D06ShiftCone148.real_factor_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06ShiftCone148.tiny_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06ShiftCone148.wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### ShiftRef148.lean.log

```text
'D06ShiftRef148.source_domination' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06ShiftRef148.terminal_budget' depends on axioms: [propext, Quot.sound]
'D06ShiftRef148.reverse_damp' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06ShiftRef148.high_invoice' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06ShiftRef148.tiny_invoice' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### SmoothCollar148.lean.log

```text
'D06SmoothCollar148.two_towers' depends on axioms: [propext]
'D06SmoothCollar148.score_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
'D06SmoothCollar148.distance_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### verify_collar148.py.log

```text
OK: 199 positive hard-constrained ring states, 2189 exact collar means, 44 far innovation covariances, 1152 translated six-flux witnesses, 20 Matsubara bounds and 2 price calendars.
```

### verify_midpoint_ref148.py.log

```text
PASS 3 immutable source blobs; 4000 exact orientation/torus pairs (49 boundary-crossing samples); 200 exact orbit contractions; 300 coherent two-color complex source pairs with REAL TRANSPOSE; true=(Fraction(-979, 4), Fraction(-297, 4)), wrong-adjoint=(Fraction(-2363, 4), Fraction(-4211, 1)).
PASS 25 separately verified genuine ordered endpoint commutators (300 directed color terms); both compact endpoint polynomials matched.
```

### verify_root_relative148.py.log

```text
120 exact Fourier source-window syntheses; 3 smooth window clock exponent guards
12 git blobs; 122560 exact unwrapped triples, 41280 wrap-tail flags; 144 ordered two-slot reflected-independent bilinears; 300 four-direction shear/trace checks; 2 clocks. PASS
```

### verify_shift_cone148.py.log

```text
10 exact source blobs; 35 shifted native folded rational kernels; 4 exact doubled smears; 231 terminal/main guard cases and 7542 actual cyclic +/- notches, including nonintegral N/s; both physical budget calendars. Finite algebra only.
```

### verify_shift_ref148.py.log

```text
OK: 8 Wilson source pins, 80 circular guards, 45 direct rational two-arc stencils, 18 notch floors, 8 calendar exponent bounds.
```

### verify_smooth_collar148.py.log

```text
3 immutable source pins; 4096 exact finite Gibbs states, collar equality/two conditional towers, positive innovation, nonzero distant covariance, 4096 center-flip checks, four conditional score identities. Algebra only.
```

## Payload hashes (excluding this receipt and next148.md)

- `CollarPrice148.lean` `61bcaa1e70df133ee6edfc50cd9d41153a374e98`
- `MidpointRef148.lean` `22a05565863edb20200792c5ef685d461219225c`
- `RootRelative148.lean` `e289c4fa3bf4c2e92e0f1465909312bbc1295bb2`
- `ShiftCone148.lean` `5b145cfef32c040bb0e136cff5ae3606132ec103`
- `ShiftRef148.lean` `0ed06e2d7c9249e097c3c82325d79e8c6a206a4d`
- `SmoothCollar148.lean` `c324ec336fb306ca57a9ade4c121a77054de9b28`
- `collar_innovation148.md` `9123c41c0b324e4323e4eab37803f7e54f7df723`
- `gaussian_collar148.md` `9c859dbee6f338735f2a1e39ae376b41abf2e76a`
- `midpoint_ref148.md` `0bc046de364d4b523957a80ba16fb23734c48352`
- `midpoint_relative148.md` `0775a49c01465aaeb18f6f1b371a4dbe6b7575a4`
- `near_sources148.md` `f02f5405b9aab091ce22fb2a52cc23e7e039712b`
- `root_cross148.md` `e38563638bf9cc47ab4b817a68fb5d34b9f0518b`
- `root_relative148.md` `4c5e69679ac5f71c76e6d8ef3910c2fb8806b582`
- `shift_cone148.md` `2642a938a028c2ec50b0d3364eee38d5ca863607`
- `shift_ref148.md` `a21ca5ae3aab66d07926e608a31863580f6523bd`
- `smooth_collar148.md` `3a498cfbba873bbcde86c00c5b0bccaee9f3e700`
- `smooth_collar_ref148.md` `c25fc758d7d967d17e80073a84afc09be5c79fa3`
- `verify_collar148.py` `f4ce64271a2a365ac92dfa27920cf6693108fc47`
- `verify_midpoint_ref148.py` `2b817a4ffc96e32db241cc2b60b7b5fbb835dc8f`
- `verify_root_relative148.py` `01118e6e92a7d8ea65cf14f8090344c9a99844f1`
- `verify_shift_cone148.py` `22e0294d7c41396a2f7c23838f33cf04871f8eb7`
- `verify_shift_ref148.py` `8a600fa51e4d602aecd7dc514c814a08576d611e`
- `verify_smooth_collar148.py` `0a59183a6b919d02e35b86db4eb133da64b7964e`
