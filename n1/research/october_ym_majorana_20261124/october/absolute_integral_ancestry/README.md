# The absolute integral in the reconstructed public proofs

With the 22 joint theorem bodies replaced, 12 of the 19 published roots reach `YM.Stationary.absoluteGeode`. Starting at the 19 reconstructed proofs gives the corresponding twelve readers. All 12 have a path through `YM.Stationary.pouring`. Eleven have another path avoiding both the published and the reconstructed pouring theorem. The exceptional root is `YM.SharpGram.habitat`, reconstructed as `OctoberRecovery.Sharp.habitat`. [Per-root witnesses](receipt.json)

The original integral theorem has two immediate readers in this graph. The pouring route reaches `OctoberRecovery.Stationary.stationary_measured`. The independent route reaches `YM.Trace.Loft.slopeL`. For `YangMills.jointExistence` both routes have 16 edges.

The 23rd substitution gives both routes the common continuation

```text
YM.Stationary.absoluteGeode
  → OctoberRecovery.Stationary.absoluteGeode
  → OctoberRecovery.Stationary.absolute_integral
```

The last theorem reads `OctoberRecovery.Stationary.radial_core` and `OctoberRecovery.Stationary.lattice_shell_error`. The receipt gives paths from each public and reconstructed root to the original name, followed by the checked continuations to these two suppliers. A zero path index denotes absence. [Three-region bound](../OctoberAbsoluteIntegral.lean) · [Inner-ball integral](../OctoberRadialCore.lean) · [Shell estimate](../OctoberMomentumShell.lean)

The audit inspects local serialized declarations and stops at the same toolchain and package boundary as the joint kernel replay. For substituted theorems it retains the original type and inserts the designated proof body. It checks the unextended and extended graphs, bounds the effect of duplicate declaration records by intersecting and uniting their references, then verifies each displayed edge with Lean's exact declaration names in every owning record. The separate one-body kernel replay checks the integral substitution itself. [Graph audit](audit.py) · [Lean object reader](ReadGeode.lean) · [Kernel driver](../OctoberAbsoluteIntegralReplay.lean)

## Reproduce

Run from the October packet with the pinned Lean 4.32.0 executable on `PATH`. The replay command builds the joint objects, both added modules and the separate one-body kernel check in the same output directory. The scanner streams the project objects in 50 MiB batches. [Joint build](../source_object_comparison.md#joint-kernel-replay-from-source)

```sh
python3 replay_october_endpoints.py "$SUBMISSION" "$REVIEW_OBJECTS" "$RECOVERY_OBJECTS" --joint-stationary --through OctoberAbsoluteIntegralReplay
python3 absolute_integral_ancestry/audit.py "$SUBMISSION" "$REVIEW_OBJECTS" "$RECOVERY_OBJECTS" "$RECOVERY_OBJECTS" geode-paths.json
cmp geode-paths.json absolute_integral_ancestry/receipt.json
```
