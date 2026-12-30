# Exact v4.32 replay receipt: UV20 coordinate and normalized Haar

Author source pin: PR1639 head49243ccc9ccf1a8eff1eac5bb61312e8dfa7b951. Official author setup restored exact Lean 4.32.0 (compiler commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35), mathlib pin 81a5d257c8e410db227a6665ed08f64fea08e997 and all nine package pins, as separately verified by D01. No shared project/cache mutations by these standalone proofs. Compile commands from workspace root:

```sh
ROOT="$PWD/referee-exact/run"
D="$PWD/t06-uv20/donor"
export LEAN_PATH="$D:$(find "$ROOT/project/.lake/packages" -path '*/build/lib/lean' | paste -sd:)"
export LEAN_NUM_THREADS=1
cd "$D"
timeout 90 "$ROOT/elan/toolchains/leanprover--lean4---v4.32.0/bin/lean" -j1 --trust=0 -DwarningAsError=true -o UV20Coordinates.olean UV20Coordinates.lean > coordinates-replay.log 2>&1
# exit 0
timeout 90 "$ROOT/elan/toolchains/leanprover--lean4---v4.32.0/bin/lean" -j1 --trust=0 -DwarningAsError=true -o UV20Haar.olean UV20Haar.lean > haar-replay.log 2>&1
# exit 0
```

Final exact sources and stdout/stderr logs in this directory, hashes in VERIFIED-SHA256.txt. Both command returns were STATUS=0, no warnings/errors. Printed axioms for coordinate inverses and siteEquiv, and Haar fixed_fiber_preserving, fiberForward_preserves, forward_preserves, coarseTriple_preserves are only propext, Classical.choice, Quot.sound (siteEquiv uses only propext, Quot.sound). No sorryAx. This is actual direct Lean replay with exact mathlib pin, not a complete author Lake build or an independent second kernel.

Scope: coordinates via quotient/remainder, exact native last-link product Equiv, conditional FREE/LAST skew product, product Haar invariance, and extracted coarse triple marginal. These are exact standalone proofs over arbitrary group G with given measurable multiplication and normalized left Haar-invariant probability; instantiate Paper.SU2/haar when native target adapter is bound. They do not formalize the full Target.latticeIntegral, its gauge-only initial ratio-two receiver, actual Q paths, positive finite source kernel or subsequent RG. The new source-level combined mathematical T06 theorem is separate.

Target-linked author Grassmann module isolated direct attempt timed out at 150s while official shared baseline build was underway; no claim of native source bridge replay yet. Wait for baseline instead of duplicate full build.
