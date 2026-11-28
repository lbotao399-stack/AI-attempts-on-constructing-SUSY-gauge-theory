# Reproducing the accepted primary checks

Use Python 3 with SymPy and a complete checkout containing scientific input
`a539cdbd386742764ec36ba1e963eb8bededdca7` and this packet. The original
proofs and checkers were copied byte for byte; their individual receipts
retain the authors' historical working paths. Those paths are provenance,
not a requirement to install the repository at that location.

From the checkout root, use a temporary output directory so that a replay
does not overwrite the published receipts. These commands use only the
accepted corrected anchor and the final positive-parts reference checker.

```bash
current_packet="$PWD/n1/research/cliff40_20261126/15/b08_complete_current_20261128"
current_replay="$(mktemp -d)"
python -I -B "$current_packet/logarithmic/verify_complete_current_logarithmic_volume_cancellation.py" --repo-root "$PWD" --output "$current_replay/logarithmic.json"
python -I -B "$current_packet/fractional/verify_fractional_inverse_spatial_density.py" --repo-root "$PWD" --output "$current_replay/fractional.json"
python -I -B "$current_packet/anchor/verify_complete_electric_commutator_anchor.py" --output "$current_replay/anchor.json"
```

The smoothing checker verifies two concurrently written source files as
well as its five input-commit sources. Recreate those two path aliases in
the temporary directory; the copied bytes must match the registry hashes.

```bash
mkdir -p "$current_replay/target4050-admissibility" "$current_replay/target4050-differential"
cp "$current_packet/fractional/fractional_inverse_spatial_density.md" "$current_replay/target4050-admissibility/fractional_inverse_spatial_density.md"
cp "$current_packet/logarithmic/complete_current_logarithmic_volume_cancellation.md" "$current_replay/target4050-differential/complete_current_logarithmic_volume_cancellation.md"
python -I -B "$current_packet/smoothing/verify_complete_current_smoothing_upper_bounds.py" --repo-root "$PWD" --concurrent-root "$current_replay" --output "$current_replay/smoothing.json"
python -I -B "$current_packet/normalization/verify_actual_current_normalization.py" --output "$current_replay/normalization.json"
python -I -B "$current_packet/reference/certify_complete_n36_reference.py" --parts 256 --output "$current_replay/reference.json"
python -I -B "$current_packet/reference/verify_reference_threshold_constants.py" --output "$current_replay/reference_constants.json"
```

The group counts are `3 + 4 + 3 + 4 + 3 + 1 + 1 = 19`. The complete
reference replay includes all 256 mass boxes and takes longer than the
finite algebra checks. Its elapsed-time field changes between executions;
the exact certified bounds and every other mathematical result are the
reproducible content. The 21 endpoint-constant assertions form one group.
Source hashes, reviewer replays, working-path aliases, the frame-correction
history and the distinct criterion review do not create additional
scientific groups.

The arbitrary-volume estimates and infinite representation sums are proved
in the manuscripts. These programs check the exact finite identities and
constants stated in their receipts. None evaluates the full interacting
four-dimensional `N=36` gauge/Majorana integral. The reference calculation
is identified separately in both the proof and its distinct review.

The criterion simulation and proposal builder are archived author/reviewer
work products with their original working paths. The separately reviewed
map-adoption implementation supplies the portable canonical scoring step;
the science packet itself leaves the canonical ledger unchanged.
