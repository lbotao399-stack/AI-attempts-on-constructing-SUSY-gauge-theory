# Complete physical mass/coarse response at the first canonical block

See [the full proof](joint_mass_coarse_domain.md) for the exact law,
radius, constants, complete source accounting and remaining B08 gap.
The domain is the original normalized 81-path/forest Wilson law,
including the full compact complement and original thermal sign.

The new common mass radius is equation (11); equation (17) bounds all
mass, coarse and source degrees at one positive support exponent.
Equation (25) bounds the actual normalized mass/body cross derivative
uniformly in volume and coupling. The general complete interaction
ball and the underlying mass atoms are existing credited inputs.

Run the exact finite checker from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/16/mass_response/verify_joint_mass_coarse_domain.py
```

The committed certificate is reproduced by that command without
writing files. `--write` regenerates it after an intentional proof or
checker change. It records 28 exact checks, all four spinors and three
colors, all source-kernel entries, a directly evaluated normalized
score, and missing-denominator/contact negative controls.

The finite fixture is not a physical Wilson lattice. The written
proof, not that fixture, establishes the stated uniform bounds.
No physical signed partition bound, generated-history admission,
intrinsic base-field locality or B08 completion follows automatically.

Source pins: [source_registry.json](source_registry.json).
Separate internal AI review and replay: `review/`.
