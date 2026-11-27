# Reconstructing real near-zero initializations, not their retained histories

The source is the separate `ward-a8-first.rows.gz` (pinned Ward ensemble
directory at `9862aa2a5fe6493ebf35960501100dab6570dc5f`). Gzipped Git
blob `84517fb0f2bbee85448c02a056afdde503800a7b`, SHA256
`d9eabbd0014c470155659e30e36ffc57965a48836cda7ce9549795441a8ae806`.
Start rows record seed, hot/cold and exact pure Wilson warmup. Post-start
rows record summed accept counts and marked statistics over a stride,
not the order of the individual Pf-weighted accept decisions. They do not
support the efficient recorded-decision replay used for the separate
heavy-mass archive. All 1,658 such batch rows remain unrecovered here.

`replay_starts.py` (numpy, 1 thread) independently recovered all
64 initial numerical fields, maximal normalized plaquette difference
5.56e−17. The previous near-zero temporal-angle sufficient class is
numerically met in one of the 64, cold β8 seed 700050. This is not a
stationary population coverage estimate; other fields may still have
positive Pfaffian. `check_positive_start.py` performs an exact frequency
certificate for that one replay: treat its input binary64 coordinates
as dyadics then exactly normalize the quaternions, giving smallest
absolute holonomy real part squared >1/36 on all 216 time lines.
The conservative rational threshold is stronger than
sin²(π/24), hence the orientation lemma applies to the single
reconstructed normalized field across the original three masses.

With original native solver sources, at each of −1/2592, −1/5184, 0,
the signed Pfaffian measured positive. At the center the frozen archive
base output reproduced to 1.82e−12; native marks are binary64, separate
from exact holonomy computation. D>0 and N<0 as pointwise diagnostics
at all three masses on this one field; this supplies neither the
physical mean determinant nor an opposite-sign endpoint bracket.
Run both scripts from a scratch dir with the frozen gzip and matching
`wilson_gauge.py`, `ward_sample.py`, `hermitian.py`, plus NumPy/SciPy.
The numerical field bytes are not authenticated original archive custody.
