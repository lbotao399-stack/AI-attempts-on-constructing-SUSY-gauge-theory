# Evidence-only replay gates for the signed B08 bracket and C16 tape

**B08**: first replay `python -B b08_double_stop.py` in
`b08_bracket_gate`. The endpoint determinant intervals are checked both
by exact corner enumeration and products. To exclude denominator zeros
on each segment, use independent same-law Lipschitz certificates with
strict nearest-grid margins. Opposite numerator signs alone are
insufficient. Base run independently passed 1 synthetic positive and 6
must-deny cases. Next `python -B b08_same_law_test.py`: one fixed
measure, probe/channel order, envelope, sampler and bracket, with endpoint
boxes and denominator derivative evidence bound by typed, content
verified independent receipts. One synthetic positive and five negatives
passed (wrong envelope/sign convention/order/receipt/catalogue). The gate
expects a catalogue digest supplied by an authorized independent reviewer
from trusted state; it does not authenticate people or generate their
proofs. No actual verifier catalogue or asymptotic/completed proof
is supplied here. The archive does not currently meet these criteria.

**C16**: under `c16_native_projector`, independently ran
`python -W error -B check_score_tape.py`. Freeze one externally pinned
expected header including the 324 link keys and all 20 path identities.
Recompute both trace columns and the single shared signed denominator
per history. Uses synthetic values on original path geometries, allowing
exact 20 response recomputations; tested seed/path/denominator/independent
normalizer/width mismatches. Matching declared metadata alone is not
acceptable provenance. No physical response or score recorded.

**Axis binding correction:** use the later
`c16_native_projector/check_score_tape_axis_binding.py` for the
coarse-angle synthetic replay. The original fixture validator alone
did not check score-axis semantics or physical SU(2) trace-pair bounds.
Even a trusted externally pinned header must declare which variables
are held fixed. The negative cases here do not validate any actual
signed histories.
