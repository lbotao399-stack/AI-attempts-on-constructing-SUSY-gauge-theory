# Optional E07 D4 sampled-row sidecar

Pinned source #53 commit 9862aa2a5fe6493ebf35960501100dab6570dc5f. Apply E07_D4_CAPTURE.patch from the original ward_ensemble directory. Default invocation adds no fields and does not affect legacy numerical path, serialization, CRC, proposal law, acceptance, W or reported Ward moments.

The new path explicitly requires both --capture-d4 and --d4-anchor PATH. The anchor binds source commit, updated runtime SHA256s, native side, AP spin convention, exact ordered source origins, rational masses and t-1,t cuts. Anchors are reviewed inputs; a hash identifies the supplied implementation, not proof of physical validation. Never copy a test anchor to a production domain. The native_anchor_example.json is a static example for center -1/5184. Use the literal runtime and full centered mass triple. Missing, mismatched or stale anchor fails before warmup. New sidecar is emitted from current, not trial, so a rejected proposal repeats exactly its retained side data.

For each mass the sidecar contains J at cuts t-1,t, three source channels E/B/full, C and Cγ0; D4 is their negative half difference. Field digest binds canonical link dtype/shape/bytes. Propagators from the same original even-Schur call are reused and every origin is folded exactly as in the existing projector. Capture does not cause additional factorizations, and no assumption of new source uniform boundedness is made. P/W times J is recorded against the unchanged *legacy* W only on nonsingular measured fields. That marked quotient is **not** bounded by one. Do not pass these new coordinates through the legacy bounded-mean proof or compute a new envelope without generating a separately justified history and specifying the physical a,g,smearing scaling. A source-saturation or new signed denominator estimate is not claimed. Existing archives without U do not permit retrospective D4 reconstruction.

Independent CPU test: OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 python -B test_protocol.py (NumPy+SciPy zhetrf/zhetrs). Tests two deterministic N4 seed fields, three fixed origins and the original mass triple; not an ensemble or an E07 physical limit. It verifies byte-identical legacy row packets, same old outputs with sidecar removed, sidecar scale/recombination, distinct exact field IDs, and anchor/field mismatch rejection. Code runs no Markov or Wilson sweeps. No GitHub changes.


Reproducing this scoped PR artifact: `PYTHON=/path/to/python bash
replay_fixture.sh /path/to/local/clone` with the frozen commit present in
the local clone. The script validates all five Git blob IDs, assembles
the patch in new scratch, and runs only the deterministic fixtures (no
sampling, publication or service changes). Parent independently verified
patch dry-run, all five original upstream Git blobs and the 6 negative
controls with two positive deterministic fields. The sample anchor is
an engineering fixture and never a production permission/approval.
