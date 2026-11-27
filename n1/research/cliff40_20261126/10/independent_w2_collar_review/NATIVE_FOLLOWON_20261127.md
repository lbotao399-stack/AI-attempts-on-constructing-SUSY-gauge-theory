# Native follow-on checks: fixed-volume resources and actual probe geometry

- C14: the three-slice electric-source operator has 144 signed quaternion
  monomials, coefficient L1 bound 72. `c14_thermal_resource/split_check.py`
  checks the count, charged/physical spectra counterexample and weighted
  Hölder bound, with the finite proof in the same directory. The one
  untouched physical bond does not convert the other, charged intermediate
  block to a physical norm. No uniform relative T² sandwich is certified.
- C15: the same fixed literal gauge field and terminal permit the exact
  **second common Rep.beta derivative at zero** for the origin identity
  event. The connected sum uses 8 same-edge contributions, 28 incident
  pairs and 56 distinct incident-to-exterior bridge pairs (64 physical
  edges in the cache). Total approximately −0.399487509; the bridge part is
  about +0.006055926. Documentation/implementation and brute force
  check: `python -W error -B -m unittest -q test_common_zero_second`
  with mpmath under `c15_native_bond_fixture`; 2/2 independently passed.
  No claim for positive beta, integrated gauge fields, or signed C15.
- C16: the matrix is the original 21-probe finite-cutoff geometry at
  `99659dfc`, not invented numerical response data. Its electric and
  magnetic diagonal projectors have exactly zero weight on the fourth-order
  row (needed for the odd sector only). Their response amplification L1
  bounds are approximately 4.697 and 4.783. Run
  `python -W error -B check_coupling_projector.py` and
  `python -W error -B check_signed_scalar_log.py` under
  `c16_native_projector`. Both ran independently. The recovered (3,5) was
  an injected algebra control, not a measured running coupling.
  Actual 20 matched second-order coefficient inputs from the same C15
  coarse law and a nonzero signed base are still missing.
- E07: one pinned N6 source batch with 18 origins/216 RHS, streaming
  per-origin blocks with no full dense batch-source or residual arrays.
  Mac actual peak 1.07 GiB and 15.84 seconds first certified run.
  Independent replay: 16.43 seconds and all 18 ordered marks/IDs identical,
  residual 3.50e−15. Set the three BLAS thread controls to 2 as in the
  preceding replay, then run `python -W error -B sparse_18origin_fixture.py`
  in `e07_d4_fixture`. Verify recorded receipt via
  `shasum -a 256 -c SPARSE18_SHA256SUMS` and
  `python -B verify_sparse_18origin.py`. Timing fields are not hash-equality
  evidence for replays. Only one batch tested, no full all-origin solve or
  sample chain. Candidate execution architecture only.
