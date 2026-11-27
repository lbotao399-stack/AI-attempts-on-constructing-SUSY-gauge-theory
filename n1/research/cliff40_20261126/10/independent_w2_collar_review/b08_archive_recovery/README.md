# Recovering a numerical history from the existing bounded Ward archive

Use the original input files from pinned commit
`9862aa2a5fe6493ebf35960501100dab6570dc5f`, directory
`n1/research/october_ym_majorana_20261124/wilson/ward_ensemble`:
`bounded-first294.rows.gz`, `wilson_gauge.py`, `bounded_ward.py`,
`ward_sample.py`, `hermitian.py`, and `markov.py`. Copy into scratch
with these scripts. The pinned archive's uncompressed SHA and every
one of its 1,180 line CRCs are checked. Runtime replay uses the
saved seeds/geometry, exact warmup counts and proposal/refresh RNG
draws. The MH draw is consumed but the **recorded** decision determines
the retained state. It does not recalculate an acceptance decision or
launch a new chain.

Facts independently checked:
- 4 chains × 295 retained rows, all recorded proposal modes matched.
  Wilson price matched on all 1,180 rows to 3.42e−13 absolute (12.70 s
  in the first numerical reconstruction). Rejected transitions repeat
  the recorded and replayed retained-state marks/digest.
- Two original native bounded-Ward recomputations (819000 step 0,
  819003 step 294, each 3 masses and 4 source sites) differed in the
  signed weight/channel ordinates by at most 1.82e−12.
  That native Schur replay took 29.74 s, with warnings as errors.
- All 216 temporal lines satisfy the geometric α≤11π/12 threshold
  in 21 retained rows (20 distinct numerical fields), all on seed
  819002. Every archived mass is around −3/4 or −7/8, outside the
  near-zero orientation lemma. This count is not a Pfaffian safety
  coverage rate. The individual weights P/W, not exp(log W), are
  the appropriate normalized absolute reference factors for a finite
  archive summary. Do not pool different mass windows or RNG histories.

From scratch: NumPy+SciPy, `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -W error -B replay_retained.py`; then
`OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2
python -W error -B check_native_marks.py`. Preserve the supplied
source blobs in that scratch directory; resulting field digests refer
to the numerical replay binary64 bytes, **not original archived bytes**.
The compressed receipt includes all 1,180 numerical row digests and
geometry summary. This cannot authenticate prior field-file custody,
replay all native marked ordinates without further computation,
or infer a stationary negative-sign rate / confidence interval.
No original archive bytes or production state were modified.
