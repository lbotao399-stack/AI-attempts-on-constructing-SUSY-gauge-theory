# True beta8 heavy fixed-field inputs, source #53 archive-only
Preferred witness: native N=6,t=2 (origins 0,21,111,126) archived hot initialization seed 810019, ordinary job 5796304, step 0, beta 8, pure warmup 256, m=-3/4, sign −1, even Schur negative inertia 3890 (orientation (-1)^((3890-3888)/2)), price .09890074884231298. Alternate seed 810011, ordinary job 5796302, step 0, m=-7/8, sign −1 (inertia 3886), price .09987359885039765. Input archive job 5802500 is the separate shifted-inertia witness, not the ordinary chain ID. Unrounded field bytes use f64; int32 certificate hashes are separately tagged and MUST NOT be substituted as the floating payload. The existing certificate explicitly validates normalized-sample signs after its quantization error budget.

Both field payloads are in archived field_chunk records, not just sampled mark metadata. verify_fields.py validates every original CRC plus compressed archive SHA256 (122c8485… inertia, 29857f3… ordinary), joins actual jobs/seeds/step/mass/price/orientation, decodes zlib/base64 chunks at exactly contiguous offsets, checks raw field lengths and both storage hashes. fields/ is optional emitted byte-identical local export (f64 165888 bytes, i32 82944). No simulation, LAPACK call or determinant calculation. The two ordinary first checkpoints had 27/32 actual accepts, but no exact outer history tape is archived here; there are 201376 count-compatible histories before constraints. The step-zero archived field is preferred instead of reconstructing a different later field.

Same-field positive endpoint without solve: all 216 temporal holonomies are independently multiplied over exact raw binary64 quaternions treated as dyadics; normalizing each link gives the same product direction as normalizing the raw product. Let k=min q0² of the normalized temporal holonomies (exact positive fraction saved). For each line the effective AP phase distance is at least 2 asin(sqrt(k))/6 >= sqrt(k)/3, and 1−cos(theta)>=theta²/3 on [0,pi/6]. Thus Re D_W(m)>=m+k/27; choose the exact rational m_plus=-k/54, where all m>=m_plus have strictly positive real part. The real oriented Pf stays on the positive large-m branch. Combined with the prior archived directed-inertia negative certificate for the same normalized field, continuity guarantees a vacuum Pf zero between m_negative and m_plus: approximate m_plus=-1.18646518e-6 (810019), -6.82448837e-7 (810011). There is no assertion of a simple root, exact corank two, nonzero projected cofactor or B08/Ward bracket.

Future deterministic verification after separate approval: on one hash-pinned f64 field normalized as exact dyadics, independently bisect **certified mass orientations**, not field indexes. Treat uncertain factors as unresolved. At a mass window where rank-2 spectral flow is plausible, isolate a complement with certified nonzero oriented Pf minor and prove reduced 2x2 skew scalar vanishes with a nonzero derivative; only then check original four-origin marks. Opposite signs alone do not distinguish corank two from a higher odd Pf multiplicity. No commit or production activity.


## Replay
Use the two original #53 archive blobs at `9862aa2a5fe6493ebf35960501100dab6570dc5f`,
under `n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/`:
`finite_inertia/cluster.rows.gz` (Git blob `89f0ee21d0db5302e642cf3f481cc3f9d56db1c2`)
and `ward-a8-extended-2048.rows.gz` (Git blob `347eb72ae93917190f1045f1a655b59dcf649d35`).
Run `python3 -I -B b08_verify_archived_fixed_fields.py cluster.rows.gz ward-a8-extended-2048.rows.gz`
with NumPy, and compare stdout byte-for-byte with `b08_native_fixed_field_witness.json`.
Replayed on Mac with NumPy 2.2.6: exact JSON match for both real fields and all 216
temporal holonomies on each. This verifies archive identity and the new positive
endpoint, not a rerun of the original negative-endpoint factorization.
