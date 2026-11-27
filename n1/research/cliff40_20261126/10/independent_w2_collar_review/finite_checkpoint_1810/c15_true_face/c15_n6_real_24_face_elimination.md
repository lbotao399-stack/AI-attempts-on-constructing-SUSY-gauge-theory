# Genuine N6 24-label face, 58 classes: bounded exact interval contraction

Scope: original periodic N6 one-link defect and all 58 exact frame-support classes per site from c15_n6_exact_frame_compression.md; actual October normalized tagged N6→N2 StepData with original field/phase pins in the earlier note. Keep coarse x3=0 3D face, all **24 separate positive edge labels** along axes0,1,2 at the 8 sites, each terminal fixed to I. Other 40 native positive labels explicitly integrated with full probability Haar, not fixed at I. Actual common z=1. Scope is conditional on a single actual fine field U, not new original signed fine-law integration or Calendar.

## Exact preprocessing and finite compute budget

Reuse certified per-edge weighted subpoints (24–36 blocks, preserving original cutoff and both Best/Fallback), then combine each antiparallel pair only by multiplying its two true dual factors (L,J)=(L1L2,J1L2+L1J2) at shared endpoint states, with orientation/order retained. There are 12 combined pair tables plus 8 true 58-entry prior factors. The other site priors integrate to one. Thus the contraction does not enumerate 58^8 frame assignments or independently reset site frames. Eliminate width 3 with order (0,6,10,2,4,8,12,14), then an independently permuted valid order by xor14 on existing site indices as a cross-check. Both evaluate 56,781,014 bounded candidate rows with peak scope 58^4 streamed (no giant allocation; outputs max 58³). Runner guard rejects width>3, more than 10^8 rows, or CPU subprocess wall >30s; compiler timeout 12s, no continuing jobs.

Leaf values are outward integer intervals at scale 10^23 using rational square-root bounds and positive exp(r+1) series with explicit Taylor tail. Combine the two directional factors at leaf precision before division by 8². C++ contraction uses S=10^16 signed fixed point, outward integer division, checked 64-bit overflow (-ftrapv) and 128-bit products. Fractional normalizer ((e Z)/8)^24 is restored using independent exact SU2 series; W_z=J−24 m W at common z=1, not the uncentered raw sum J. Same method preserves all original fine-only marks O_i(U): they multiply this same conditional weight/jet, or use the original direct cofactor at zeros. No original point-source mark value or cross-U Ward covariance acquired.

Two Mac runs both terminated successfully (factor prep 3.68s/3.81s; contraction 3.84s/3.79s; total 8.77s/8.24s). Intersect outward intervals:
- W in [1304660095.01586505873376021103409, 1304660095.01634333817607980190323]
- W_z in [23778816908.43223872242147887229313, 23778816908.44154325773621260344805]
- W_z/W in [18.22606286439255583532676, 18.22606286440636915464729].
The likelihood W is a density on fixed retained terminals and need not be ≤1. These are actual deterministic fixed-U source factors, not probabilistic samples or a fitted approximation. The C++ minor warnings are harmless qualification warnings; compile and replay exit 0.

## Missing-face distinction for raw normalized-kernel derivative

At original U and shared frames before tag sums, for every omitted edge `∫K_z dHaar=1` and `∫K_z(r−m)dHaar=0`; the omitted score terms are therefore exactly zero under the true omission. Uniform finite bounds near z=1 and native compactness justify interchanging derivative with terminal Haar. Hence
  ∫_{outside} ∂_z W_full(U,V) dHaar(V_out) = ∂_z W_face(U,V_face).
With original signed or absolute fine weight, the same equality holds for D_z and original raw marks N_z after fine integration (use the pinned integrable direct cofactor). It does **not** say D_z^face equals a full-fixed D_z for any specified omitted terminal value. Nor is the unweighted Haar mean of pointwise normalized scores generally equal to face score: the conditional averaging uses W_full/W_face.

Independent exact original flat U=I control, all terminal links I: every true prediction is I and all tag masses sum to one. Thus face W=K_z(I)^24 and full-fixed W=K_z(I)^64, with common-z log-score difference exactly 40(1−m). Independent rational z=1 bounds give 30.3922<40(1−m)<30.3923. Also W_z(full)/W_z(face)=(64/24)K_z(I)^40>1, since e^z>Z(z) for z>0. This is an explicit raw derivative non-equivalence at genuine fine assembly, not a claim on unknown actual full ensemble. Without a fixed-tail source one cannot convert the computed face into the 64-fixed Ward gate.

Replay: python3 -I -B verify_c15_n6_real_face_budget.py. Alternate replay executes same pinned script with deterministic order xor14; see last proof/report. Source C++ SHA d6b36b6acff2dca8caa70e54de05f52fd60aa340efe63bdd601053ab64bfcdcf; orchestration SHA 6a7f6e67bbcbed1507be79f5be49a550a990717548f2d573b1c957779d2c4b13. No sampling, GPU, Git, or full-law result.
