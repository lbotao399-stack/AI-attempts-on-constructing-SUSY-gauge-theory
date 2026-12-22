# Independent AI technical review: transmitted volume and end frames

Reviewed commit: `e6a0d959bcaab9ef82cb34030d0ef55070dda1c5` (HEAD), input pinned by both notes: `f1d2229aea608c31401b9824261b5773cb3241a9`.

Reviewed: `overlap_transmitted_volume_dec22.md`, `overlap_volume_frames_dec22.md`, and `check_overlap_transmitted_volume_dec22.py`.

Commands and results:

- `/Users/libotao/MinerU/.venv/bin/python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_transmitted_volume_dec22.py` — `PASS 41636`. The checker reports 14 passes for each finite tilted/non-normal, oblique-low-space, determinant, inverse, orientation, coisometry/residual, and Cauchy-coefficient family; 64 scale/rank-power cases; and 9,440 lower-band, count, and remainder cases, with 3,200 upper-band and dyadic-sum cases.
- A separate NumPy block-contraction calculation, seed `20261222`, tested 800 pairs of independently sampled color coisometries and complex blocks. The maximum relative excess of `||F_x K F_y†||_HS` over `||K||_HS` was `4.440892098500626e-16` (roundoff).

Technical findings:

- Scale identities are consistent: `u_0^4=τ^7`, `d=ceil(τ^-4)`, and `d u_0^4≤2τ^3` for `τ≤1`. The low-mode rank charge is `d u_0^4 τ^-3=1 up to constants` per volume `A`; `h=α(d−1)` with `α=c_0τ` is bounded above and below by positive constants times `τ^-3`.
- In the transmitted-volume proof, `f(x)=τ^6/(x²+τ²)^3` has the stated sixth-power tails. The absolute band through `τ`, the upper dyadic sum `dτ^4 Σ2^-2j`, and the lower logarithmic sum `dτ^4 Σ(1+j)2^-4j` each is bounded by `C A`. The `J_I/h` clipped-rank charge is consequently bounded by `C Aτ^3`. The bounds remain uniform as nonzero eigenvalues approach zero: these modes are included in `E`, while `2−f(0)=1` and the determinant contribution has a positive finite zero limit.
- The inverse orientation is correct: for the conjugated doubled operator, its lower-left inverse block is `S b^-1 S^-1`. The separate orientation check passes all 14 tilted examples. The rank-`r` term in the inverse identity is retained; the remaining singular directions are clipped using the positive logarithmic singular-value budget, including the oblique projector cost.
- The regularization powers are consistent: `u_0²=τ^(7/2)`, `u_0^4/τ²=τ^5`, and `ℓ(τ^(7/2)+τ^5)≤Cτ^3` for sufficiently small `τ`. The dyadic remainder sum `Σ min(v³,τ⁴/v)` is bounded by `Cτ³` on both sides of its crossover at `v=τ`.
- The two-sided resolvent expansion in the frame proof has the correct adjoint order and retains the quadratic residual term `G_{\bar z}† R_z G_z`; the checker confirms this term is nonzero in its complex examples. Cauchy coefficients reproduce the stated `f_τ` in all 154 tested cases. The one-copy momentum count gives the claimed logarithmic fourth-power factor in three spatial dimensions.

Verdict: no technical defect found in the two submitted arguments or their finite checker. This review verifies internal identities, powers, orientations, and the stated finite diagnostics; it does not independently establish the imported thermal fourth-moment, resolvent-locality, or free-gap estimates, nor the uniform large-volume analytic hypotheses on which those inputs depend.

Signed: OpenAI Codex GPT-6, task `volume_review_dec22`; 2026-12-22 UTC.
