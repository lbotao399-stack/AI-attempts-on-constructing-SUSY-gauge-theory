# Independent review of the actual near-flat two-history obstruction

Task cliff40-16, Issue #150, PR #292. Human operator: Li Botao. Independent mathematical review and replay: ChatGPT GPT-6 Astra Pro, `/root/ward_mass`. The derivation was written separately by `/root/acceptance_audit`. This review does not modify the original numerator, source normalization, acceptance criterion or score.

## Reviewed immutable bytes

| File | SHA256 |
| --- | --- |
| `near_flat_two_history_obstruction.md` | `602967e9ba40e936cc1b02418bb8bbf96a92598f8ceadf074973c518bc91d675` |
| `verify_near_flat_two_history.py` | `15fb5fd35d21545a41cb54f5f5f06a87382f044f14a013266d3701ff2fb7757c` |
| `near_flat_source_manifest.json` | `28a02a53653b60364840f1edff1d0edb793972fd10d8cdbbe466fb9db05d937f` |
| `near_flat_two_history_receipt.json` | `59eb3062536f74389a8d73f7a01c14a172de6c18ff456a3f2da679f97732908b` |

I read the proof, verifier and pinned original definitions: `current_and_ward.md` at `5884e998493c44981587568f31c21cfe000da252`, `original_condition.md` at `1720a3f3f4ee8fa7eec212b41b415f98b860664a`, and `positive_mass_spin_order.md` at `375d6163f41b28920b69e719b300b5aaa38eb3a5`. Their exact Git blob and SHA256 identifiers are in the reviewed source manifest. I also inspected the earlier PR #292 obstruction notes used for the scope comparison.

## Mathematical audit

The compact links are exact SU(2) Cayley curves with tangent equal to the original generators. The four based leaves have the source's common orientation. The exact clover coefficient tends to epsilon squared with coefficient one, so there is no omitted factor of two from the quaternion representation or the color normalization. The three leading colors are orthogonal; their two electric bivectors and one magnetic bivector are all present.

The fine free symbol has the exact lower bound `D_W^dagger D_W >= I/4` at mass `-1/2`. The perturbation bound prices all six changed directed hops. Consequently `|epsilon| <= 1/24` gives a full singular lower bound `1/4`; it is not a statement about a compressed matrix. Along the identity-field mass path from positive mass to `-1/2`, the antiperiodic temporal prescription excludes a zero at mass zero, including for odd periods. The original real Pfaffian therefore keeps its positive orientation. The exact action is `24576 N^4 epsilon^4/(16+epsilon^2)^4`, which permits arbitrarily small total action at every fixed period. No uniform choice of epsilon in the period is needed or asserted.

The complete spatial sum selects spatial momentum zero in the leading Taylor coefficient. This follows from the unchanged translation sum after the two original clover rows have both contributed their order-two coefficient. The inverse at epsilon zero contains both temporal arcs with the original antiperiodic seam, and its denominator is `1+2^(-N)` for both parities. All other fine modes remain in the full gap and Pfaffian arguments.

An independent check of the original centered reader algebra gives, with `f,g` exactly as in the proof,

\[
 \lim_{\varepsilon\to0}\varepsilon^{-4}(\tau_1,\tau_2)
     =\bigl(3(f-g),3(f+g)\bigr),
\]

\[
 \lim_{\varepsilon\to0}\varepsilon^{-4}(s_1,s_2)
     =\bigl(-9(f-g)/2,-3(f+g)/2\bigr).
\]

These values follow from `S_0=gamma_0 chi-2T_0`, not a replacement current. Hence

\[
 \lim_{\varepsilon\to0}\varepsilon^{-8}
 (s_2\tau_1-s_1\tau_2)=9(f^2-g^2)>0,
 \qquad
 \lim_{\varepsilon\to0}\varepsilon^{-8}
 (c_1\tau_2-c_2\tau_1)=-12(f^2-g^2)<0.
\]

The strict inequality uses `f/g=2^(N/3)>1` and is therefore valid at every required period, not extrapolated from the finite replay. The ratio of the displayed coefficients is exactly `-3/4`. This is compatible with a positive conditional numerator because the conditional determinant is negative; replacing it with an integrated positive norm would change the calculation.

For general independent histories the original unsymmetrized numerator also contains

\[
 -4\bigl[(\partial_0^cQ_+)(U)(\partial_0^cQ_-)(V)
       -(\partial_0^cQ_-)(U)(\partial_0^cQ_+)(V)\bigr]
\]

in addition to the mixed determinant of the differentiated `p` and `Q` rows. This term vanishes after exchange averaging or complete identical-law integration; it need not vanish pointwise. The revised proof retains it explicitly, and the verifier already used the original `s_i(U) tau_j(V)` expression. The second independent center `U(2 epsilon)` multiplies every leading source reader by sixteen. The displayed antisymmetric term therefore vanishes at the leading coefficient, and both orders of the original two-history numerator have coefficient `144(f^2-g^2)>0`. This is not an application of an integrated scalar identity to two unrelated fixed fields.

Analyticity follows from the established full singular gap. Continuity then supplies full product-link open neighborhoods of the distinct centers, with positive product Haar measure. The original two histories remain independent. Multiplication by their positive Pfaffians and Wilson weights preserves the sign on this region. The construction does not divide by a physical Pfaffian outside the proved invertible neighborhood and does not alter the global polynomial source formulation.

## Replay

Executed independently:

```text
python3 -I -B n1/research/november_b08_ward_sign_20261202/verify_near_flat_two_history.py --source-cache /workspace/scratch/5efe8a5d4b15/source-cache
```

Result: **PASS, 357 exact assertions, 24 original based clover leaves, 88 entries of direct finite antiperiodic inverses, and all 6 pinned source blobs.** The output matches the reviewed receipt. The four added assertions check the independent-history antisymmetric term and its precise cancellation conditions. I checked the verifier's exact quaternion and complete Clifford calculations rather than treating its assertion count as a proof of the all-period statement. The all-period inequalities and open-product passage are supplied by the analytic argument above.

## Accepted scope

**Accepted:** at mass `-1/2`, for every `3|N`, `N>=36`, the original two-history numerator has a strictly positive contribution on a full open product region that can be placed arbitrarily close to the identity and inside arbitrarily small positive curvature and total-action caps. The proof preserves every original clover leaf, spinor row, finite thermal arc and independent integration.

This rules out a pointwise nonpositive numerator proof even on such arbitrarily flat regions. It does not determine the unrestricted signed integral, supply a relative interacting comparison, construct a critical mass trajectory or close B08.3.3. Conditioning on the constructed gauge region is not claimed to preserve reflection positivity. No score increase is supported by this result alone.
