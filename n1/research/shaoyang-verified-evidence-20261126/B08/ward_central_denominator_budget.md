# B08: an explicit budget for the normalized complement only

This combines the [whole actual-chart complement bound](ward_global_tree_haar_upper.md), [original six-channel cofactor envelope](ward_six_channel_curvature_power.md), and [positive physical vacuum lower bound](ward_central_log_lower.md). It does not bound the central Ward errors. All estimates here remain at the fixed original N=42; the notation preserves the mass window |m|≤1/2592.

Use P=9V−3, L=log(1/g), and the positive rational constants C_co and c_lo in the central vacuum note. The normalized signed partition function (no absolute substitution) is bounded below by (c_lo/2) g^P L on its stated explicit interval. For channel i with exponent q_i=4 (c), 5 (tau,s), set

    B_i = 12 N^(3+q_i) 9^(6V−1) C_co 2^P,
    B = 12 N^8 9^(6V−1) C_co 2^P.

The half-inverse-coupling complement estimate multiplies the pure gauge bound by 2^(P/2), rounded up to 2^P. The exact source envelope contributes (4/e) sqrt(p_sink p_probe)≤12, with p_sink,p_probe≤6. Therefore the true signed normalized contribution from the complement to each of the six scaled channels satisfies

    |R_i,complement| ≤ 2 B_i / (c_lo L).

Consequently for any desired positive per-channel allocation epsilon, a sufficient range for this **one contribution only** is

    0 < g ≤ min{ r_*^4,
                 exp(−2 · 9^(6V) C_co / c_lo),
                 exp(−2 B / (c_lo epsilon)) }.

The existing tree bracket gives tolerance 1/20 as a sufficient common per-channel **total** error. Taking epsilon=1/40 here reserves the other 1/40 for as-yet unbounded core/central-model differences and changes to numerator and denominator. The statement above bounds the addend with the full physical denominator, not the change from replacing the full denominator; that replacement requires its own signed error accounting. No claim of a coupling threshold for a real Ward zero follows, and these conservative constants are not aimed at a usable run.

Exact arithmetic check: given a common channel magnitude bound 203, perturbing all six by at most 1/20 changes either two-by-two determinant by at most 4·203·(1/20)+2·(1/20)^2=8121/200<41, the smaller known endpoint margin. This verifies the bookkeeping tolerance, not that the missing 1/40 is physically achieved.
