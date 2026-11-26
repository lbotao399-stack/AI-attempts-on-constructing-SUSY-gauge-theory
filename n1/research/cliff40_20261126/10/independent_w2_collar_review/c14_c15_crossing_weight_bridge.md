# C14 crossing attenuation to the C15 marked signed collar

Conditional quantitative bridge, not a proof of an actual average-sign bound. It uses the [physical reduced massless Wilson singular-gap gate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/262feedb2d12e8ae6676dddfa031e02259bdeffa/n1/research/shaoyang-verified-evidence-20261126/C14/c14_sharper_spectral_flow_gate.md), not the compressed W2 inverse, and the [fixed-base sign collar](pfaffian_orientation_collar.md). The comparisons apply only if the signed amplitude is in fact the same oriented, endpoint-mass Pfaffian in the target W5 conditional expectation. A global thermal signed partition bound and a local conditional bound are different inputs.

## Pointwise finite attenuation and the correct event

Set endpoint mass m0=−δ, let P0 be its positively calibrated real Pfaffian, and let X be the actual negative sector. Along the real mass segment, the C14 gate yields X⊂E_g={reduced σ_min(D_W(0))<δ}. In X there is an odd Pfaffian crossing m_*∈(−δ,0). The ordinary finite fundamental theorem gives

    |P0(U)| ≤ (m_*−m0) sup_{s∈[m0,m_*]} |∂_m Pf(C D_W(s;U))|.

One can avoid derivatives when given a verified root M_*=C D_W(m_*), with full matrix dimension 2n and nullity at least 2r. In the usual unitary C convention the endpoint perturbation has operator norm d=m_*−m0. Complex skew singular values occur in pairs by unitary skew congruence, and |Pf| is the product of one singular value per pair. Thus if the remaining paired singular values of M_* are s_1,…,s_{n−r}, the endpoint bound is

    B_*(U) = d^r ∏_{j=1}^{n−r}(s_j+d).

In particular d≤δ gives (for at least one pair) δ(L+δ)^(n−1) if ||M_*||≤L. This can be too large relative to the actual Pfaffian normalization and scales poorly with n. Finite attenuation is not itself an average-sign estimate. It is licensed on fields with a certified crossing, not on *all* fields in the spectral gate E_g, which also contains some fields without crossings. An estimate on the integral over E_g may use the same extended bound only if it is defined as an envelope for the attenuated negative integrand 1_X |P0| (zero elsewhere), or an independent bound for |P0| over all of E_g.

## Same-law sufficient marked bound

Use the physical positive base law ν_V and tags, including its exact incoming weights and conditional normalization, for each coarse field V. Let M_V=E_ν|P0|>0. Define the following dimensionless upper bounds:
- q_V≥E_ν[1_X |P0|]/M_V; for example an integral bound using B_* over X, or E_ν[1_{E_g}|P0|]/M_V without relying on attenuation. The integrand contains absolute Pfaffian weight. An ordinary probability of E_g under a different pure-gauge law does not give q_V.
- a_V≥sup_z E_ν[|R(z)−1| |P0|]/M_V; b_V≥sup_z E_ν[|R(z)| |P(z)−P0|]/M_V. With R the actual pinned noise ratio, both contributions are present in W(z)−P0; movement of a base-zero Pfaffian is included in b_V.
- t_V≥sup_z E_ν[1_A |R(z)P(z)|]/M_V for the fixed **local** bad-field event A on the real base field. A and the **global physical** spectral-flow gate E_g are not interchangeable. If one uses the W5 noise bound ||R||∞≤3/2, it can multiply a verified absolute marked bad-sector estimate; it cannot turn ordinary ν_V(A) into this weighted bound without an essential amplitude envelope relative to M_V.

After positive global calibration, if 1−2q_V>a_V+b_V+t_V, then σ_V≥1−2q_V>a_V+b_V+t_V. On the complex mark collar the signed full denominator has lower modulus M_V(1−2q_V−a_V−b_V), the trimmed denominator lower modulus M_V(1−2q_V−a_V−b_V−t_V), and the relative trimming error is at most t_V/(1−2q_V−a_V−b_V). The denominators here are E_ν W and E_ν(1_good W); if both are divided by E_ν R, that factor cancels in their relative ratio and does not remove the signed floor. A uniform result needs uniform strictly positive margin across the same intended V, volumes and scales. Cauchy and ordered derivatives use that collar; they do not create localization or a W5 connected-support majorant.

**Unpaid:** neither C14 pointwise support nor the W5 unconditional scalar noise collar supplies the conditional absolute normalization M_V, its negative-weight integral (or evidence of usable root-location and paired singular-product envelopes under ν_V), marked movement b_V, or marked bad weight t_V. It does not identify globally positive thermal orientation with a local source-conditioned signed normalization. Even with those one-insertion inputs, controlling products on one shared field still needs joint conditional estimates and restoration of forced branches.

The exact fixture in `c14_c15_crossing_weight_bridge.py` exhibits both a sufficient margin and failure of replacing relative weighted suppression by small raw crossing probability. It is a finite algebraic test, not a physical ensemble.
