# N42 original signed pressure stencil at one certified ultraweak fixed beta

Take N=42, V=42⁴, original Wilson normalization exp(−S_W/g²), periodic space and antiperiodic gluino time. Fix **one** coupling

    g = (1/2) min[(10^(-11)/4)², exp(−10^5 C_v)],
    C_v = 310 + 189^(6V) C_co/K_N,

with the exact constants in [the signed original vacuum comparison](../B08/ward_vacuum_measure_matching.md). This is a symbolic positive real coupling, not a numerically sampled or practical g. Use three original bare masses m_j=−j/10368, j=1,2,3, inside the signed negative cap, all at exactly this g. Set h=1/10368 and t=2h. The same comparison proves, for each of these masses, Z_j=K_N P_free(m_j)g^D log(1/g)(1+e_j), |e_j|≤10^−5. Consequently each **actual original signed** log ratio r_j=log(Z_(j+1)/Z_j) differs from its free counterpart by at most log[(1+10^−5)/(1−10^−5)]<3×10^−5. This uses a mathematical same-beta compact enclosure, not a separate archive or empirical estimate.

The free center Pfaffian is positive. Its exact log is 3 Σ_p log B_j(p), where B_j=(Σ(1−cos p_mu)−jh)²+Σ sin²p_mu; factor 3 is the adjoint color multiplicity, including the four-spin determinant and its Pf square root. The paired signed thermal momenta have p_4=(2l+1)π/N, not a periodic zero mode. Replay accounts for all 3,111,696 momenta (spatial permutations/sign and temporal sign only), directed Machin pi and Taylor sine/cosine intervals, plus the explicit atan_h series for log(b/a) when |(b−a)/(b+a)|<1/100. The degree-seven log polynomial error is ≤2·(1/100)^9/[9(1−1/10000)]<3e−18 per summand. The common normalization and constant free factors cancel exactly in the paired log ratios.

The actual original signed ratios are approximately −422.61184 and −422.61774 with propagated outward errors. Inserting them in [the fixed-beta convex secants](c14_three_mass_log_ratio_certificate.md) yields the rigorous rounded result

    1.4078 ≤ C(2/10368) ≤ 1.4085,

where C is the dimensionless signed, fully integrated original local +mass coefficient. This is strictly narrower than the generic [0,6/(1−t)] interval. It covers one fixed point, not a claim about a physically tuned trajectory, field-conditioned minor, continuum rescaling, or full C14. Reproduce: OPENBLAS_NUM_THREADS=1 python3 -I -B c14_n42_actual_pressure_stencil.py.
