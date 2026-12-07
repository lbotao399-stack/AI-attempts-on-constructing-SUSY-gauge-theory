# X3: exact separation by zero-slot multiplicity in the native compensated pressure

Keep the actual AP gauge/Pfaffian law at beta=4 log N. Fix k=N when comparing masses; c_k is the exact asymptotic h_k(x)/x at infinity, c_k~e^{-gamma}/log k. Denote by q(U) the number of exact complex zero slots. With positive nontrivial singular values grouped by true quaternion quartets, the exact weight is
    G_k(u;U) = (c_k u²)^(q/4) P_+(u;U),
    P_+(u;U) = product over positive quartets of g_k(σ²;u),
    g_k(s²;u) = s² h_k(u²(1-s²)/s²).
Slots at σ=1 give factors 1. The exponent q/4 also follows directly before grouping from the physical Pf spectral convention. At u=0, P_+ equals the reduced Pfaffian spectral product, including on instanton sectors where the genuine sea weight is zero.

**Exact sharp additive scalar bound.** The convexity of h_k from the scalar compensation formula and the exact finite asymptotic slope c_k imply h_k'(x)<=c_k for all x, including at zero by a one-sided limit. Since h_k(0)=1 and h is increasing,
    0 <= g_k(s²;u)-s² <= c_k u² (1-s²),    0<=s<=1,
with equality in the upper bound at s=0. Thus the effective squared regulator r²=c_k u² is not just a comparability scale but bounds the additive spectral error with constant one. Telescoping products of factors in [0,1] gives
    0 <= P_+(u;U)-P_+(0;U) <= c_k u² Σ_j (1-σ_j²) Π_{ℓ≠j} g_k(σ_ℓ²;u)
                           <= C V c_k u².
The first upper is in terms of actual positive reduced cofactor weights, not an unweighted trace substitution. It would provide a pressure bound if their native integral relative to Z0 were controlled; no such claim is made here.

Let B be any fixed gauge-measurable event and define A_q(B)=∫_{B∩{q(U)=q}} ρ_gauge P_+(0). Then exactly
    Z_{G_k(u)}(B∩{q(U)=q}) = (c_k u²)^(q/4) [A_q(B)+R_q(u;B)],
    0 <= R_q <= C V c_k u² ∫_{B∩{q(U)=q}}ρ_gauge.
This is a genuine at-fixed-N expansion with explicit nonnegative error, even for topological sectors whose massless Z vanishes identically. In particular A_0(all)=Z0; all exact zero sectors and the regular q=0 remainder contribute positively to Z_G/Z0−1. A positive-measure exact-zero stratum has A_q>0 on its own support because P_+(0)>0 pointwise. Ordinary near-zero neutral modes are still in the regular R_0.

**Exact two-mass suppression with the actual normalization.** For u<=v, monotonicity of P_+ proves
    Z_{G_k(u)}(q≥J) <= (u/v)^(J/2) Z_{G_k(v)}(q≥J).
The same inequality holds with event |index D|≥J, since q≥|index D|. In particular physical u=N^-1 versus v=N^-1/2 gives N^(-J/4); a single index-four sector gives N^-1 and the high-index sectors give a growing gain. No use is made of m-threshold index-floor assumptions; for topological charge Q known to satisfy index=4Q, set J=4|Q|. To normalize by Z0 one still needs control of Z_G(v)/Z0. The exact inequality is one-sided because q=0 can have many positive ultrasoft neutral slots and exact q>0 can also occur in index zero. Using only the prior cap law also gives exp(CVα)[C r²/η²]^(q/4) for exact q, which is useful only for q≫Vα/logN and cannot suppress the known index~N² fixture. Thus there is a precise topological pressure separation but no polynomial ambient bound or score credit.
