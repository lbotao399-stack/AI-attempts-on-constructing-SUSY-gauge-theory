## 6. Actual polynomial weighted square summability of dislocation zeros

For every fixed 0≤s<1, actual zero φ lies in weighted ell2 with weight w_s(x)=(1+|x|)^s, after the true ell4 global gauge. This is an upper tail, not a nonzero asymptotic coefficient or physical leakage.

Elementary weighted free HLS proof: partition into dyadic raw annuli A_i of radii 2^i (A0 includes fixed unit ball). For input f_j supported A_j let b_j=||w_s f_j||_{4/3}. If i≥j+3, actual kernel |G0(x-y)|≤C2^-3i, |A_i|≤C2^{4i}, and ||f_j||1≤C2^{(1−s)j}b_j, so
||w_s G0 f_j||_{2,A_i}≤C2^{-(1−s)(i−j)} b_j.
If j≥i+3 the kernel ≤C2^-3j, giving ≤C2^{-(2+s)(j−i)} b_j. For |i−j|≤2 use the unweighted discrete HLS and weight comparability. The annular convolution kernel is summable for −2<s<1, hence ell2 output norm ≤C_s ||b||_{ell2}≤C_s ||b||_{ell^{4/3}}, proving weighted ell^{4/3}→ell2 with exactly the same weight. The free G0 of exponentially decaying g lies in weighted ell2 for s<1 by its r^-3 kernel estimate.

Actual gapped resolvents remain bounded on weighted ellp: conjugate kernel by w_s(x)/w_s(y)≤C_s(1+|x−y|)^s, integrate exponential row/column. The compact/tail Δ split of §4 therefore gives tail operator bound weighted ell2→weighted ell^{4/3} ≤C_s||a_tail||4 by unweighted coefficient Hölder (the single weight stays on the spinor). Composed with weighted free HLS, T has weighted ell2 norm<1/2 after choosing a sufficiently large fixed radius depending on s and U; simultaneously unweighted ell2 norm<1/2. The compact multiplier piece on actual ell2 φ yields exponentially decaying source after the remaining gapped resolvents and fixed stencil X0, so f=−G0 Δ_core φ lies in weighted ell2. Same Neumann solution in weighted and unweighted spaces identifies φ∈weighted ell2. In particular ||1_{|x|>R}φ||2≤C_{U,φ,s} R^-s for any s<1.

No uniform rate across all admitted finite-action fields (tail smallness radius and constants depend on field), no lower tail, no unique continuation, no assertion that actual finite-N native wave inherits physical a^k leakage. This is a true deterministic exterior decay statement for the limiting dislocation, beyond mere ell2.
