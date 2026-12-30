# Actual general p-soft pressure by positive finite-difference multimass likelihood
Signed /root/b7_group. Generalizes exact p2 two-mass ff2365b1, original #1787 same AP U01 determinant. Algebraic alternative to complex-root d862694b; true fine likelihood upper and compensated scalar still required. No actual endpoint/profile/grade.

For fixed integer p≥2 put c_j=(−1)^{j+1} binom(p,j), j=1,...,p. Then sum c_j=1, and sum c_j j^k=0 for each 1≤k<p by ordinary finite difference. Define G_p(x)=Σ c_j log(1+jx) on x≥0. Exact integral representation
 G_p(x)= ∫_0^∞ e^-u (1−e^-xu)^p du/u
follows from log(1+jx)=∫ e^-u(1−e^-jxu) du/u; the finite binomial sum gives displayed integrand. Thus G_p≥0, strictly increasing x>0. Differentiating and changing variable v=e^-xu, or evaluating finite difference derivative, yields
 G_p'(x)= p! x^{p−1}/prod_{j=1}^p (1+j x).
Hence for 0≤x≤1, G_p(x)≥d_p x^p with d_p=(p−1)!/prod(1+j)>0, and G_p(x)=O_p(x^p) for small x. For x≥1 write each log(1+jx)=log x+log j+log(1+1/(jx)); because sum c_j=1, G_p(x)≥log x−D_p with D_p fixed (e.g. Σ|c_j|(log j+1)). There is therefore a finite C_p≥1 such that
             G_p(C_p x) ≥ (1/p) log(1+x^p) for all x≥0.      (1)
For explicit choice reasoning: select δ∈(0,1] with δ^p/p≤G_p(1); choose C_p≥max(1/δ,(1/(p d_p))^(1/p), exp(D_p)(1+δ^-p)^(1/p)). For x≤1/C_p use small lower; for 1/C_p≤x≤δ use monotonicity and ≤x^p/p; for x≥δ use log(C_p x)−D_p≥(1/p)log(1+x^p). Increase C_p further if needed to ensure C_p∏ j^{c_j}≥1; this also follows by large-x limit. For p=2 previous exact C2=2 sharper than this simple constant.

At original actual A=C D massless, true singular σ per skew pair, choose s_j=j C_p t²>0 and actual proof masses m_j²=s_j/(1+s_j). For σ>0, x=t²/σ², each soft pair factor σ(1+x^p)^{1/(2p)} is ≤ σ exp(G_p(C_p x)/2)=∏_j (σ²+s_j)^{c_j/2}, by (1) and sum c_j=1. At σ=0 both sides continuous finite positive (explicit choice C_p∏j^{c_j}≥1 ensures t≤t sqrt of that product); no vacuum inverse. Multiplying over K=6n⁴ true skew pairs and using original positive mass formula yields
 rho_t^{(p)}(U) ≤ C_num ∏_{j=1}^p p_{m_j}(U)^{c_j},
 C_num=∏_{j=1}^p(1+s_j)^{K c_j/2}
      = exp[(K/2)G_p(C_p t²)] ≤ exp(C'_p K t^{2p})          (2)
for t sufficiently fine (fixed p/C). High numerical UV factors cancel through powers1,...,p−1 explicitly. Negative exponents are of strictly positive proof-mass Pfaffians, never p0. This is not the full positive mass majorant or arbitrary interpolation.

For all these masses on exactly the same original compact gauge/auxiliary law define Z_j>0 and π_j. Select any reference proof mass j0, e.g. j0=p, and R_j=dπ_j/dπ_{j0}= (Z_{j0}/Z_j) p_{m_j}/p_{m_{j0}}. Sum c_j=1 gives exact integrated positive receiver
 Z_soft(t)/Z0 ≤ C_num [ ∏_j Z_j^{c_j}/Z0 ]
               E_{π_{j0}} ∏_{j≠j0} R_j^{c_j}.              (3)
The last moment is ONE true original complete-history law with possibly negative likelihood powers, not products of different normalized masses or coarse marginals; fixed p means only finitely many moments, but they are genuine fine relative-pressure conditions. Hölder could bound this by individual positive and negative powers under the same reference if all those actual moments are available; no such bounds inferred merely from scalar partitions. For p2 c=(2,−1) and j0=2 this is actual fine chi-square as previously.

Scalar detail: each original log Z_m may be written log Z0+b_N m²+... if actual original compensated expansion supplies this. Since m(s)²=s/(1+s), any fixed analytic polynomial in m² of degree<p is analytic in s near0, and the finite difference Σ c_j cancels Taylor powers1,...,p−1 in s exactly, leaving O_p(t^{2p}) times the relevant bounded numerical Taylor coefficients. If they are extensive O(n⁴), their scalar contribution is O(n⁴ t^{2p}), harmless at p4 physical t=B a or p2 reduced charged t=B a β^-1/2. But this calculation does NOT prove the actual full remainder of this combination or actual analytic radius as large as m_j~t. Those and the joint fine likelihood moment remain missing. In particular for literal charged physical mass running a/β the reduced b=aβ^-1/p may already correspond to growing renormalized mass; not obvious pressure bound is true. NP exact necessary rank/sector consequences6135216c accepted. We give sufficient criterion not an equivalence to original filled bound or physical spectral density.

All pointwise and integrated comparisons retain the original true massless denominator, actual unweighted gauge density, exact charge/AP orientation, zero mass sectors and arbitrary nearzero pairs. No inferred interacting profile, no grade.
