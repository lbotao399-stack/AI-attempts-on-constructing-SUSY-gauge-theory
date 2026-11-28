# C16 original 168: correct four-pin gluing and its native obstruction

This packet is a full-support identity and native conditional/cap test. It is not a proof of the full168 sign. The held-center right90 sign is not used as a global right estimate.

## Literal source split and independent custody
Use exact half_cut[1] original source digest 3d14ea930d3ef0ac0fca0816cb62d33de0a6aab0f80d195cf771597557d8a057. The sets are 74 left odds, four independent original separator odds and 90 right odds. The four h6 even centers shared in a naive neighbor enumeration belong entirely to R; no factor occurs on both sides. The 5,264 physical primitive edges split 2,378 to L and 2,886 to R. Original unit phases split 5/10. One left marked source edge touches separator p1=(5,3,4,3), through original (4,3,4,3); none touches any right pin edge. From the active left primitive graph, all 344 vertices stay one component with the four separator pins included. The distances from pins in original ordering to four active left source-support vertices [(4,3,4,3),(5,3,4,3),(5,3,4,4),(5,3,6,4)] are [1,0,1,5], [7,6,7,5], [25,24,23,27] and [31,30,29,27]. Distance alone gives neither exact factorization nor a signed covariance estimate.

## Full-support identity
Let Z_i(k,s;p)>0 be each exact conditional Haar partition at the same four pins p, with all four cross even fields included in R. The combined original partition is Z=∫Z_L Z_R dH(p), where H is the independent product SU(2) Haar prior, not the k-dependent posterior. Fine phases require holding the left pin-incident mark inside the L factor, not defining left as s-independent. At s=0 set μ(dp)=Z_L(k,0;p)Z_R(k,0;p)H(dp)/Z(k,0). Define conditional scores A_i=∂_s log Z_i, B_i=∂_k log Z_i, C_i=∂_s² log Z_i, D_i=∂_k∂_s log Z_i, E_i=∂_k∂_s² log Z_i and let A,B,C,D,E denote sums across i.

Normalized derivative at s=0: ∂_s² log Z=E_μ C+Var_μ A. Differentiating this formula in k, using ∂_k E_μ f=E_μ∂_k f+Cov_μ(f,B), gives
    J_168=E_μ E+Cov_μ(C,B)+2 Cov_μ(A,D)+Cum_μ(A,A,B).
The variance in the curvature identity is nonnegative, but its k derivative is not. In particular Cov(C_L,B_R), Cov(C_R,B_L), Cov(A_L,D_R), Cov(A_R,D_L), and Cum(A_L,A_R,B) cannot be dropped or folded into the conditional right90 derivative. There is no positivity assumption on these normalized response terms.

At s=0 the posterior is invariant under simultaneous quaternion conjugation. As vectors in the common active source axis n, A(n;p)=n·a(p), D(n;p)=n·d(p); C and E have only even quadratic/scalar source-axis dependence (these are functions of p, not powers of independent angular fields). Hence E_μ A=E_μ D=0; for any single fixed n there is the exact orientational reduction
    J_168=E_μ barE+Cov_μ(barC+||a||²/3,B)+(2/3)E_μ(a·d),
where bar is the average over the source axis. This is a true common-posterior identity; it cancels vector means, not vector-vector products. It allows a single simultaneous SO(3) quotient of boundary directions, not four independent angular averages. The relative angle/Gram and (where retained) orientation data survive.

A minimal complete provider uses the six conditional raw jets (Z,Z_k,Z_s,Z_ks,Z_ss,Z_kss) for both sides at same k and same p; Z ratios yield A=Z_s/Z, B=Z_k/Z, C=Z_ss/Z−A², D=Z_ks/Z−AB, E=Z_kss/Z−B Z_ss/Z−2AD. Integrate combined raw jets, or export μ-normalized coupled moments in the identity above. A genuine sufficient sign gate over entire support is
    upper E_μ barE + sqrt[Var_μ(Q) Var_μ(B)]
    + (2/3) sqrt[E_μ||a||² E_μ||d||²] < 0, Q=barC+||a||²/3,
or tighter directed signed intervals for the last two terms. Neither the existing anchored right bank nor unrelated conditioned marginals can furnish these quantities. Countably many bins can be merged through raw common weights and cross moments, not through already divided per-bin responses alone.

## Hard upper bound on the existing tiny chart under the actual full posterior
Conditional on every other original physical spin, there are no pin-to-pin edges. Each original pin has eight incident primitive terms (7 L/1 R), hence independent conditional SU(2) Gibbs tilts exp(<p,H_j>)/F(||H_j||²), with ||H_j||≤8 at k=1. F(g)=∫exp(sqrt(g)u)dHaar. Its peak ratio e^r/F(r²) increases in r, because d log F(r²)/dr=E u≤1. A positive rational Bessel lower sum through degree 40 and rigorous e^8 upper Taylor yield peak density <29.82 on each pin, irrespective of the left and right fields. Mixing over all other spins preserves this conditional density bound. One chord cap of radius δ has Haar probability ≤2δ³/(3π)<2δ³/9. Thus the genuine full positive Gibbs posterior places <1.5e−30 on the four-pin radius-1/575 central chart. This is a **posterior upper** (not the earlier Haar-only lower), and even exact negative response on this whole chart cannot replace the complement moments.

## Nonzero and sign-indefinite glue on the actual marked-pin geometry
Retain the literal marked p1 neighbor x=(4,3,4,3) on L and the unique right neighbor y=(5,3,3,3) on R. They are distinct active native even fields. Freeze every other adjacent field to its admissible +e0 value for this one-pin conditional control. The marked x may be εe0 and y may independently be ρe0; both ± are actual allowed spin values. All eight incidence signs are +; the unique phase is ±s on x and never on y. Integrating only p1 gives F(k²g(s)), g=(6+ρ)²+1+2ε(6+ρ)cos s. In the separate-left control, replace 6+ρ by 6 and integrate the same p1. Other original factors independent of p1 are not part of this local derivative comparison. The exact mixed derivative at k=1 equals
    −4 ε b [R(g0)+g0 R'(g0)], b=6+ρ, R=F'/F, g0=(b+ε)².
The exact rational checker bounds F,F',F'' by positive series plus geometric tail. At ε=+1:
  • ρ=+1: joint pin response ≈−0.8681263573, separate L ≈−0.8478607463; glue correction in (−.020266,−.020265).
  • ρ=−1: joint pin response ≈−0.8200345406, same L control; glue correction in (.027826,.027827).
At ε=−1 the joint pin response itself switches positive and the glue correction still has opposite signs for ρ=±1. These are native, continuous single-pin conditional controls, not proof of either full168 sign. They directly refute a universal sign on the local gluing correction and the claim that a phase-zero right edge cannot change the source-sensitive full response.

Replay from /tmp/c16-six.pPUqrn: python3 if90-fullglue/check.py. Exact source custody and all signs reproduced locally. No sampling, GPU or publish.
