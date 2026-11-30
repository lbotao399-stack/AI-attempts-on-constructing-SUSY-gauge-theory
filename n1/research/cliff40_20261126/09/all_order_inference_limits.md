# Limits of upgrading the fixed-order weighted hull supplier (two independent inference counterexamples)

Issue #143, independent scoped audit of fixed_order_weighted_cumulant_hull_draft.md §§1--4 and static_held_union_covariance_draft.md. No GitHub write. Neither example asserts a nondecaying actual Wilson--Majorana connected logarithm. The first is an abstract full-support smooth probability law showing the proposed mathematical implication from grouped pair covariance to all-order native-cover absolute sums fails. The second uses the actual positive coarse marginal and actual SU2 field space, but deliberately tests local smooth coefficients, NOT claimed actual output-log coefficients.

## 1. Abstract grouped pair covariance cannot imply all-order native-cover norm

Fix positive B,w,ξ, and any strictly positive fixed physical tag radius ρ. For each m≥2 and integer D≥1 choose a sufficiently large admissible periodic max-distance four-dimensional lattice with points x_i=i D e1, i=0,...,m−1, and first circumference greater than 2(m−1)D; all endpoint distances along this chain are unwrapped. Put independent normalized circle Haar variables θ_x at lattice sites, and f_i=cos θ_{x_i}, bounded by one, mean zero, second moment 1/2. Replace the independent probability by the strictly positive smooth density

    dP=(1+ε∏_{i=0}^{m−1} f_i) dP_ind,  0<ε≤q exp(−ξD)/2,

where 0<q≤1 can be arbitrarily small (e.g. the actual theorem's positive q_D as an abstract parameter). Normalization one by independent centered moments. No flags; equivalently an arbitrary independent unrelated outer V variable with no participation in this coefficient. This is not the actual fine tagged posterior.

For any two bounded observables F,G on disjoint deterministic site supports S_F,S_G, consider their subsets I,J of the special sites. If one group sees no special sites, its independent factor yields zero covariance, including the case the other group sees all m. If I∪J is proper, their joint marginal is the original independent one (integrate an omitted f), hence covariance zero. In the remaining case I,J nonempty partition all special sites, both marginals are independent, and exactly

    Cov_P(F,G)=ε E_ind[F∏_{i∈I} f_i] E_ind[G∏_{j∈J} f_j].

Hence modulus ≤ ε a_F a_G with a_F=||F||∞, a_G=||G||∞. Any nontrivial partition of the chain has consecutive special sites on opposite sides, so d(S_F,S_G)≤D. Therefore |Cov|≤(q/2) e^(−ξ d(S_F,S_G)) a_F a_G for EVERY pair of grouped bounded observables, including all products, uniformly in m,D. This is no weaker than the q_D term in (1) of the fixed-order hull theorem for q=q_D, positive derivative envelopes arbitrary and support cardinal ≥1. There is no issue about individual marginal correlation decay or using smooth observables: the example's entire density and all f_i are smooth.

Every proper nonempty mixed subset moment of the f_i is zero (under independent marginals), so their exact joint m-cumulant is the full moment ε(1/2)^m. Take a distinct even nilpotent source tag at each special site (e.g. product η_iχ_i of two distinct Grassmann generators at that site); write t_i for its bilinear-grade coefficient with t_i²=0. The exact generating expectation for this test family is

    E_P exp(∑_i t_i f_i)=1+ε 2^-m∏_i t_i,

so the finite exterior logarithm contains precisely that nonzero full coefficient. No repeated occurrence, no cancellation, no commuting-source singularity. If h and eta radii individually fixed positive, let ρ denote their actual bilinear product; any other fixed positive per-site coefficient weights work.

A connected native B-cover containing these sources must have at least k≥[(m−1)D+1]/(2B+1) balls: choose a center path through its connected B-ball union from a ball containing x_0 to one containing x_(m−1), adjacent centers at distance ≤2B+1, endpoints within B, and triangle along a simple path of ≤k−1 edges. Thus d=(m−1)D≤2B+(k−1)(2B+1). This lower bound applies to EVERY allowed connected support or bridge decomposition containing all source tag locations, not just MST hull choice. Any exact coefficientwise connected representation must allocate this one coefficient to supports containing all sources (as in actual W5 support receipt); triangle implies the total weighted rooted absolute contribution at x_0 is at least

    ρ^m 2^-m ε exp(w[(m−1)D+1]/(2B+1)).

Set ε=q exp(−ξD)/2 and FIX a finite m with w(m−1)/(2B+1)>ξ. At fixed B,ξ,w,q,ρ, let D→∞ across admissible enlarging periods; the lower bound diverges exponentially. This is a contradiction to the proposed implication from pair grouped covariance (even uniformly for all groups), bounded atom sizes, smoothness, positivity, and absence of flags to arbitrary-m true native connected-cover coefficient bound. It persists for every fixed nonzero source radius (however small), since m fixed and divergence in D. For w=0 this particular exponential divergence argument is not asserted. At fixed m with B large relative m or w small, the existing fixed-order ζ_m=ξ/(m−1)−w/(B−R_col)>0 condition is consistent and untouched. A higher-order tree/forest mixing estimate with total bridge length cost, not just strongest-cut covariance, or a genuinely stronger special structural property of the actual posterior is needed to get all-order bounds. Actual physical posterior may have that stronger property; it is not inferred from the cited pair theorem.

## 2. Actual scalar marginal rare events cannot imply all-sector sup-before-sum, even for smooth LocalOn test functions

Use actual scalar coarse marginal μ of the pinned bare tagged SU2 law in the same admitted regime as fine_curvature_chessboard.md, where μ(C all flagged)≤π_β^|C| for every finite C and small positive π_β. This is an actual probability and event bound, not a surrogate independent rare flag model. Let the coarse threshold satisfy 0<τ<2. Pick a fixed real C∞ cutoff φ:[0,2]→[0,1] with φ(s)=0 for s≤τ²/2, φ=1 near 2, smooth also on an ambient open real interval. Since actual SU2 price(P)=chord(P)^2/2, f_x(V)=φ(price(P_(12,x)(V))) is real smooth scalar gauge invariant, and nonzero implies actual flag at x (the elementary plaquette based there violates threshold). Its full support consists of actual four plaquette corners and links within radius1 of x.

For every finite nonempty native max-step connected set C use one distinct coefficient F_C(V)=∏_{x∈C} f_x(V), with support X_C=N_1(C), the complete collar. F_C is an actual smooth global LocalOn(X_C) test coefficient (not a conditional expectation/actual generated log). 0≤F_C≤1 and F_C=0 unless every x∈C flagged. For B≥1, c_B(X_C)≤|C| (one B-ball centered at each x, connected through C). If z∈X_C, root at some x∈C of distance≤1 from z (≤81 choices); rooted native connected animal count size k≤Δ^{2(k−1)} by deterministic DFS of a spanning tree of max-degree Δ≤3^4−1. Thus the exact test-family weighted μ-value norm satisfies uniformly volume

    sup_z Σ_{C:z∈X_C} exp(w c_B(X_C)) E_μ |F_C|
      ≤81 Σ_{k≥1} Δ^{2(k−1)} [π_β exp(w)]^k

finite/small at late entry whenever Δ² π_β exp(w)<1. This is precisely using the same scalar actual rarity, with no independent flags assumption.

On the other hand choose the actual dense rough SU2 coarse configuration V_1=i, V_2=j, V_3=V_4=1 (unit quaternions) at every site. Actual (1,2) plaquette equals iji^-1j^-1=−1, chord2, price2; all sites flagged, all f_x(V)=1. Hence F_C(V)=1 for every C simultaneously. Take nested line sets C_k through a fixed root with k=1,...,floor(n/2) on tori of common increasing admissible side n. Already this subfamily gives

    Σ_{C:z∈X_C} exp(w c_B(X_C)) sup_{all V}|F_C(V)| ≥ floor(n/2)

for w≥0. Uniform sup-before-sum is impossible from scalar μ rarity, even with actual local support and global smoothness of the coefficient functions. In fact replacing sum-of-suprema by sup-of-sum doesn't help in this simultaneous witness. The original scalar μ equivalence to Haar means this is not a measure-zero version issue; even near this dense V, cutoff equals one on an open neighborhood of positive μ measure (at each finite period), though extremely rare. This does NOT refute the old Regular norm on Healthy X: all these test functions vanish on Healthy(X_C), with zero derivatives there for the smooth flat cutoff, nor does it prove actual physical log coefficient failure. It demonstrates precisely why actual weighted rough bounds alone cannot deliver an unweighted all-sector forced rough norm or literal LocalOn of an actual globally conditioned coefficient. The latter needs its own constructive locality/mixing proof.

## 3. Actual finite-energy comparison gives only a weak converse for already local smooth functions

The actual same tagged probability implies finite-energy coarse marginal comparison without any frame differentiability. For coarse V,V' differing only on k specified positive bonds, every noise ratio at fixed U and complete tag t lies in [exp(−2βpk),exp(2βpk)], as price∈[0,2]. Integrating the same positive body and likelihood preserves this two-sided ratio for Z(V)/Z(V'). Therefore the actual conditional marginal density of these k V links given the others, relative to the product probability Haar on them, is at least exp(−2βpk). This is exact for all sectors.

If a coefficient f is ALREADY a genuine continuous LocalOn function of those k link coordinates, and M-Lipschitz in their maximum chord distance, choose a maximizer with A=||f||∞>0 and δ=min(1,A/(2M)) (M=0 trivial). On the k-fold chord ball of radius δ, |f|≥A/2. Normalized SU2 Haar ball has mass≥δ³/24 for δ≤1 (standard angle density, as in actual quartic Fisher entropy proof), giving the exact weak upper-to-lower comparison

    E_μ |f| ≥ (A/2) exp(−2βpk) (δ³/24)^k.

If A/(2M)≤1 this can be solved as A≤[2 exp(2βpk) 24^k(2M)^(3k) E_μ|f|]^(1/(3k+1)). Thus even the physical finite-energy converse loses the support-dimensional root and exp(2βpk), and cannot preserve the native cover rate or rare-factor smallness in general. The preceding cutoff test family is explicit failure of a uniform linear conversion. This estimate presupposes LocalOn; it cannot establish it for an actual globally conditioned κ(V). Sequentially replacing all exterior links using the same finite-energy comparison accumulates exp(2βp times the number replaced), not a uniform quasi-local Möbius truncation. A stronger pointwise local mixing or higher-order response estimate could repair that, but is not supplied by weighted pair covariance alone. No specific actual conditional coefficient is proved nonlocal here.

## 4. Verification

AllOrderInferenceLimits.lean formalizes native-cover scalar capacity, cover lower bound, parity weight exponent lower, event indicator pointwise control, parity covariance algebra and simultaneous finite witness sum; actual smooth density/group moment and torus center-path proof are written in this note. Exact rational finite controls verify proper parity marginals, all disjoint grouped product moment covariances, full nilpotent cumulant, fixed m increasing D native denominator, and dense quaternion flag value plus rooted expectation/sup distinction. No new G, score, criterion, or physical closure.

## 5. Reproducibility and independent scope review

Human operator Renko6626; author OpenAI ChatGPT Dot independent counterexample agent; independently reviewed by distinct Dot fresh_scope_audit agent. Input science head `c0cfdc706f6c63d7f0b927bc2f1edf7c1daba9e9`; unchanged Wilson–Majorana C15, Issue #143. Reviewer confirmed both inference examples at their exact scope, including native cover geometry, actual incident-face flag, simultaneous open dense-rough witness and no Healthy-only or actual generated-log counterexample. This is AI review, not human refereeing. The discrete ±1 exact parity verifier is an algebra fixture (variance 1), not circle quadrature (variance 1/2 in the analytic example). The finite-energy comparison follows directly by the bounded noise ratio; the Haar ball constant is a conservative lower bound. Root replay: `python3 -I -B cliff40-09/verify_all_order_inference_limits.py` exit 0: 8828/7/960/5, SU2 commutator and 4 rarity/sup controls. `lake env lean ../../cliff40-09/AllOrderInferenceLimits.lean` from the installed Lean 4.36.0/Mathlib audit project exit 0, six declarations, each axioms `[propext, Classical.choice, Quot.sound]`; no sorryAx. Neither entire analytic counterexample is encoded in Lean.
