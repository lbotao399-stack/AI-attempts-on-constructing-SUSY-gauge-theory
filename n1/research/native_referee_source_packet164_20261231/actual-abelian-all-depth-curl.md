# Actual chronological weak commuting predictor: exact curl remainder and uniform metric, December 31

Restricted real-group extension of actual original one-step source, not generic physical SU(2). Fix one plateau odd L≥3 and fixed J. Assume every actual history field in the considered trajectory takes values in one common maximal torus after gauge, each complete predictor patch is good, actual fine/coarse plaquette angles bounded by a common small η, and at initial level the torus links admit a real one-cochain lift A with dA=F the actual principal fine plaquette angle (e.g. zero magnetic flux, an explicit lift suffices). If including physical auxiliary noise, assume the actual noise links likewise in this torus with a small real phase ω. No claim this restriction has positive physical probability or captures generic SU(2) low modes. Use normalized generator T so angle norm matches original chord germ. Constants depend on fixed L,J.

## 1. Literal actual local analytic nonlinear link correction

Primary November 6ca21d9 §§7.1,8.7.2: original good minimizing frames and minimizing bond are unique analytic, gauge covariant, with derivative Q_r=Q_1+d'ψ. Original positive convolution/straight line Q_1 and area Q_2 obey d'Q_r=Q_2 d. For torus-valued input, conjugation by that torus fixes inputs and objectives; uniqueness implies minimizing frames and bond in same torus. In each bond's complete contractible patch choose a real axial gauge of A (add exact real dθ), using true lift dA=F. As in B1 one-step note, all small-gauge link angles have max ≤C_L η and total absolute sum ≤C_L sum_{p in patch}|F_p|. This does not require global small potential.

For these small local real link coordinates, actual predictor output q_b(A) is its real small phase. Commutativity means A→−A replaces every path phase by its negative; objective s is even and uniqueness sends each rooted frame and chord mean to its inverse. Thus q_b(−A)=−q_b(A). With exact derivative Q_r, vanishing quadratic Taylor term and bounded third derivatives on fixed compact smaller chart, R_b(A)=q_b(A)−(Q_r A)_b satisfies
|R_b(A)| ≤ C_{L,J} max_e|A_e|² sum_e|A_e|
             ≤ C_{L,J} η² sum_{p in patch(b)} |F_p|.

The actual R_b is independent of the chosen small local real gauge. Both actual predictor and Q_r transform by the endpoint root difference under A→A+dθ (literal original covariance and its linearization, torus abelian). Between two small local gauges this endpoint phase difference is small by telescoping along fixed connecting line, hence the principal small q phases agree with the real difference, not just modulo period. Their subtraction is invariant. Therefore the separately computed bond R's assemble a genuine real coarse one-cochain, although no global small gauge exists. Root/phase normalization at A=0 fixes the branch. No arbitrary noncommuting q-local axes are being identified.

## 2. Exact coarse lifted curvature recurrence

Define coarse real link lift A'=Q_r A+R (and +ω for actual torus noise). By the just-proved gauge invariance of R, exponentiating gives exactly actual minimizing predictor links (or actual noisy links), including reversed inverse. Curl equals
F'=Q_2 F+d'(R+ω).
Indeed d'Q_r=Q_2d exactly, and Abelian plaquette phases add. This real curl is the actual principal coarse plaquette angle if the small uniform η and noise cap ensure |Q_2F+d'R+d'ω| below half period (fixed L,J; enough to impose small η,ω). The resulting A' is a real lift at the next level. Thus no global magnetic flux or hidden period aliases enter this restricted chronology.

Fixed-size actual bond patches have finite row and column incidence, so summing squared R gives ||R||₂≤C_{L,J}η²||F||₂ by Schur. This is an exact curl error on original actual nonlinear minimizer, not scalar replacement of curvature norms.

## 3. All-depth uniform metric without harmonic η loss

Index levels j coarse, N fine; common L,J. On actual restricted good trajectory write F_s=Q_{2,s}F_{s+1}+d_s(R_s+ω_s), with ||R_s||≤Cη²||F_{s+1}||. Exact linear cochain Q2 d=d Q1 gives after telescoping
F_j=Q_{2,j,N}F_N+d_j Σ_{s=j}^{N−1} Q_{1,j,s}(R_s+ω_s).
Original flat norms ||Q2||≤1, ||Q1_{j,s}||≤L^{-(s−j)}, ||d_j||₂≤4. Hence with X=max_{j≤s≤N}||F_s||,
X≤||F_N||+4 Cη²/(1−L^{-1}) X
      +4/(1−L^{-2})^{1/2}(Σ_{s=j}^{N−1}||ω_s||²)^{1/2}.
Choose fixed η so θ=4Cη²/(1−L^{-1})<1. Taking Cauchy for combined initial and noise term yields
||F_j||² ≤ (1−θ)^{-2}(1+18/κ) [||F_N||²+κΣ||ω_s||²]
for L≥3 and any κ>0. For no noise, norm factor (1−θ)^{-2} arbitrarily near 1 uniformly in depth. In particular even unsummable individual η_s² do not multiply because exact assembled curl has geometric Q1 damping. No all-depth global slow gauge assumption other than common Abelian torus and real lift.

## 4. Non-Abelian limitation

For generic SU(2), A→−A does not invert products in their original order, and actual q-local gauge choices cannot be assembled into a globally linear Q_r plus gauge-invariant oneform by the above Abelian argument. Coarse curvature has genuine commutator contributions, and invariant inner product only kills ⟨mean,[mean,δ]⟩ for same transported orientation; mixed orientation cubic invariants need not vanish. Thus this is not the missing physical near-sharp packet MGF, generic nonlinearity contraction or proof of U08/U09. Even the restricted Abelian trajectory does not assert actual conditional noise measure stays in that torus. It establishes a concrete geometric mechanism (curl error damped like noise) to seek in general covariant source, avoiding unproved multiplicative eta summability. Parent independently notified.