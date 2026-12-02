# Local signed errors paired with actual same-history marks

Let K_i be positive normalized conditional kernels on histories, and K'_i=(1+h_i)K_i normalized signed kernels with E_i h_i=0. Assume all signed products below are integrable. Let ν'_(i-1) be the actual signed prefix marginal, and C_i=H_i−λᵀ F_i the actual held-out mark minus the same prescribed calibration combination at each depth. Initial and final expectations differ by the exact sum

    Σ_i ∫ { (E_i C_i − C_(i−1)) + E_i[h_i (C_i−E_i C_i)] } dν'_(i−1).

Proof: expand the next expectation with K'_i, subtract the preceding expectation, use E_i h_i=0, and telescope. The first term is the actual mark-transport mismatch, not zero unless the selected actual marks satisfy the reference backward tower. If h_i=a_i−E_i a_i and a_i vanishes off E, the second term is bounded conditionally by

    ||a_i||_(2|prefix) sqrt(E_i[1_E |C_i−E_i C_i|²]).

Apply the integrated bound with |ν'_(i−1)|, not the unperturbed prefix or a signed cancellation. Both common-history calibration and mark-localization budgets are retained.

A positive one-step counterexample already shows why ordinary small L¹ error or rare-set probability is insufficient. For μ(A)=p let C=h=(1_A−p)/√p. Then 1+h≥0, E h=0 and ||h||₁=2√p(1−p), but E hC=1−p. Calibration marks independent of A are exactly unchanged. This is a conditional transfer criterion only; no native Wilson marked innovations or Ward margin are certified.

Before dividing by the partition one can use unnormalized signed kernels A_i=(1+a_i)K_i with unnormalized actual prefixes. The identity then has the extra scalar term (E_i a_i)(E_i C_i), as well as the centered innovation term. A bounded counterexample to relative control: independent fair signs x,y and an independent event A of probability p; take weights w=y+p² and w'=w+p x1_A. Both partitions are p², absolute L² weight error is p^(3/2), but the normalized x reader moves from 0 to 1. Independent calibration readers still agree. A branch-dependent fit also needs conditional reader identities: with r=1+εxy and F=x, the global fit E[(r−1)F]=0 does not imply E[(r−1)yF]=0 (it equals ε).
