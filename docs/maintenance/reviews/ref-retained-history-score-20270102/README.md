# Actual retained conditional history: joint score and full centered row comparison

Main 45ce40323324dbb3897467e97e394b13cbe824d3. This uses the original real physical/auxiliary two fitted histories, retaining exactly the ordinary levels below the special first hard-two-plus-soft prefix. The rigorous normalization donors are `n1/research/dot_native_fleets_stage_audit_marked_chain_reflected_coefficients_20270101/B1ActualFixedQNoiseKernel/B1Strict/ActualOldNativeBlockNoiseKernelNormalization432.lean` (theorems NoiseKernelDensityUnit and NoiseBlockKernelProduct), `n1/research/dot_native_ae_chain_matrix_cfc_ordinary_pair_20270101/B1ActualLiteralT0ConditionalKernel/B1Strict/ActualOldNativeLiteralT0ForwardNoiseKernelUnit432.lean` (literal original normalized kernel with fixed order, zz, Q, true `Cn` admissibility), and MixedDensity §2. Unlike a new response fit, the original raw choice/repair laws and all selectors remain identical fixed functions on the retained histories. The result improves GramDivision §2 and actual packet155 §4 on this exact law. It is not a proof of the missing all-depth fitting estimates, vacuum denominator, or a new T05 score.

## 1. Literal normalized step and the conditional score

Let β_s and β~_s be the two real incoming inverse couplings; interpolate on the straight real segment β_s(t). Fix all physical fine links at level s+1 and all original choice tags of the next ordinary step, not their outputs. Write q_b=Q_b(U,tags) with the exact actual rooted predictor, kappa the original shared noise stiffness. On the actual positive bond set (cardinality m_s=4V_s), the output u_b is distributed independently **conditional on those inputs**, with probability-Haar density
```
p_b = Z_{βκ}^{-1} exp(-β κ s(u_b q_b^{-1})),   s(v) = 1 - Tr(v)/2 ∈ [0,2].
```
The exact fixed-Q translation gives the same Z for each q_b. Tag likelihoods can have zeros and can depend on fine inputs; the original normalized tag law is fixed as a function of those inputs, without beta. Include the repair instruction/frame variables actually read later with their original normalized probability kernels. Do not change the actual conditional Q when differentiating a density on a fixed history.

Put d_s=β~_{s+1}-β_{s+1}, and define the real score of the step
```
X_s = -κ d_s Σ_b [s(u_b q_b^{-1}) - E_{βκ}s].
```
Differentiate the normalized exact product above: its derivative is the product times X_s. Under its conditional law, E X_s=0 and E X_s^2 = κ^2 d_s^2 m_s Var_{βκ}(s), using independence only at fixed exact input/choice tags. Since 0≤s≤2, Var(s)=E[(s-1)^2]-(E s-1)^2≤1. Thus the bound holds after integrating the actual tags; it also holds uniformly in the incoming links. Zero tag weights need no log or denominator; the same derivative formula is valid for the product times a fixed zero weight. Haar compactness and the finite bond and level counts justify differentiation and integration by a direct bounded integrand estimate on the closed real parameter segment. No physical gap or complex Gaussian law is used.

## 2. Full history, no independent redraws

At fixed actual level-j links and tags, form the whole retained history from j down to 0 using these normalized conditional probability kernels. The same shared draws are retained on every overlap. Its density P_t relative to fixed reference probability kernels is a product (more generally iterate the kernels; same formula follows by changing one factor). Its derivative is P_t Σ_{s<j} X_s, with the fixed tag factors included. In descending chronological order each step is centered conditional on the already generated finer history and the current actual tags, hence different scores are orthogonal in L2(P_t) by conditional integration; this remains true when q_b and the conditional tag law depend on the earlier finer links. No independence of different levels was used.

Consequently the full history L1 difference, uniformly in the common held level-j arguments, obeys
```
∫ |P_1-P_0| ≤ ∫_0^1 [E_t |Σ X_s|^2]^{1/2} dt
             ≤ κ [ Σ_{s<j} 4V_s |β~_{s+1}-β_{s+1}|^2 ]^{1/2}.       (1)
```
Here total variation distance as sup over events has an extra factor 1/2; the L1 convention (1) bounds arbitrary complex bounded test functions directly. Clip the bound by 2 if convenient. This is a probability-kernel estimate before the gauge/fermion ket pairing, not a statement of independence under the interacting gauge weight. All original measurable predictor decisions, including boundaries, remain exactly the same, with no derivative of a decision. Arbitrary bounded Borel functions on the full observed shared history are permitted.

For actual ordinary ratios L>1, V_s=V_j L^{-4(j-s)}, d_s≤ 4r_{s+1}2^{-(N-1-(s+1))} from the two fixed-point comparison with the special first interface at N-1. Therefore
```
∫ |P_1-P_0| ≤ 8 κ r_j sqrt(V_j) 2^{-(N-1-j)} /
                    sqrt(L^4-1/4).
```
Indeed sum with k=j-s≥1 is Σ L^{-4k}4^{1-k}=1/(L^4-1/4); r_{s+1}≤r_j after the original delay. Unlike a sum of one-step absolute bounds, the true full law costs sqrt(volume). This improvement is independent of field amplitudes, temperature and positivity of the physical vacuum.

## 3. Exact same-history wave and all exterior words

On each common held history the physical centered column at an ordinary step is the actual fixed map S_s times exp(z_s/2); both histories use the same repair, path, orientation, AP lift and tag functions. Thus for a row from l to j the **exact identity** is
```
B~_{l,j} = exp(1/2 Σ_{l≤s<j}(z~_s-z_s)) B_{l,j}.
```
There is no division by a column, no inverse and no difference of two Borel decisions at different draw values. Both operators satisfy ||B||≤ρ^{j-l} on the same draw by the original strict norm bound ρ<1. In particular the norm difference is bounded by ρ^{j-l} (exp(|sum differences|/2)-1), and if the real difference has sign one can equivalently use the smaller exponential bound by exchanging the two histories. Actual trajectory wave (5) makes the last exponent O(2^{-(N-1-j)}) at fixed h since W_s bounded and the sum is geometric. Same physical inverse-response or marked functions from the physical fit are evaluated on both kets; no second fit of such functions is part of this argument.

For any ordered finite list, the exterior evaluation of a row product has norm bounded by the product of its Euclidean row norms (Gram determinant). A telescoping difference of the full ordered product on the same draw costs the sum over the distinguished row, with all other rows kept in their original order. Together with (1), this controls arbitrary bounded Borel joint tagged words, every degree and parity, with the usual product of original input row norms. No independence on overlapping supports is asserted, and no comparison of pointwise restricted projectors is needed.

For physical raw-to-centered corrections with distinct original levels l,l', the actual cross contact includes the two **full** original transported columns from the same microscopic origin. Its norm is at most C_{L0} ρ^{(N-1-l)+(N-1-l')} using the original special first factor once per column and ||C^{-1}||=1 in the fixed unitary charge frame. This includes cross terms, also repeated source modes; signs remain those of the original ordered contact expansion. It is only a bound on physical raw contacts, not a rule to introduce an auxiliary overlap contact. The full-word difference in the selected actual normalized density now follows by multiplying the existing retained density comparison by (1)/(same-draw row cap) and applying its own positive physical denominator. The missing actual common fitted trajectory and positive normalized vacuum still must be supplied. 
