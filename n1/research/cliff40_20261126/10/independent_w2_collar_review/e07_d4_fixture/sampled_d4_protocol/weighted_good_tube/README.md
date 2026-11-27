# Field-weighted interval row norms expand the genuine local E07 tube
Same measured normalized U700050, mass −1/5184; no ensemble extrapolation. Condition on original #160 whole.json verification r≤2.999e−12, σ_min(D)≥5/7776 and midpoint_outward_sign’s outward raw mark evaluations. Source0, midpoint site D4, and gamma projection as in those packets. All new inputs are read without a solve; this checker reconstructs and verifies its four directed row average norms from original normalized dyadic clovers.

For a single physical spinor/color row, distinct Clifford bivectors form an orthogonal Hilbert-Schmidt set with squared Frobenius norm 4 each. Therefore row norm is one scalar l2 across original F coefficients times 2, not the previous sum of six worst-case plane caps. With O the actual magnetic source norm, L_B the concatenated magnetic t3 row norm, and L2,L3 the two all-plane time-transported difference curvature norms, exactly
 W_BB ≤ O L_B,      W_D4×B ≤ (3/4) O(L2+L3).
The sum reflects each J pairing on its time slab; temporal difference from two disjoint endpoint blocks has norm sqrt(2) ≤ 3/2 (including AP, which is unit-modulus). Multiplication by the native gamma0 is norm one. One rotated block and κ or source normalization are not silently substituted.

Link sup chord δ changes original D by ≤16δ, original clover by ≤8δ per plane, and transported ΔF by ≤20δ per plane. Thus O, L_B, and each L2,L3 differ by ≤28δ,408δ,1440δ respectively (from orthogonal Frobenius scaling and counts of cells/planes). The spin difference operator can change by ≤2δ. Propagate the product of nominal and perturbed bounds, using the independently verified norm of actual frozen 12-column X, rather than a worst-case inverse norm bound on X itself. Given W_U and its differential cap ΔW, |ℓ_U(X_U)−ℓ_0(X_0)| ≤ W_U [16δ||X_0||_F/(γ−16δ)] + ΔW||X_0||_F. This yields the certified tube radius in the receipt; the 2× radius failure only says a lower envelope ceases to prove positivity, not that a true sign flips. Pf orientation preserved on the tube by positive accretive gap; no new signed sampling.

This increase does not give a reasonably sized probability region. On SU(2)=S³, chord ball δ≤1 has angular radius ≤2δ and normalized Haar mass ≤3δ³ by the sine-squared radial density. The unchanged product of 5184 links yields Haar mass ≤(3δ³)^5184. At δ=2^-29 this is ≤2^-440640. Even for the unweighted Wilson gauge target at beta=8, S∈[0,12V], so its probability is ≤e^(124416) 2^-440640 <2^-191808 (e<4). This cap is NOT an upper or lower bound under the Pfaffian or joint mark envelope, and says nothing of adverse moments there. Large useful good regions require conditions stratified by support/local normal directions instead of an all-link uniform neighborhood; the available one field cannot certify such weighted mass.

Reproduce with Python 3.10+/NumPy/SciPy, no solver:
    python -B -W error check.py --native-dir PATH/untouched_upstream_53_sources \
      --field PATH/start-700050.npy --anchors PATH/anchors.npz \
      --midpoint PATH/midpoint_low_channel/receipt.json

