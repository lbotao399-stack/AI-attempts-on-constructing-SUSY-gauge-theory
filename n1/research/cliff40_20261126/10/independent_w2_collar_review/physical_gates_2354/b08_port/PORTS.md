# A genuinely larger certified native N36 cell via source- and sink-port reachability
Original thermal AP N36, theta=0, full chi at t=12, fixed bare β_W=4 for the pinned relative target. Same genuine mixed U / proper time inversion R U and their entire relative center orbits. No new samples/GPU/Git.

## Replace volume-sized operator costs with the exact source reachability
Use the prior actual gauge tree quotient and disjoint sign-invariant cell labels, but allow chord radius δ=2^-44 on every non-tree SU(2) link. After undoing the center tree gauge, all representative links are within δ of the appropriate native pattern. The center adjoint is unchanged by any relative center signs. On every such field, Re D_W≥1/700 by the full AP gauge lower gap at the reference and ||ΔD_W||≤16δ. We use the full inverse norm 700 only as low-cost protection in a resolvent residual; it does not set the primary source sensitivity.

Stack the original sink over every spatial site before estimating. Site supports are disjoint, so its norm scales as sqrt(N³)=216, not N³. For the unchanged center, each source/sink spin-color row has only color3 and original E01/M12: γ0γ1 and γ1γ2 anticommute and are skew unitary, giving a norm sqrt(E²+M²)<11/5. T0 is smaller, and S0's extra gamma is unitary. Sink current difference has signed weights ±1/2 across the two original fine times, so the same bound applies by triangle inequality. Let B=11/5. Thus bare frozen sink/source norms are bounded by B·216 and B. General local four-leaf perturbation gives row difference bounds 48δ·216, 48δ by the same square-sum of spatial blocks. This needs no preserved color structure after perturbation.

At the center, G0 acts on these rows only in the neutral **original free AP** Wilson sector. At m=0 its Fourier singular values dominate those of the scalar temporal operator I−T†: the Wilson real term is at least its time term, and added squared sines are nonnegative. For T^N=−I,
```
(I−T†)^−1 = 1/2 Σ_{k=0}^{N−1} (T†)^k,
|| (I−T†)^−1 e_t ||_2² = N/4 .
```
A local source at spatial origin has constant Fourier-modulus over all spatial modes, so temporal Parseval gives the same bound sqrt(N)/2=3 for the full neutral spin port. The centered sink selects p_space=0; its temporal source or contracted row has the same estimate times the spatial-sum norm, with triangle for t±1. For all masses in the bracket, a relative perturbation factor at most 1/(1−|m|/(2/N)) holds mode by mode since AP temporal singular values have floor 2/N. Hence frozen port action divided by its bare reference row bound is at most 3.1. Resolvent G=G0−G E G0 or G=G0−G0 E G gives the perturbed left/right port bound 3.2, because 3.1(1+700·16δ)<3.2. This argument is for actual source/sink reachability, not an unsupported global inverse of 3.1.

In X=LGR expand around L0,R0. For L0(G−G0)R0 use −L0 G0 E G R0, controlled by both ports. The three added drift terms are δL G R0, L0 G δR, δL G δR. The actual projected spin trace costs dimension 4, yielding uniform pointwise drift
```
epsilon_port ≤ 4·216 [ 2·48δ·3.2·B + B²·3.1·3.2·16δ + 48²δ²·700 ]
             < 7.092096e−8 .
```

## Action perturbation: exploit actual even reference characters
Literal β(H,J) exponent drift Δ≤24N⁴δ≈2.2914e−6 at β_W=4. A generic total-variation error would be too large. But on the actual mixed and R center fields, all six original normalized mark functions are even in σ: the neutral propagator is unchanged, and mixed electric/magnetic trace contractions vanish by the original Clifford matrices. In particular they agree on the two uniform σ patterns. Compare the input field marks first via the port estimate above for every individual σ; only then estimate action reweighting of the **fixed reference** marks by these symmetry facts. This does not require an even mark or exact spin-flip symmetry on the perturbed input.

Every nonuniform σ on the periodic N36 cycle has at least two walls, each costing βN³ in the reference exponent. Comparing to the two uniform spins, its total normalized probability under perturbed action is ≤2^35 exp(−2βN³+2Δ). The same holds at the exact reference. Each native mark is bounded by 12; since these marks agree on the uniform states, their action-only drift is at most 24 times the sum of defect probabilities, <2^-1000 at β=4. (The same wall-based proof can be compared at any β≥4 since 2Δ≤12βN⁴δ. The pinned projective target still uses β=4.) Proper R maps the entire cell and preserves weights, so the paired positive Haar cell has actual normalized drift ≤7.092096e−8 uniformly on the entire same mass chart, below the sensitive 7.5e−8 mark tolerance. An arbitrary nonnegative mixing weight of this same selected cell cannot amplify that normalized drift; this is not a bound on the raw contribution of an arbitrary Pf-signed exterior.

## What coverage was and was not gained
Exact radius is 2^28 (=268,435,456) times earlier action-generic δ=2^-72. Same 2^37 disjoint center+R image cells and gauge quotient residual M=3V+1; exact volume is 2^37 pδ^M. Certified Haar support increases by >2^393030222. Yet it remains absolutely below 2^-660089182, because pδ<2δ³; this technique alone cannot plausibly establish whole-ensemble coverage. No assertion about normalized physical mass from a Haar bound. Doubling the new radius would yield 1.41842e−7 with these inequalities and fails the 7.5e−8 threshold. This failure is of the bound, not a physical counterexample.

Replay `python3 -W error -B check.py > ports.json`. Pins to previous actual signed array/grid results; arithmetic exact rationals. The positive diagnostic mass endpoint is not approved for the negative-only reflected chart. Ambient Haar signed exterior and physical β0 remain unpaid.
