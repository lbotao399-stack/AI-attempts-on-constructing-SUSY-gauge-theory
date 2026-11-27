# Original B08: a complete-current overlap test on threshold-scaled mass
Pinned #166 head 441e3e58991506885146b25f1708432528c0c093. Use the original signed compact Wilson/Majorana normalized thermal law, AP/P, full clover χ, original electric χ^E, t=N/3, and original determinant D=c1τ2−c2τ1 formed after independent full integrals. Set A_loc=146279772979200, u=4/(A_loc β), b=m+u, x=Nb. The near-threshold question is a compact positive x interval independent of N at β=4 log N/K0 (one allowed fixed K0), not an ordered weak-coupling limit or replaced output observable.

## A directed lower-bound condition from complete original traces
Let h=N/2−t, c2>0, W=c1∂_0^c c1−c2∂_0^c c2>0 be the full-current nonnegative Wronskian in full_electric_wronskian_control.md. Write `L_F=[T²,T_χ]`, `L_E=[T²,T_χE]` for the full four-spin original kernels, and define
  R_{UV}= Re Tr_phys[T^(N−t−4) L_U† T^(t−4) L_V]/(N³ Z_N).
This is a true Gram matrix positive semidefinite on the spaces from the pinned theorem; all state weights, AP thermal folds and temporal clover leaves are retained. To calculate the mixed entry, equivalently polarize R_{F+E,F+E}−R_{F−E,F−E}; terms use the same original Z and physical source order. Apply Eq.(7)–(11) of full_electric_wronskian_control.md to the second current column E−λF, which retains the coherent adjoint and source linearity. With E replaced by F the contraction is exactly W. Consequently
  |D−λW|² ≤ h c2 W (R_EE−2λR_FE+λ²R_FF).
No reversal of the prior inequality without the residual proof is used. Set a=h c2 R_FF/W≥1 (replace E by F), b_cross=h c2 R_FE/W, c=h c2 R_EE/W. Existence of a λ>0 certified by this residual test is equivalent for a>1 to b_cross>0 and b_cross²>(a−1)c. Equivalently the positive normalized F/E overlap must exceed sqrt(1−1/a), not just be positive. If a=1 and b_cross>0 any λ>c/(2 b_cross) works. Negative directed analog replaces E by −E.

For a compact actual tuning interval, use verified W≥W0>0, a≤a_U, b_cross≥b_L>0, c≤c_U, all on the SAME witnesses and normalizations. Pick one λ>0 per chart and bound Q_U=a_Uλ²−2b_Lλ+c_U. When 0≤Q_U<λ², the exact rational margin is D≥W0(λ²−Q_U)/(2λ)>0; λ=b_L/(a_U−1) is a simple sufficient choice for a_U>1. This is quantitatively useful only if the actual full signed traces provide strict angular budget and a W lower scale. Neither positive D on a fixed field nor strict W alone does so. Exact arithmetic control a=2, b_cross=3/2, c=2 and W0=1 gives lower 1/12; equality, insufficient correlation and unknown W reject. These are mathematical fixture values, not source measurements.

## What threshold scaling changes, and what it does not
At b=x/N in the true same-coupling law, compact_ward_root.md Eq.(9) yields |D|≤72 C² N² e^(−x/10)/x² (eventually, fixed x>0). The exponential attenuation stops growing with N; thus at this threshold that upper estimate no longer precludes actual algebraic determinant visibility. It still supplies no positive W, overlap, D margin or domain membership, and loses the favorable-set accretivity for x≤0. The signed cap and current holomorphy still apply there where otherwise allowed; use an independent proof for the trace margins.

The accepted physical local mass disk at fixed β has radius (1+m)/(768N^4). In x coordinates the radius is (1+m)/(768N^3), not positive cutoff-uniform size. If β also varies, exact conservative chart geometry for |δβ|≤rβ<β0 is
  |δx|/N + 4 rβ/[A_loc β0(β0−rβ)] < (1+m0)/(768 N^4).
This controls domain overlap only after actual chart placement has been established from the chosen tuning witness. Normalized analyticity alone does not provide those W or overlap bounds, or certify an entire O(1) x window. In particular one numerical anchor at one period cannot cover all required cutoffs. Missing data are uniform source-specific lower W and directional Gram bounds at physically admissible same K0 or fixed-output charts, not more vacuum constants. B08.2.2 remains open; #150 root/trajectory not asserted. No sample, Git write or score.

Replay python3 -B -W error threshold_anchor.py; exact rational controls and source SHA, no actual trace fabricated.

Replay with the upstream exact full_electric_wronskian_control.md supplied as the first argument, SHA-256 d2675396204dd1fd382b820fc09691776aa7c02344f1dd0ff1622749f9e3c56b.
