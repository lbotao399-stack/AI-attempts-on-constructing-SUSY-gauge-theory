# B02: positive-mass persistence of the flat-deep native RP obstruction

This extends the flat-deep, both-cut construction in [the massless pressure note](b02_massless_native_seam_pressure_1900.md). It is a finite-cutoff obstruction for that sequence of native measures, not a continuum or typical-field claim. Keep the identical noncommuting cut boundary arrays B, pulse shapes and AP spin structure, fundamental Wilson and smooth positive-type collar, and the exact overlap Majorana Pfaffian. Use the physical mass normalization D_m=mI+(1-m)D. Neither the phase of the Pfaffian nor the measure is replaced by a low-mode model.

## Uniform free two-ended bound at positive mass

Write H for the self-adjoint dilation of the massless D, so its singular-value modulus agrees with |D|, up to the fixed dilation multiplicity. Normal GW mass normalization gives |D_m|²=m²+(1-m²)|D|². For t=m/sqrt(1-m²), pinned Pf ratios are fixed powers of the corresponding |det(H+it)| ratios. The scalar factor in D_m cancels in ratios at the same mass. The fixed exponential temporal slab weight W is exactly as in the massless note.

For 0<=t<=t_0 there are uniform AP free estimates

    ||W (H_f+it)^(-1) W|| <= C,
    ||(H_f+it)^(-1) W||_HS² = ||W (H_f+it)^(-1)||_HS² <= C A,

where A=N³. Here no operator norm bound on the uncompressed inverse is asserted. The second bound follows from translation-invariant diagonal trace, weighted support O(A), and the four-dimensional sum per unit volume of 1/(|D_f|²+t²), uniformly bounded even at t=0 by AP and the single physical low corner.

For the first, Fourier transform the three spatial directions. In each small spatial momentum fiber, with y=1-cos(omega), the free denominator d(p,y)+t² has d(p,0) comparable to |p|² and derivative d_y(p,0) bounded above and below by positive constants. All are analytic in y near zero. The free inverse numerator has even terms bounded by C(|p|+t+y) and an odd temporal term g(p,y) sin(omega). The normalized AP sum of the absolute even part is O(1) by comparison to |p|²+t²+omega² at the physical corner, with the AP first frequency pi/N also cutting off the sum. The odd part differs by a uniformly bounded multiplier from a bounded matrix times sin(omega)/(mu²+1-cos(omega)), mu²=(d(p,0)+t²)/d_y(p,0). Taylor remainder divided by the denominators is bounded, including away from the corner. The exact AP coefficient of 1/(cosh(gamma)-cos(omega)) is

    [exp(-gamma j)-exp(-gamma (N-j))]/[sinh(gamma)(1+exp(-gamma N))],
    0<=j<=N,  cosh(gamma)=1+mu²,

continued anti-periodically. Multiplication by sin(omega) takes an adjacent-coefficient difference; the exponential differences cancel sinh(gamma), including across the seam and in the gamma->0 limit. Hence all time kernel entries are bounded uniformly, even across the distant cuts. At spatial fibers away from the sole physical corner the gap directly bounds the kernel. Summing the exponential weights in time now proves the two-ended operator estimate.

## Transfer on each of the four genuine Haar rows

For each pinned history H_z, write H_z-H_f=W K_z W exactly, with ||K_z|| small by the weighted endpoint sign-resolvent estimate of the massless note. K_z does not depend on t. Choose B and both pulse amplitudes once to make ||K_z W(H_f+it)^(-1)W||<=1/2 uniformly. Woodbury gives the same bounded two-ended inverse for each pinned history. By the determinant lemma, for C_t=W(H_f+it)^(-1)W,

    |d/dt log |det(I+K_z C_t)|| <= C ||K_z|| ||W(H_f+it)^(-2)W||_1
                                     <= C A ||K_z||.

The last step is the product of two free Hilbert-Schmidt bounds. Thus the center-pinned four-entry log cross contrast drifts by at most C A t, not a volume-order error. If the verified massless anchor is at most -cA for all sufficiently large N in this sequence, choose fixed m_0>0 so that C t(m_0)<c/2.

For arbitrary allowed genuine seams V, the exact endpoint resolvent gives H_V-H_z=W K_{Vz} W with ||K_{Vz}||_1<=C sum_x d_x and ||K_{Vz}||<=C max_x d_x, d_x the distance to ±I. Uniform boundedness of the pinned two-ended inverse is all that the massless pressure comparison uses from the Pfaffian: determinant lemma gives the global upper p_m(V)/p_m(z)<=exp(C sum_x d_x), and on the all-good seam set the convergent log series gives the lower exp(-C sum_x d_x). No inverse of a rough actual H_V is needed. The auxiliary crossing measure is independent of m. Its Gaussian bad-set comparison and Wilson concentration in the massless note thus give the same o(A) error in each row uniformly for 0<=m<=m_0, at beta=4log N. The shared crossing partition cancels in the four-entry contrast, so the genuine contrast remains negative uniformly after shrinking m_0 if needed. This includes m=c_phys/N for every fixed positive c_phys and all large N. Continuous kernels give real gauge-half bump test functions at each finite N as in the original witness construction.

The only input anchor is the already scoped massless fixed-pulse, flat-deep four-row sign and its original pressure calculation. This argument neither asserts a positivity theorem nor supplies asymptotics of the corresponding bump overlaps after a continuum normalization. No change to the assessment.
