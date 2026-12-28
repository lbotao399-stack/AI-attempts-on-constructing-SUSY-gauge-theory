# Second actual E-mirror parallel-color block: two nonzero momenta and opposite quartic sign

Uses the literal first-Wilson-step E-mirror parallel-color block calculation in its separately reviewed note, same original primary November PDF 693327be07b624cd7c98344da10f6c6bab533fbb at commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02, same action, affine test, unit quaternion color, source t_s factors, and cover interpretation. This is not the full E mirror trace.

Change only the coarse periodic Fourier mode to p=(0,π/2,π,0) on a period divisible by four and sufficiently large. Still take the i0 and i3 Cartan source perturbations and both opposite Fourier directions eta,zeta. All configurations are invariant in directions 0,3. In the exact original frame/bond laws, the 0 and 3 frames cancel in their respective samples, and reflection of 0 and 3 combined with Cartan inversion preserves the configuration and fixes the other bond directions, forcing those predictors to identity. In contrast to the first single-axis block, the i3 perturbation now varies in direction 2 as well, so it is wrong to set its mixed noise or Wilson coefficient to zero.

For L3,J6 define the nine transverse aliases \(k_1\in\{\pi/6,5\pi/6,-\pi/2\}\), \(k_2\in\{\pi/3,\pi,-\pi/3\}\), with
\[
 D_a=2-2\cos k_a,\quad D=D_1+D_2,\quad
 Q=3\big[(1+2\cos k_1)(1+2\cos k_2)/9\big]^6.
\]
The other fine aliases vanish in the actual filter. The original quadratic transversal stiffness and prolongation are \(G=3^{-4}\sum Q^2/D,\ K=(\kappa^{-1}+G)^{-1},\ a_k=3^{-4}KQ/D\). Let \(Y_1,Y_2\) be independent actual centered one-dimensional convolutions, \(Z_a=Y_a/3\), \(V=3\sum a_k e^{i(k_1Y_1+k_2Y_2)}\). The output linear mean \(m=EV=GK\) is real. On the i0 variation the actual affine phase is epsilon b Z1, on the i3 variation it is the corresponding signed epsilon b Z2. The sign of b is irrelevant for the twice-affine coefficient. The same exact third central cumulant calculation gives
\[
 C_a=\operatorname{Cov}(Z_a²,V),\quad N_a=-\kappa(m-1) C_a .
\]
Each C is real by joint even distribution. The fine Wilson quartic contribution on its background plane is \(W_a=-\frac12\sum D_a|a_k|^2\). It has no contribution from the other varying plane since that plane has zero affine curvature. Both formulas are coefficients divided by b². The entire actual cubic exchange again vanishes by Cartan stabilizer and inversion, and the two left coordinate logarithmic derivatives commute. Thus the full mixed stationary E difference in these two directions is \(b² T\) with \(T=N_1+W_1-N_2-W_2\).

At p2=π the clover multipliers involving the axis 2 are exactly zero (cos(p2/2)=0). The only surviving E1 and E2 rows are C01 on i0 and −C13 on i3, both squared multiplier one because p1=π/2. The source Hessian lower term is still −K/2 in the original normalization b=t_s/4 because 01 has nonzero background and 13 has zero. The first-background coefficient vanishes as before. Therefore the actual parallel-color summand prior to the common inverse-volume factor is \(H=(T-K)/2\).

The attached exact Q(sqrt3) checker uses the nine aliases and independent integer convolution weights, κ=1 structural. Exact rational-square comparisons (no floating bound) give:
\[
 N_1\in(-0.0002057129,-0.0002057128),\quad
 N_2\in(-0.0011466744,-0.0011466743),
\]
\[
 W_1\in(-0.0000005729,-0.0000005728),\quad
 W_2\in(-0.0000021381,-0.0000021380),
\]
\[
 T\in(+0.0009425266,+0.0009425267),\quad
 H\in(-0.4993090536,-0.4993090535).
\]
In particular the actual stationary quartic E difference has **opposite sign** in this block to the one-axis p=(0,π/2,0,0) fixture, while the full source-weighted parallel-color summand remains negative here. This is a genuine reason not to extrapolate a one-block classical quartic sign to the full contraction. It is not evidence of cancellation at other momenta. Proof applies only to this first-step Cartan parallel-color reduced Fourier block; selected inherited action and transverse-color blocks still uncomputed. No score or physical operator matching claim.

## Independent audit
Independent 944_ward_math: narrow ACCEPT second p=(0,π/2,π,0) actual parallel block. Nine transverse aliases, both arms have covariance N_a and same-plane W_a; Nyquist p2 cosine removes axis2 clover multipliers, p1 remains unit, lower cosine −K/2 only 01. T=N1+W1−N2−W2 and H=(T−K)/2. Independent exact PASS10. Opposite quartic sign is legitimate one-block result, not extrapolable to full h_E.
