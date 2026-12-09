# RG: bounded local log moment on a deterministic thermal-width layer

This is an analytic reference-class estimate, not a physical typicality or score claim. Use a genuine two-direction layer repeated in the two free directions, with original transverse AP spin structure and m = a/N, a>0 fixed. The two-dimensional formal overlap fiber D_A uses the same uniformly gapped Wilson sign. Assume the in-plane links are uniformly O(delta) from a flat toron in a common gauge; arbitrary aperiodic and noncommuting deviations are allowed.

## Local spectral projection

Write F for the flat two-dimensional overlap, E = D_A-F. The native finite-range Wilson kernels differ by O(delta) in row-sum norm. Their common uniform sign gap implies

    ||E||_{infty->infty} <= C delta.

For this step write the polar factor as X times the inverse square root of X*X. Uniformly gapped finite-range positive operators have exponentially decaying resolvent kernels at negative real spectral argument: conjugation by a small exponential distance weight changes the finite-range operator by less than half the gap. The weighted inverse bound is O((g²+v)^(-1)) at argument -v. Use the resolvent identity with X_A*X_A-X_F*X_F and integrate the integrable weight v^(-1/2). Summing exponential kernels gives the row-sum estimate with constants independent of volume.

Let P_e = 1_{|D_A|<=e}, K = ||P_e||_{2->infty}. On the flat shifted two-dimensional momentum grids let C_r be a smooth low-pass about the physical zero with scale r, and R_r the Fourier multiplier (1-C_r)F^(-1), set to zero where F vanishes. For 1/N <= r <= a fixed sufficiently small constant,

    ||C_r||_{2->infty} <= C r,     ||R_r||_{infty->infty} <= C/r.

The first follows by counting the O(N²r²) allowed momenta. For the second, decompose the high pass into smooth dyadic annuli of radius s>=r and a smooth gapped remainder. On each annulus the flat inverse symbol and kth derivatives are O(s^(-1-k)). Integration by parts in the Fourier integral gives a kernel bound C_M s (1+s|x|)^(-M) in dimension two, for M>2. Periodizing on the torus with the toron character keeps the absolute kernel sum bounded by C/s. Sum the dyadic scales. Flat toron twists only shift the momentum grid or multiply kernels by unit phases.

The exact identity u=C_r u+R_r(Fu) holds on the whole grid. On Ran P_e, GW normality gives both D_Au in Ran P_e and ||D_Au||_2<=e||u||_2. Taking the supremum over unit u in Ran P_e gives

    K <= Cr + (C/r)(e+delta)K.

Choose r=max(N^(-1),2C(e+delta)) with the coefficient C from the second term; outside the small-radius regime use K<=1 with a larger fixed constant. The local spectral count at every site and internal color-spin vector is thus

    <x,P_e x> <= C(e+delta+N^(-1))².

Compared with an L²-resolvent argument this avoids a logarithm in the local spectral count. No uniform spectral gap of D_A itself is assumed.

## Consequence for the 4D layered reference

The literal transverse Fourier reduction bounds the local inverse-square of the true massive operator by a constant times the diagonal of 1+log[(1+D_A*D_A)/(m²+N^(-2)+D_A*D_A)]. The low transverse form comparison uses the native anticommutator and polar Lipschitz dependence near zero momentum; the other Wilson corners are gapped. Applying the spectral theorem to the displayed diagonal bound (integrating the count against O(de/e) between 1/N and a fixed scale, and using the mass floor below 1/N) gives

    local logarithmic moment <= C[1+delta² log N].

In particular delta=O((log N)^(-1/2)) gives an O(1) local bound even for aperiodic noncommuting layer deformations. Consequently ||D_m^(-1) B||_HS² <= C||B||_HS² for local scalar multiplication anchors B on this reference class. This can enter compact same-exterior surgery estimates when the host meets the assumptions. It does not show that original physical row laws concentrate on such hosts or provide the signed clock or ambient pressure bound.
