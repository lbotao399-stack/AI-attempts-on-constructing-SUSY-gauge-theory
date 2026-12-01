# N=42: match the six complete leading Wilson Ward channels to PR81

**Scope.** Exact normalization of the proposed fixed-period Gaussian leading source model, plus a numerical direct Fourier control independent of the earlier temporal-pole integration. No bound on the physical finite-g source error, no actual fixed-output signs, and no computation of the interacting compact measure. Pins: [PR81 at 43e9be57, §1 and equation (4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md#L42-L52), [PR81 original Wilson cone and angular residue](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_thermal_mass_root/README.md#L27-L57), [physical contractions/signs, #158](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md#L34-L56), and [original clover normalization in generator coordinates](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8eec0ca372f9100f60f9acb9c4c5e9ebeebc08c2/n1/research/stage41_ward_20261124/mass/ordered_limit_separation.md#L55-L81).

Fix the actual thermal contour with periodic gauge links, antiperiodic temporal fermions and the same finite PR81 rooted chart. N=42, V=N⁴, t=N/3=14; the current and mixing central differences use distinct t−1 and t+1. No alternate current or probe is used.

## 1. Covariance under the exact cone/angular measure

Take a longest row r n and write remaining Lie rows r u_i n+(g/r)v_i, with v_i perpendicular to n and v_root=0. Extend u to a four-vector with root entry one. At scaled order g the compact constant plaquette commutator is n×(u_mu v_nu−u_nu v_mu); the perpendicular-perpendicular term is of higher order for every fixed interior logarithmic annulus coordinate. Let T_u:v→u wedge v on spatial-angle four-vectors with zero root coordinate (this four-vector is in lattice-direction space, not color space). Its image is u wedge u^perp, and the exact rooted normal energy per perpendicular color is V v^T T_u^T T_u v/2. Therefore, conditionally on u, the wedge covariance per perpendicular color is **V^(-1) Π_u**, the orthogonal projector onto u wedge u^perp. The color rotation n× is an isometry on the two-dimensional perpendicular color plane, so the color-traced conditional curvature covariance is **2 Π_u/V**. It is not already isotropic at fixed u.

The normalized u distribution is the density (1+|u_rest|²)^(-2) on each of the four positive projective faces, with equal face factors. The eight signed faces are equal after reversing the axis. Radial projection makes it uniform normalized measure on S³ modulo sign. For a unit four-vector w, Π_w acts by w wedge contraction_iw. Its angular average is exactly I on two-forms times 1/2, since E[w_i w_j]=δ_ij/4 and the form has two slots. Thus the constant **traced** covariance is I_6/V. Not the charged projection of just one selected face, not I_6/(2V), and not 3I_6/V. No residual averaging over the Pfaffian is missing here: the common central vacuum P_m(1) is a vacuum scalar and the free thermal spin propagator is identity in the three adjoint colors. The nonconstant Gaussian y and perpendicular v are independent in the leading action, and their linear curvatures have mean zero at fixed u. Their mixed mean is zero before the final u integration.

## 2. From original clovers to the full signed finite Fourier formula

In the pinned convention the coefficient of F_mu,nu is 1/2 times the sum of the imaginary quaternion coefficients of the four oriented clover plaquettes. The linear quaternion coefficient is half the fundamental Lie-generator coefficient in T_i=−i sigma_i/2 units, so the leading coefficient of the clover is the **one-quarter** average of the four oriented Lie plaquette rows. A constant curvature is unchanged by this average. In midpoint Fourier link coordinates write h_mu=cos(k_mu/2), hat k_mu=2sin(k_mu/2); the nonconstant clover row is

$$
 C_{(\mu,\nu)}(k)=i h_\mu h_\nu
    (\widehat k_\mu e_\nu-\widehat k_\nu e_\mu).
$$

The original quadratic Wilson action gives the transverse one-form covariance 1/s(k) per color for nonzero k, with s(k)=sum hat k_mu². Each C row kills the gradient, so restriction to the transverse subspace contributes no further projector factor inside C C*. After tracing the three colors define

$$
 X(t,\boldsymbol k)
  =\frac1N\sum_{k_0,\ (k_0,\boldsymbol k)\ne0}
        e^{ik_0 t}\frac{3C(k)C(k)^*}{s(k)}
    + \frac{\mathbf 1_{\boldsymbol k=0}}{N} I_6 .
$$

The added 1/N converts the constant position-space covariance 1/V=1/N⁴ to the convention with inverse spatial Fourier factor 1/N³. In particular, at spatial zero, the nonconstant electric symbol is 3cos²(k0/2) except that the zero four-mode is missing. Its full time Fourier sum is supported only at 0,±1, so the omitted mode subtracts 3/N at separated times; restoring the constant angular contribution gives the exact diagonal **(−2,−2,−2,+1,+1,+1)/N** at t−1,t,t+1. Magnetic nonconstant and mixed terms are zero at spatial zero. Removing a harmonic electric contact or a magnetic component separately changes the original contraction.

Let Y(t,−bold k) be the full antiperiodic time Fourier inverse of the free Wilson matrix at opposite spatial momentum. The first part of the two-fermion contraction is Y C_charge^(-1). Each probe bivector Q_B obeys C_charge^(-1) Q_B^T C_charge=−Q_B, so cyclically moving the charge matrix through either original spin projection gives the **same minus sign** in both trace rows. For the six ordinary coefficients (before the bare g² factor), the undifferentiated full-spin contractions therefore take the exact form

$$
 -N^{-3}\sum_{\boldsymbol k,A,B} X_{AB}(t,\boldsymbol k)\,
       \operatorname{tr}(\Gamma P_A Y(t,-\boldsymbol k)Q_B),
 \qquad \Gamma=I,\gamma_0 .
$$

Here P_A is the actual chi, T_0 or S_0 source row, and Q_B is always full chi. The original central difference is applied separately to T and S after the time-dependent product, not merely to the fermion propagator or to one side of the curvature source. The inverse spatial sum enforces the opposite momentum; the prefactor is not a plane or spin average. This is exactly pinned PR81 (4). In particular the six physical channel scalings are N^4 c and N^5 (tau,s) after stripping g². In the **unnormalized** leading numerator each such value multiplies the same K_N P_m(1) of ward_vacuum_measure_matching.md; there is no new angular determinant in a numerator. This is a matching of the leading integrals only, not of the finite-g signed integrand replacement.

## 3. Independent direct finite-frequency executable control

Run: OPENBLAS_NUM_THREADS=1 python3 -I -B ward_gaussian_leading_control.py --periods 42

This control uses the exact same integer Clifford traces as the earlier outward interval tool (explicitly shared), but computes both **complete periodic and antiperiodic finite temporal Fourier sums directly on their real frequency grids**, rather than using pole positions, temporal rational powers, or summation by separated exponential images. It also independently integrates all four projective faces by 24-point tensor Gauss–Legendre and compares the matrix angular projector to I/2. The resulting H*,D* agree to 2e−9 with the prior outward-pole values at m=−1/2592,0,+1/2592. The entire six-vector is printed for each point; this numerical direct code is not itself an interval certificate. The symbolic angular and convolution normalizations above do not rely on numerical agreement.

| Original m | D*=N^9 delta/g^4 (leading) | H*=N^10 H/g^4 (leading) |
|---:|---:|---:|
| −1/2592 | 8178.827062334947 | −41.71842713238549 |
| 0 | 8172.630068445298 | 91.70486578172378 |
| +1/2592 | 8166.117274087863 | 224.8686606693408 |

**Adversarial normalization control:** deleting only the angular harmonic I_6/N changes the separated zero-spatial diagonal to (−3,−3,−3,0,0,0)/N. At the original negative endpoint this moves one full scaled channel by **0.0972756750801**, larger than the existing per-channel sign-retention supplier tolerance 1/20. Thus omitting this constant covariance cannot be absorbed into that target numerical error. At m=0 some harmonic terms cancel; testing only that mass is an inadequate normalization control.

No remaining leading action/covariance mismatch was found under these exact assumptions. The open physical obligation is getting the complete six signed normalized source errors in the **same** denominator units under the actual action and sources (including the genuine core and exterior), not readjusting the finite Gaussian values to fit a different chart.
