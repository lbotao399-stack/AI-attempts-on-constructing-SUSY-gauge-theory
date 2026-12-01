# N=42: a quantitative noncentral flat obstruction and a local normal gap

**Inputs.** Exact fundamental Wilson plaquette action and original T_i=−i sigma_i/2 units from [PR158 normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md#L26-L35); regular-flat covariant Fourier representation from [PR81 rooted cone §2, head 43e9be57](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_thermal_mass_root/README.md#L27-L57); sixteen actual rooted central saturations with radius R_c=10^(-11) from [the companion rooted Haar chart](ward_rooted_haar_density.md). None of the following signs is an interacting Ward endpoint or a fixed-output evaluation.

## Noncentral flat field lies outside all sixteen charts

At the original periodic N=42, let a=1/(100N)=1/4200, take U^*_1(x)=exp(a T_3) at every link in the first **spatial** direction, and the identity in the other three directions. The plaquettes commute and all equal identity, and the direction-1 cycle holonomy is H*=exp(T_3/100). The action is exactly zero. In fundamental operator norm,

$$
 \|H^*-I\| = 2\sin(1/400)>1/400,\qquad
 \|H^*+I\| \ge 2-1/200.
$$

The lower sine bound uses 2 sin(|angle|/4)≥|angle|/pi and pi<4; the second uses the triangle inequality and ||H*−I||≤1/200. All links in a central chart are, in a gauge representative, a fixed central sign times exp of a generator of norm at most R_c. Its corresponding cycle is within N R_c/2 of the assigned central sign. This distance to a central sign is invariant under conjugation. Thus U* is outside every such gauge-saturated chart, with an explicit holonomy reserve.

Consequently the minimum of S_W on the complement is zero, not a strictly positive Wilson gap. This objection is not just a measure-zero flat configuration; the next stated product box has nonzero measure and controlled nonnegative action and sign.

## Explicit polynomial contribution from one omitted positive-sign region

Fix any 0<g≤a/48 and for each of the 4V links take

$$
 U_e=\exp(v_e)U_e^*,\qquad |v_e|\le\rho_g=g/(2N^2).
$$

Then Σ_e |v_e|²≤g². The spatial cycle holonomy changes by at most Nρ_g/2≤Ng/2≤1/9600. Hence all these connections still lie outside the sixteen central saturations. By the exact fundamental norm identity S_W=Σ_p ||U_p−I||_F² and a product telescope about the flat reference, ||U_p−I||_F≤Σ_{e in p}|v_e|/sqrt(2). Each link belongs to six plaquettes, giving S_W≤12 Σ |v_e|²≤12g². The normalized fundamental Haar density in each generator ball is (16pi²)^(-1) sinc²(|v_e|/2)≥1/(32pi²); the link-ball Haar mass is at least ρ_g³/(24pi)>ρ_g³/96.

The full original Wilson–Majorana vacuum sign is positive throughout this box for every m in the original admitted interval. In adjoint operator norm link changes from identity are at most a+ρ_g≤a+g, so the original Wilson eight-hop perturbation norm is at most 8(a+g)<1/42. The central antiperiodic thermal operator has gap >1/21; along the path turning all these link factors on, the perturbation is still ≤8(a+g). Positive real orientation from the central field and no crossing give P_m(U)>0 and P_m(U)≥42^(-6V), with full dimension 12V. No assumption about the vacuum sign on the rest of the complement is made.

Therefore its **particular positive region** contributes a lower bound to the absolute signed-vacuum integral (and to the integrand restricted to this region):

$$
 \int_{\rm region} P_m(U)e^{-S_W/g^2}\,dU
 > 3^{-12}42^{-6V}
   \left(\frac{g^3}{96(2N^2)^3}\right)^{4V}.
$$

Here exp(−12)>3^(-12). The same bound without 42^(-6V) applies to the pure-gauge integral of this region. In particular the full complement's pure-gauge or absolute-vacuum contribution cannot be universally bounded by C exp(−c/g²) with c>0 as g decreases to zero: a fixed positive multiple of a power g^(12V) beats that upper bound eventually. This is a deliberately crude lower volume exponent (no quotient by gauge or tangent tube optimization). It gives no lower bound on the whole **signed** complement, where cancellations might occur.

## Actual quadratic normal gap at this noncentral flat

There is nevertheless an explicit positive action curvature in normal directions to the regular flat family. Use actual fields U_e=exp(v_e)U_e^*, and define the linearized plaquette map L on the Lie-generator link array. Covariant adjoint forward shifts at the constant commuting reference have symbols exp(i k_mu) Ad U_mu^*. In each neutral or charged Fourier character the right-trivialized plaquette linearization is exterior multiplication by the vector of those eigenvalues minus one. The map on the orthogonal complement of its kernel therefore has minimum singular value |q(k)| in that character, where |q|²=Σ_mu (2−2cos(k_mu+q_charge a delta_mu1)). The charged choices q_charge=±1 shift the spatial direction-1 momenta; a<pi/N implies their distance to zero mod 2pi is at least a. Neutral nonzero characters have a smallest nonzero component at least 2pi/N, again more than a. Hence on (ker L)^perp we have ||Lv||>(a/2)||v|| in coefficient norm, using 2 sin(a/2)>a/2. For links, the real normal dimension is 9V−3, as there are three transverse link directions on every nonzero character except the sole neutral zero character. The Frobenius norm on Lie matrices reduces the coefficient norm by sqrt(2), giving ||Lv||_F>(a/3)||v||. No incorrect neutral or gauge zero mode is given a positive gap.

To pass to the *finite actual action*, each plaquette product about U* can be expressed as a product of four exponentials of conjugated v_e generators with possible minus signs (conjugations preserve norms). For P(t) the product along t v, let l_p=Σ_{e in p}|v_e|. Its second derivative Frobenius norm is ≤l_p²/(2sqrt(2)): sum the terms of its product rule, using unitary factors and ||v_e||_op=|v_e|/2. Taylor's integral formula gives

$$
 \|U_p-I-(Lv)_p\|_F\le l_p^2/(4\sqrt2).
$$

With R=max_e|v_e|, max l_p²≤16R² and Σ_p l_p²≤24||v||². The combined remainder is at most sqrt(12)R||v||<4R||v||. Thus the **actual finite noncentral slice** with v in (ker L)^perp and R≤a/24 has

$$
 \frac{a^2}{36}\|v\|^2 \le S_W(\exp(v)U^*) \le 12\|v\|^2 .
$$

This demonstrates exactly where an annulus of regular-flat tubes can give Gaussian factors, distinct from an off-flat exponential gap. It controls one affine link-exponential normal slice at the displayed anchor, not a finite atlas or its normal-volume Jacobian. A uniform upper bound on the full omitted region still needs (i) an actual finite normal tube cover of all regular flats outside the central charts, with widths, coverage multiplicity and Jacobians, and (ii) an explicit positive plaquette minimum only on the complement of **both** those tubes and the central charts. Merely proving the pointwise gap here does not yield a constant in the full six-channel error.

Run: python3 -I -B ward_noncentral_fixture.py

The exact fixture checks holonomy, action and vacuum margins in rational constants, the normal dimension and finite Taylor reserve, and a rational quaternion plaquette normalization example. It does not evaluate the original finite-g Ward integrals. No remote or repository writes.
