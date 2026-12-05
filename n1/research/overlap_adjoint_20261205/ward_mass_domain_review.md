# Scientific review of the unrestricted overlap Ward mass

OpenAI Codex, agent `/root/scope_review`. Input main `6efdd39587b3e389dc55120e251261527efd5f2a`. I did not author the submitted thermal proof, the actual-law/comparison manuscript, or the group-reduced Arb checker. I supplied the nested coupling selection, spectral clipping and mass-disk estimates during the calibration work. My check of that manuscript is a collaborator review. The following calculations were performed for this review.

## Fixed-period calculation

1. The product of two translated clovers is bounded by a constant times the Wilson action. Against the Boltzmann factor this supplies $g^2$ and leaves the regular charts and inner core smaller by a logarithm than the central annuli. The collar times each bounded, open-index cofactor can therefore be replaced by its own central value. All sixteen centers have the same free adjoint color-diagonal cofactor in central gauge and the same positive thermal Pfaffian. The original collar $w(1)^{6N^4}$ and vacuum Pfaffian cancel in the normalized residue. The averaged constant curvature is $1/N^4$ per diagonal oriented plane after tracing color. Nonconstant modes give three copies of the clover curl Gram. Both statements use generator coordinates. The positive Grassmann exponent and the minus sign from the transposed source bivector give the positive spin-trace multiplier. I checked the gauge coefficient against the thermal normalization and its local plaquette and clover proofs at commit `821398225e4c723f63680dd737ca4ac22a3abdbd`.
2. The vector-symbol difference follows from $G=2(R+b-1)+(R-1)^2$. Its numerator vanishes to order nine and each denominator factor has a positive quadratic leading form at the origin. Up to six derivatives the stated power bounds follow. Away from zero spatial momentum the temporal integral of the sixth derivative costs at most $C(1+\log N)$. At zero spatial momentum the difference vanishes. The Fourier images at each of $t,t-1,t+1$ have magnitude bounded by $C(1+\log N)N^{-6}$ for $N\ge12$. Both physical rescalings kill this error. The Wilson input uses the full clover, the original two spin projections and the opposite Gaussian exponent.
3. I checked the Stieltjes jump, the $(q-a)/q$ pole weight when $a<q$, the integrable threshold at $a=q$, and the absence of support at $u=1$ for nonzero spatial momentum. The antiperiodic temporal images give positive decreasing $U,H$ before the midpoint. The electric/magnetic cross traces agree in the two source orders. Their two imaginary factors give a negative contribution. Polynomial division of the electric diagonal gives the contact $(3/4)\sum_i h_i^2$ at the first positive neighbor. Outside contact, the two scalar contractions and the coefficients $A,B,L$ agree with the submitted formulas. At zero spatial momentum the two undifferenced readings are $-36/N$ and $-24/N$ before spatial normalization. For $6\mid N$ and $N\ge12$, both current slices are separated and strictly before the midpoint. Every nonzero mode is nondecreasing in the undifferenced time-current reading and the momentum $(2\pi/N,0,0)$ is strictly increasing. The two residue signs are negative for $c_2$ and positive for $\tau_1$.
4. I ran the submitted 128-bit Arb checker at $N=6,12,18,24$. Separately, I coded an ungrouped 156-bit Arb calculation using every signed spatial momentum, the closed geometric periodic kernel, the first-neighbor contact from polynomial division, and a direct AP scalar Fourier sum for $U,H$. The two calculations agree in the following outward intervals for the weak-coupling limits.

| $N$ | $N^4c_2/g^2$ | $N^5\tau_1/g^2$ |
|---:|---:|---:|
|6| $(-101,-100)$ | $(-283,-282)$ |
|12| $(-92,-91)$ | $(682,683)$ |
|18| $(-88,-87)$ | $(488,489)$ |
|24| $(-86,-85)$ | $(431,432)$ |

At $N=6$ the stencil includes $t-1=1$ and $t+1=N/2=3$. Both coefficients are negative. The centered difference acts after multiplication of the gauge and fermion kernels. Reality follows from exact Fourier conjugation. The project checker supplies a runnable certificate. The separate calculation provides a cross-check with distinct summation and contact handling.

## Common coupling and calibration

At every permitted period the fixed-period limit precludes identically zero undivided interacting transforms. The vacuum is positive. Each isolated positive zero excludes one value of $K_0$ under $\beta_N=4\log N/K_0$. The countable union covers both transforms and all $N$. No prescribed $K_0$ or persistence of the weak-coupling signs is needed for this claim.

The quaternion Haar density has the correct normalized integral. The bump admits a monotone continuous interval extension across its boundary. On the closed collar $H^2\ge1/2$, so $Hq(H^2)$ equals the true sign there. On $[0,169]$ the scalar clipping has Lipschitz constant $\sqrt2$. The binomial variance bounds the Bernstein error by $169\sqrt2/(2\sqrt l)$, and the spectral theorem gives the matrix norm error. Outside the collar at least one original plaquette weight vanishes. Finite Grassmann polynomials in the bounded matrix entries propagate entry enclosures even where the massless matrix has kernel. At fixed degree all continuous elementary interval extensions narrow uniformly as the cube size and arithmetic error shrink. Dovetailing degrees, meshes and precisions consequently computes the three actual raw integrals to any requested absolute error. This includes the independent Haar integrations defining all plaquette collars.

The corrected inverse-power-of-two selection terminates at each period by analyticity and the existence of rational points outside the discrete zero sets. The support bound $N^4/4800$ and total variations $1,N^3/25,N^3/50$ imply the stated derivative majorant on $1\le K\le2$. Every chosen closed subinterval has positive rational radius and diameter tending effectively to zero. Its common point inherits every earlier rational margin. At zero the independent raw factors give $|\widehat\delta|\ge\eta_N^2$, and $0<\widehat Z\le1$ gives $|\delta_N|\ge\eta_N^2$. No numerical evaluation of these algorithmically defined margins is claimed.

On $|m|\le1/2$ the two donor operator contractions have norm at most one. The complementary Pfaffian bound for a $2k$-row word costs at most $2^{n-k}$ times its row norms after extracting the row-span Gram volume. The given $M_N$ then bounds every required hatted determinant factor and their original product difference. Cauchy's estimate on the quarter disk costs $4M_N$. The disk with radius $\min(1/4,\eta_N^2/(8M_N))$ loses at most $\eta_N^2/2$ in the vacuum or raw determinant. The asserted lower and relative-derivative bounds follow, including the stated normalized bound after division by $\widehat Z^2$. Higher source coefficients retain their own finite word bounds and this same vacuum. The all-field chiral identity fixes the tuning point independently of the coupling-domain search. At that point every finite inverse-determinant loss multiplies zero.

## Acceptance on the original bare-coupling prescription

The result supplies B08.2.1, B08.2.2.1 and B08.2.2.2 on the stated overlap route. In particular a terminating calculation yields a rational absolute scale on the very mass used, in addition to generic nonvanishing. The original B08.3 direct-proof alternative applies to all six children. The actual physical normalized quotient has an admissible exact zero at every required regulator on one common allowed bare coupling family. This discharge does not prove the separately formulated Wilson-specific transfer and endpoint claims. B08.4 holds for the same family, with additive shift zero and with the physical Ward mass zero for every period and fixed side length. B08.5 remains open, including uniform critical physical-source bounds and identification of the mass with a coefficient of the complete renormalized local action. A fixed terminal coupling, a preselected numerical $K_0$, general theta, continuum construction and the separate Wilson score are outside the result.


## Reviewed file pins

File | Git blob | SHA-256
---|---|---
ward_mass_compact_residue.md | 07ae48c4ee037b91b210932b6d5b2c05734268b9 | 52da798a6a4765b8a0b3b9e13c7209ac9de6092c087b44827524e3006d32f808
ward_mass_thermal_signs.md | 9f793a490aa6be6d54071f1882c6fe4d77d57d98 | b7c24d3426a9ee3fc612edd247cfba4c4307a6ee30a083aa2a750fb6be60233e
check_ward_mass_compact_residue.py | 3530ca9f24ba01bc737d5dae8b7e6358a44143a8 | c14493658c33cce2d0da0d4ab0a5d56b9b8b043a5474278d8f5caa7ec687b23f
ward_mass_calibrated_domains.md | 847d363ac6a1bc8c273dcc58bf1f90abe32a4275 | 8a0ae4b1c0e83bd77fc9ddfd1391332c735ec43ead3e797d5d4553145defff95
ward_mass_equal_action.md | c0af518171139f3aed0f5d6d8f74771d1cb5659e | 921e214452faa6d758aedcc912fd996af2bd523a2cfc87be56ed14f7177707f6
ward_mass_equal_action_review.md | e3ea24408a8e5bff231018c962323ee5d8b9a3f2 | 8691601e0b2d36be2539950261a46b39992234b723043b8a30584e30d40cd93f
ward_mass_response.md | bfeb3590a2e32586bb552a71563ea9ea547b0acd | 7437b5e86fe19784ecea6171135ed5014cfebee539b6643b9e9f1a4b240b56f8

The reviewer’s supplementary scalar replay has SHA-256 95622d7faf2373e478ad9249ff7c4a1a41f30536aa7b3ffa065f8ca14de7f52f.
