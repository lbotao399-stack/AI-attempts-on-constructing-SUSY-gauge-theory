# Flowed same-history gauge reader removes the bare perimeter stiffness loss at tree level

With total block size L=3^s, common periodic fine side M≥2L divisible by L, fix the source to be the same L×L square's holonomy after running the deterministic Wilson gauge gradient flow on the *same original microscopic configuration* for lattice time t=a L², a fixed positive constant in the transverse heat convention. This is a gauge-covariant flowed source proposal, not a change to the actual hard gauge regulator or a claim about its interacting continuum. At tree level its free covariance is bounded above and below by positive constants uniformly in L,M; the unflowed \(\Theta(L)\) perimeter contribution of the direct bare hard path reader is removed.

## Exact finite-history definition and linear response

On the finite compact product of SU(2) links take Wilson action gradient flow with invariant product metric (choose the fixed normalization so the transverse linearized flow is ordinary heat). Site gauge transformations are isometric and preserve the action, hence commute with this smooth ordinary differential evolution. Follow the original U(t) along this one deterministic physical trajectory and evaluate the original square loop on U(t). With a based/open reader the two endpoint gauge transformations are the original ones. No independent gauge re-sampling or regulator change occurs as part of defining this observable. Physical original sources can still be retained separately.

Linearization at identity is e^(−t d* d) on link 1-cochains, with exact tree Hessian d*d. Gauge directions are unchanged; on the coexact transverse space this is e^(−t Delta). The oriented square current J is divergence-free and harmonic-free, so its flowed linear Gaussian covariance at unit tree coupling is exactly
  V_L(a) = <J,e^(−2 a L² Delta) Delta^+ J>
         = M^−4 Σ_{k≠0} e^(−2 a L² lambda(k)) |Jhat(k)|²/lambda(k),
lambda(k)=4 Σ_mu sin²(k_mu/2). At tree physical coupling multiply by g² and the same conventional gauge normalization. The actual AP fermions are irrelevant to this purely classical two-point calculation; there is no low-gluino-gap claim.

## Uniform upper and lower estimates

Upper: |Jhat(k)|≤4L, and for signed integer Fourier index n on torus, lambda≥c|n|²/M². Group the four-dimensional frequency shells of radius j, whose counts are O(j³). Then
  V_L(a) ≤ C L² M^−2 Σ_{j≥1} j exp[−c a L² j²/M²] ≤ C_a,
since M/L≥2 and the Gaussian radial sum is O_a(M²/L²). The zero harmonic remains omitted, not regularized ad hoc.

Lower: put m=M/L, and take momenta whose scaled longitudinal phase x_mu=L k_mu and both additional transverse phases satisfy |x|≤pi/3, while the square's second direction satisfies pi/2≤x_nu≤3pi/2. These boxes contain ≥c m choices in each of their four coordinates for every integer m≥2, by discrete spacing 2pi/m (in the short intervals zero suffices for the small m values). For the mu component,
  Jhat_mu(k)=(1−exp[i L k_nu]) Σ_{j=0}^{L−1}exp(i j k_mu)
up to a unit scalar phase. The first factor has magnitude≥sqrt(2), and the second has real part≥L/2 in the chosen box, so |Jhat(k)|²≥c L². Also 0<lambda(k)≤C/L² and the heat factor is at least exp(−C a). Each selected mode contributes ≥c_a L⁴/M⁴, and there are ≥c m⁴ of them. Therefore V_L(a)≥c_a>0. These inequalities are exact bounds in the discrete periodic free theory, including the finite M=2L regime.

In particular, via quotient Gaussian variational duality the single flowed normalized square curvature reader has an order-one tree stiffness, in contrast with the order L^−1 localized straight hard-channel stiffness. This does not show a complete nonlinearly admissible flowed coarse operator class or a repeated-steps theorem; the original thin hard gauge map still has the proved perimeter problem. It indicates which observable must be tracked if adapting the same-history RG strategy: physical gauge readouts at the RG scale, with an exact joint source map relating them to bare inputs, rather than simply assuming the literal bare blocked links are the renormalized field. No milestone claim.

Independent review confirmed the lattice momentum packet, including the smallest volume, and the gauge-equivariant definition. No interacting or iteration claim.