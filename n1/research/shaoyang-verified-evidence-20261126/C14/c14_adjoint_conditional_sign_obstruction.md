# C14: exact adjoint disintegration does not reduce the Pfaffian sign problem

Keep the original SU(2) fundamental Wilson weight w(U)=exp[-βΣ_p(1−ReTr U_p/2)], original thermal antiperiodic Wilson–Majorana operator, and real bare mass m=−t in the admitted negative window. Let A_b=Ad(U_b) on every fine bond. The adjoint Wilson Majorana matrix, and therefore its charge-normalized oriented Pfaffian P(A), depend only on A, exactly including the thermal signs. No Pfaffian factor is assigned a new branch in what follows.

For each A use a measurable fundamental lift U⁰(A) per bond and write U_b=σ_b U⁰_b, σ_b∈{±1}. Product SU(2) Haar disintegrates into product SO(3) Haar times independent uniform σ. The original Wilson weight induces the exact conditional finite center model

    q_A(σ) ∝ exp[β Σ_p τ_p(A)(dσ)_p],
    τ_p(A)=ReTr(U⁰_p)/2,
    w_H(A)=2^(−#b) Σ_σ w(σ U⁰(A))>0 .

Here (dσ)_p is the product of center signs around p. Changing the arbitrary lift relabels σ and leaves w_H invariant. The exact pushforward of the original signed thermal Pfaffian measure is w_H(A)P(A)dA, and **both** its signed total and its total variation agree with those of the original measure:

    Z = ∫ w_H P,        Z_abs = ∫ w_H |P|,
    ∫ w_H P_- = ∫ w(U) max(−P(Ad U),0) dU.

Thus conditional averaging over *every* center variable, over temporal center twists, or over any smaller subset of this center fiber cannot produce cancellations of the vacuum sign. This applies to complete adjoint Grassmann coefficient polynomials with purely adjoint coefficients before taking gauge expectation; a fundamental source observable may average over σ, but the vacuum coefficient's obstruction persists. The same conclusion applies to the contrast between original and absolute Pfaffian along t, even where original signed partition is positive by thermal transfer. This is stronger than saying a particular heat estimate is loose: it is an equality of the obstruction in the two representations.

One might still hope the center conditional measure gives a favorable analytic inequality for w_H(A). It is not automatically a ferromagnetic Z₂ plaquette model. In any cube, the product of the signs of the τ_p is invariant under all link-lift changes, since a coboundary has product +1 around its faces. An exact compact counterexample is a single elementary cube with commuting subgroup edge phases chosen so the oriented six face angles are (2π/3, −2π/15, −2π/15, −2π/15, −2π/15, −2π/15). They sum to zero, so they arise from real link angles on the cube: the real cubical first coboundary from edges onto closed 2-cochains is surjective because the cube is contractible. Embed its twelve original links in the periodic lattice and choose the others arbitrarily; outside plaquettes are not constrained by this construction. Each center conditional plaquette coupling is a cosine of that angle. Exactly one is negative, giving an invariant negative product on that cube, and the strict signs persist on an open set. No change of lifts can make every coupling nonnegative on it. This does not show this region has large physical mass; it rules out invoking a pointwise ferromagnetic comparison without charging the frustrated adjoint configurations.

Any successful conditional method must therefore average across **different adjoint backgrounds**, not just select a better fundamental lift. One concrete supplier would be an original, quantitative signed bound between the negative-Pfaffian regions and positive regions in a nontrivial conditional adjoint transfer block, with the two conditional signed normalizers evaluated on the same history, or a positive reflection-boundary representation proven to cover all absolute canonical coefficients rather than just signed spatial observables. No such supplier is proved here.

## Exact compact-link replay

Use units \(2\pi/15\). Set the nonzero positive-edge angles to
\((000,x):-2,\ (000,y):-5,\ (001,x):-1,\ (010,x):+1,\ (100,y):-1\).
In outward face order \(x-,x+,y-,y+,z-,z+\), the angles are \([5,-1,-1,-1,-1,-1]\). The group Bianchi product is exactly the identity and the cosine signs are \([-,+,+,+,+,+]\). **python3 -I -B c14_adjoint_conditional_sign_obstruction.py** checks all lift choices. This is not evidence of a negative Pfaffian on this cube or a lower bound on its physical frequency.
