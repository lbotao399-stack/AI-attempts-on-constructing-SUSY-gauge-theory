# Uniform conditional small-ball estimate with the full one-link Pfaffian

At fixed exterior, let p be the real link Pfaffian polynomial of degree at most D on S³ (D≤24 in the native Wilson one-link reduction). Assume p is not identically zero on this conditional fiber and weight by |p(u)| exp(κ cos dist(u,u*)). Set r=(1+κ)^(-1/2) and M=max_{dist(u,u*)≤r}|p(u)|>0. Uniformly in κ≥0, p and the exterior,

    μ_abs(|p|≤δ M) ≤ C_D δ^(1+1/(2D)), 0<δ≤1, D≥1.

To see the denominator lower bound c_D e^κ r³ M, use stereographic coordinates in the cap: multiplying by (1+|x|²)^D gives a polynomial of degree≤2D, with uniformly comparable bounded denominators and Jacobian. Rescale the cap to the unit ball and use finite-dimensional L¹/sup norm equivalence. The angular Boltzmann weight is bounded below by c e^κ on this cap.

For the numerator use polar rays from a cap maximizer u₀. The restriction of p is a trigonometric polynomial of degree≤D. On any ray [0,L] with L≤π, a sublevel set of length ℓ admits 2D+1 points spaced ≳_D ℓ. Apply Lagrange interpolation in z=e^(iθ) to z^D p at z=1. The chord distances between selected points are ≳_D ℓ, and numerator chord distances ≤L. Thus M≤C_D δ M(L/ℓ)^(2D). The mass of the sublevel set within radius L has angular volume ≤C_D δ^(1/(2D)) L³ by sin²θ≤θ². For κ≥1, use consecutive dyadic shells centered at u₀, starting at radius 2r. On radius θ≥2r, dist(u,u*)≥θ-r≥θ/2, so the normalized gauge weight decays Gaussian in θ/r. Summing the resulting geometric-Gaussian weights, and using |p|≤δM on the sublevel set, gives the claim. For κ≤1 use L=π and uniform bounds on r and κ. D=0 is constant.

Consequently E_abs[(M/|p|)^s]≤1+C_D s/(1+1/(2D)-s) for 0<s<1+1/(2D). This is a conditional fractional inverse moment in the fiber's own scale, not a lower bound on M across exteriors, not a second moment and not a native bound on sign disagreement. Balanced opposite signs remain possible.
