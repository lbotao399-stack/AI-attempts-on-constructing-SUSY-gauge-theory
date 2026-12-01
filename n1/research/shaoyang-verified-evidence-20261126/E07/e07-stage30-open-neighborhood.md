# E07: A finite nonzero open neighborhood for the original cubic witness

Independent local proof by OpenAI ChatGPT (Dot), human operator Shaoyang Guo. This uses the [strict original-angle interval](./e07-stage30-cubic-interval.md), the pinned Stage30 3⁴ thermal fixture, and the [physical small-link bound](./e07-stage30-small-ball.md). It gives finite open sets with actual Haar support, not a statement that the complete signed Haar integral is nonzero.

Start from the four commuting corners U⁰_ss′ at phases s∈{0,.006}, t∈{0,.007} as in the interval note. Let b(U)=the (2,0) component of the normalized fixed-field, one-internal-pair cubic tensor in that same charge-matrix convention. Its four-corner alternating sum Δb has Im Δb<−3.17×10⁻¹⁶. The original physical Pfaffian is nonzero at all corners and positive on the whole .01 small-link ball, by the thermal holonomy bound. Pointwise normalization uses the original oriented physical Pfaffian, not an absolute substitute.

## Transverse open width and independent longitude width

For either variable far link, with its commuting corner value U⁰, write a nearby link as

    U = exp(v₁T₁ + v₂T₂) U⁰ exp(ℓ T₃),
    |v| < R = 5×10⁻¹⁰,   |ℓ| < h = 10⁻²¹.

This is an open chart about the corner, by the nondegenerate three Lie directions. First vary the two ℓ coordinates, keeping the corner commuting. Each fundamental chord displacement is at most |ℓ|/2. Both variable links miss the forest, both curvature read sets, and the local derivative support at x, so the established far-link Lipschitz bound for C_B is 2264 times chord displacement at g=1. The total longitudinal difference for one corner is therefore at most 2264h.

Keeping these shifted longitudes fixed, turn on both transverse vectors by the common parameter λ from 0 to 1. A global π rotation about T₃ fixes the shifted commuting configuration and sends both transverse vectors to their negatives. All true action, oriented Pfaffian and rebuilt gauge-invariant source tensors are invariant under this change of basis. Thus b(λ)=b(−λ), and in particular b′(0)=0 even for independent transverse orientations at the two links. As the observer measures a gauge-invariant component, no colored test row is frozen in the wrong frame. This exact local parity makes transverse error quadratic, but it is **even**, not a pairing that cancels the witness.

Throughout the path both links remain within the .01 small-field ball. One-link derivative bounds imply ||D′||≤2R and ||D″||≤2R², and likewise for the lift because the ordered forest reads neither link. Write M=100/47 and J=8M³+2M². The physical and lifted inverse first derivatives have norms at most 2M²R and the second derivatives have norms at most JR². The linear Wick row extractor has map norm at most 156, with ||ℓ_row||≤188.87 in this ball, and the y curvature row reads exactly one fixed marked bond and has norm ≤.003. By the product rule, along this two-link path the whole cubic tensor satisfies

    ||C_B″|| ≤ .003 [156 J M + 1248 M⁴ + 188.87 J] R² < 212 R².

The bound holds on both signs of the path. Taylor and b′(0)=0 give one-corner transverse error ≤106R². Four arbitrary and independent perturbations in the selected corner neighborhoods give total variation at most

    4(106R² + 2264h) = 1.15056×10⁻¹⁶.

Consequently the alternating imaginary component remains strictly below −2.01×10⁻¹⁶ across this explicit product of four conditional open sets. Holding only the other links fixed, each individual conditioned link set has normalized Haar mass exactly sin²(R/2) h/(2π) by the Hopf chart: u=|b|² runs from 0 to sin²(R/2), the longitudinal diagonal phase window has width h (because T₃ has fundamental norm 1/2), and the other angle spans a full circle. Its mass is greater than 9.9×10⁻⁴². Each of the four two-link conditional sets therefore has strictly positive reference Haar measure, though it is extremely small.

## Full-dimensional local extension and what it shows

One can also perturb **all other** links in each separate corner by fundamental chord less than 10⁻²³. Apply the previously proved full-field isotropic ||ΔC_B||≤41860·max_chord after performing the independent two-link deformation. This adds at most 4·41860·10⁻²³ to the total alternating variation, so the strict upper bound remains below −2.00×10⁻¹⁶. Every new field still lies within .01 of identity on every link. Thus each set has full-dimensional, strictly positive product-Haar support. The actual positive oriented Pfaffian/Wilson measure also gives it positive mass; no useful lower bound on its share of the physical partition function is claimed.

As a local normalized physical statement, give each of the four sets its own original tilted density exp(−S_W/g²)Pf(CD_W)/Pf(C) restricted to that set. Its denominator is nonzero and positive. Linear combination of the four separately normalized conditional averages keeps the same strict bound on its imaginary component: every choice of one configuration from each set already obeys that bound, so one can average the four-way inequality. This is not the alternating sum under a common full physical denominator, not the integral of the original unnormalized cubic over the entire gauge domain, and not an obstruction to cancellations elsewhere or from other ordered Wick terms.

## Replay

    OPENBLAS_NUM_THREADS=1 python3 e07_stage30_open_neighborhood.py --with-interval

The [frozen output](./e07_stage30_open_neighborhood.log) includes the parent original-angle interval, strict inequalities verified in exact rational arithmetic, a positive Haar mass bound using sin(x)≥x−x³/6 and π<22/7, and a separate, larger-amplitude simultaneous-transverse parity witness computed directly on the same Stage30 implemented field. The tiny open sizes are analytic, not based on resolving 10⁻²³ displacements in machine arithmetic. No sampling, quadrature, external service, or GPU is used.
