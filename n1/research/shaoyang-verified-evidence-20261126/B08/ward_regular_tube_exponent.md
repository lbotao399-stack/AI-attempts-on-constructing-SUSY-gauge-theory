# A noncentral N=42 Haar tube with sharp power g^(9V−3)

**Scope:** one actual finite chart in the complement of the sixteen central balls, not a cover or an estimate on the entire signed complement. Pins: [original rooted regular flat count/Fourier measure](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_thermal_mass_root/README.md#L27-L57), [original Wilson action normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md#L26-L35), and the explicit anchor and Taylor constants in [the noncentral complement calculation](ward_noncentral_complement.md). Pure gauge and vacuum use the original Haar and physical Wilson regulator.

Use the same constant Cartan anchor at N=42: V=N^4, a=1/(100N), A* of link angle a in one fixed spatial direction and zero elsewhere. Its exact fundamental cycle holonomy is exp(T_3/100), a definite distance from every central sector.

## One actual Haar chart, with the orbit stabilizer removed

Let G* be the covariant gradient on site Lie generators and L* the covariant linearized plaquette map. The true stabilizer Lie algebra is the **one-dimensional constant neutral** direction. Work on its orthogonal complement in site arrays, using the positive inverse square root Q=(G*^T G*)^(−1/2) there. The nonzero character singular bound from this anchor gives ||Q||≤2/a. This fixes the redundant site-gauge tangent instead of charging it as a normal mode. Equivalently its tangent directions split into 3(V−1) rooted gauge coordinates and two charged common-axis directions; the latter belong to the six-dimensional regular flat locus after taking the rooted quotient. Constant neutral link arrays in the four directions, denoted Hθ with value θ_mu T_3/sqrt(V), are the other four flat directions. Let E=(ker L*)^perp (real dimension n=9V−3). Then image(G*) plus the neutral link constants is exactly ker L*. In Fourier space every nonzero neutral or charged covariant character contributes three normal link directions; only the single zero neutral character has all four directions in the kernel. Conjugate pairs have the same real count. These are the source regular-flat degrees and not the central zero-mode count.

Use Euclidean parameters p=(ξ,θ,v), X=Qξ, v∈E, and genuine links

$$
 U_e(p)=\exp(X_x)\exp(v_e)\exp(H\theta_e) A^*_\mu\exp(-X_y).
$$

The 12V real parameters equal the number of link directions. The differential at the origin is the orthogonal map G*Q ξ+Hθ+v. This construction retains original Haar and link coordinates rather than treating coordinates on the gauge quotient as independent link products.

For explicit elementary chart control right-translate the output by (A*_\mu)^(-1) and take each principal logarithm. The expression is a product of four exponentials of linear forms A_i p, namely X_x, v_e, Hθ_e, and −Ad(A*_\mu)X_y. For any vector z in parameter space,

$$
 \big\|\sum_i|A_i z|\big\|_{\ell^2(\text{links})}
 \le (8/a+2)\|z\|=:K\|z\|.
$$

The outgoing and incoming site repetitions each have norm two; H is an isometry. The linkwise norm of the principal logarithm is ≤K||p|| by bi-invariant path length. Let F(p) denote the array of translated logarithms. For K||p||≤1, right trivialization differentiates the product by a sum of Ad(prefix) J(A_i p) A_i z, with J(b)=∫_0^1 exp(t ad b)dt. The difference from ∑A_i z has norm ≤K²||p|| ||z||, because ||Ad(prefix)−I|| and ||J−I|| are bounded by the sum of preceding generator lengths plus half the current one. The logarithmic derivative applies J(F_e)^(-1), whose norm is ≤2 and whose difference from identity is ≤|F_e| on this radius. Thus

$$
 \|DF(p)-DF(0)\|\le3K^2\|p\|.
$$

Take r=1/(12K²). On the whole convex parameter ball ||p||≤r, the difference is at most 1/4. Integration along the segment between any two points gives ||F(p)−F(q)||≥(3/4)||p−q|| since DF(0) is orthogonal. The chart is injective on this explicit radius, and all singular values of DF lie in [3/4,5/4]. The normalized fundamental link Haar density in the translated logarithms at each edge is (16pi²)^(-1) sinc²(|F_e|/2). On this ball it lies between one half and one times the origin edge density. Thus the **actual chart Haar density** relative to dp is bounded by

$$
 c_-=(32\pi^2)^{-4V}(3/4)^{12V},\qquad
 c_+=(16\pi^2)^{-4V}(5/4)^{12V}.
$$

The constants are for the preconditioned gauge coordinates and depend on volume; no omitted group factor is called one. For gauge-invariant integrals this is precisely one local gauge/orientation chart with the stabilizer removed, paired with the four flat moduli and the normal fields. It is not an assertion that the small ball saturates the whole gauge group or covers the regular flat locus.

## Uniform actual action and sign on this one tube

Restrict to the product domain ||(ξ,θ)||≤r/2 and ||v||≤r/2. The link field before the outer gauge transformation is exp(v_e)A_mu(θ), where A_mu(θ) is genuinely flat for all these neutral angular shifts. Let η=max |θ_mu|/sqrt(V), the change of flat angle per link. In coefficient norm the exact covariant plaquette derivative changes by at most 3η||v||: from the difference of the two Ad shifts in each plane one obtains the squared bound 6η²||v||². Since η≤a/24 here, its normal singular floor on the fixed anchor E is at least 3a/8 in coefficient norm, or >a/4 in fundamental Frobenius norm. On ||v||_infty≤r/2<a/32, the exact four-exponential Taylor remainder from the anchor proof is ≤4||v||_infty||v|| < (a/8)||v|| in the same full plaquette norm. Therefore the real action obeys throughout this product chart

$$
 \frac{a^2}{64}\|v\|^2
 \le S_W(U(p))\le 12\|v\|^2 .
$$

The shortest checked spatial cycle differs from the anchor holonomy by at most N(η+||v||_infty)/2≤Nr/2, much less than the anchor's separation 1/400 from the nearest central sign. The chart image lies outside all sixteen central saturations even after applying its outer gauge transform. Positive physical vacuum orientation holds uniformly: before the gauge transform the free antiperiodic gap remains >1/42 by 8(a+r)<1/42, as in the anchor proof, and gauge transformations do not change the normalized Pfaffian. Thus throughout the original mass cap 42^(−6V)≤P_m≤9^(6V); the latter follows by pairing forward/backward hops in each direction: the orthogonal spin projectors commute with the corresponding unitary covariant shifts, so each pair has norm one and ||D_W||≤|m+4|+4<9. No signs are inferred on the rest of the complement.

## The exact local sharp power

Let k=3V+3 be the tangent-parameter dimension and n=9V−3 the normal dimension. Let omega_j be the Euclidean unit j-ball volume. For every 0<g≤r/2 let I(m,g) be the actual positive signed-vacuum integral over the above fixed product chart. The normal ball ||v||≤g gives an explicit lower bound, and the full n-dimensional Gaussian gives the upper bound:

$$
 42^{-6V} c_-\omega_k (r/2)^k e^{-12}\omega_n\,g^n
 \le I(m,g)
 \le 9^{6V} c_+\omega_k (r/2)^k
             (8\sqrt{\pi}/a)^n g^n .
$$

The same inequalities without the Pfaffian constants apply to the pure-gauge integral. Thus the one originally regulated chart realizes the **sharp local order g^(d+6)=g^(9V−3)**, improving the earlier product-Haar lower obstruction g^(12V) without claiming the full omitted-region coefficient. Relative to the leading central vacuum order g^(d+6)log(1/g), this local contribution is exactly of order 1/log(1/g) times fixed-period positive constants. This independently refutes a prescription treating the entire noncentral part as an off-flat exponential tail. The signed contribution of the entire complement and the six physical source numerators are not evaluated here.

Run: python3 -I -B ward_regular_tube_fixture.py

The exact fixture checks the rational radius, dimension and all numerical gates in the proof. Remaining global gap: a finite quantified cover over every regular flat outside the central balls, plus a true positive action minimum only away from **both** families of charts. The protected neutral stabilizer at this anchor is removed; near the central strata the extra charged covariant modes become harmonic and the regular width constants collapse, which explains why a single unsegmented Gaussian tube would not work.
