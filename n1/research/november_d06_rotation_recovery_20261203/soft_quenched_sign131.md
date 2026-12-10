# R131 supporting result — uniform actual quenched center integration on a high-probability adjoint domain

D06 Issue #300 / PR #303, original Wilson–Majorana only, operator Renko6626, native Dot root author and distinct AI review, no Codex. Input 6dff529512e8dc663745c74a5ca84b32e251d65b, frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Same strictly positive finite-read compact law of R78 on actual equal-even all-AP torus, beta=4 log N, W>=c/N, admitted strict inner mass strip, centered per mass. R127 original signed physical packet and R130 stability; no substitute regulator, topological sector change or credit. This is a complementary source-support result to R131 local ungated strip quotient, not a new lower response bound.

**Result.** On a high-probability *explicit measurable subset of the actual full adjoint configuration*, all positive fundamental lifts are compatible, and the actual conditional center-sign distribution is within O(N^-12/5) total variation of the uniform set of positive lifts, **uniformly for every adjoint configuration in this subset** and every admitted mass. The subset has actual failure O(N^-2.29644191995), which also pays literal four-run mass source energy o(W²) by its actual R87 MGF. This supplies an exact, pointwise relative-density comparison to an explicitly admissible center-blind adjoint integration, not an all-SO3 reference measure or a conditional lower bound on adjacent-strip transport. It demonstrates precisely where relative winding information still lives after center integration.

## 1. True higher positive half-trace margin

Use actual R84 `center_quotient_covariant_transport.md` cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9 §§1–2, R78 compact normalized `compressed_gibbs_heatbath.md` 69cec95f49d52927e6a12e564e7cd27e2de68d43, actual R87 `actual_scalar_source_entropy.md` ef917c7b875f30f4472b435d31505faea48424c1, R130 `soft_gate130.md` aae4e7d0b04257f692db6771832032c8b73293f4 and its independent review. R84 provides the true fixed-set normalized exponential curvature estimate at s=15/16 for the *21 original faces*: one face p and its four incident three-cubes' five other faces each, distinct for late N. This uses original all-AP signed normalization then bounded-observable restoration; no reflection positivity of compact gauge marginal. For the original Wilson fundamental half-trace c_p=Tr U_p/2, choose a new threshold c_* = 2/15. If c_p<=c_*, its angle alpha=acos c_p has alpha>=143/100 since the alternating cosine Taylor lower bound through degree6 at 143/100 is exactly 100733493721151/720000000000000 >2/15. Each incident cube's genuinely ordered multiplicative Bianchi identity implies sum angles of its other five faces >=alpha, including transport and inversion. If some angle >=π/2 then its defect >=1, larger than 5(1−cos(.286)); otherwise convexity of 1−cos on [0,π/2] gives that lower bound. Thus for I=1−c,

    sum_{21 faces} I >= 1−2/15+20[(143/500)^2/2−(143/500)^4/24]
                      =125928838399/75000000000.

The fixed exponential estimate then gives, uniformly on each original face and mass,

    Pr_mu(c_p<=2/15) <= C exp(−κ_* beta),
    κ_*=125928838399/80000000000,   4κ_*−4=45928838399/20000000000>2.   (1)

This is a directly re-priced actual R84 proof, not a hypothesis that weak fields are all smooth. Hence event G_*={all original c_p>c_*} misses at most C N^(-2.29644191995) by the union over 6N⁴ faces. At any literal source F of R127 the R130 direct profile MGF with q=ceil beta+8 makes every fixed conditional score stability cost of this stronger gate O(poly beta N^(-2.29644191995))=o(W²), per mass and then linearly averaged; we do not condition actual signed measures.

## 2. Exact conditional center law at fixed full adjoint field

Let X denote the *entire* actual raw SO3 adjoint link configuration and A the set of X admitting a fundamental lift R^+(X) whose every face has positive c_p>c_*. Every lift has the same absolute plaquette trace at fixed X, and the existence of a positive lift is measurable (Borel independent edge sections, finite sign enumeration); global topological consistency is part of A. Do not assume every SO3 configuration in a locally weak chart has such a lift. The event G_* implies X in A, so Pr_mu(X not in A)<=Pr_mu(G_*^c) by (1).

Haar disintegration for the finite product SU2→SO3 gives equal independent baseline center signs at fixed X. The actual full compact fermion polynomial weight is **exactly an adjoint function**, hence cancels out of the conditional center law. For X∈A choose one positive lift R^+ and express U_e=z_e R_e^+ with z a Z2 edge cochain. All face half-traces are (-1)^(dz)_p c_p^+, where c_p^+>c_*. The actual gauge weight is exp(beta Σ c_p) times a harmless common constant. For every D in im d (a face cochain) the number of z with dz=D is |ker d|, independent of D. Therefore the conditional distribution of D at this X is *exactly*

    Prob(D|X) = exp(−2 beta Σ_{p∈D} c_p^+) / Z_c(X),
    Z_c(X)=Σ_{D∈im d} exp(−2 beta Σ_{p∈D} c_p^+),   Z_c>=1.        (2)

At D=0 the lift distribution is uniform over all global flat center cochains times R^+. No assumption about the actual gauge-field probability being a product. This identity is on the original positive compact representative with fixed mass; it is NOT a law-specific orbit freezing rule. A choice of positive lift merely shifts by a flat cochain and leaves (2) unchanged.

## 3. Actual even-torus closed dual surfaces give a quenched bound

A defect D=dz obeys dD=0 (mod2). Its dual plaquette chain on the periodic dual four-dimensional cubical complex is a closed 2-cycle: every dual edge has even incident selected faces. Distinct connected components by face-edge adjacency are themselves closed, because at any active edge all incident selected faces are in the same adjacency component. At cofinal N>=6 distinct dual plaquettes share at most one edge and have four distinct edges. Every nonempty connected closed component consists of at least five faces ( each of the four edges of one face needs a different neighboring face to cancel mod2). In fact it has **even** cardinality on an even torus: define the mod2 dual 1-cochain alpha_i(x)=Σ_{j<i} x_j mod2, well-defined because N is even. Its coboundary is identically one on every elementary dual plaquette, so its pairing with any closed 2-chain equals zero, i.e. number of faces is even. Thus minimum six. Nontrivial wrapping components included; we never assume all closed dual cycles arise from dz (using a superset is safe).

The dual face adjacency graph degree is ≤20: for each of the four edges at most five other incident faces. Bound rooted connected r-face subsets by 20^(2r−2), since a spanning tree has a depth-first walk of length 2r−2 visiting the component from its fixed smallest face; any such sequence specifies the visited set. Sum over all 6N⁴ possible roots and r>=6; canonical smallest root unnecessary for the upper bound. The sum of the polymer activities w_C=exp(−2 beta c_* |C|) is consequently bounded by

    S<=6N⁴ Σ_{r>=6} 20^(2r−2) exp(−2 beta c_* r)
       <= C N⁴ exp(−12 beta c_*) = C N^-12/5

cofinally since 400 exp(−2 beta c_*)<1. The actual cycle weights factor over connected components; dropping disjointness/exactness and summing over every possible connected closed support gives Z_c(X) <= Π_C (1+w_C)<=exp(S), uniform in X∈A. (We did not replace the proof by a sum over arbitrary edge sign flips.) Hence

    1<=Z_c(X)<=1+C N^-12/5,   P(D≠0|X)<=C N^-12/5.             (3)

TV distance (half-L1) from the uniform positive lifts is exactly P(D≠0|X), because (2) is uniform within the zero defect fiber. This per-X estimate is uniform mass, also after multiplying by any **adjoint-only** nonnegative weight on A and normalizing; not after choosing sign-dependent rare observables. The argument has no volume factor for a fixed chosen defect beyond the counting of possible polymer positions. It is not an assertion about all SO3 configurations or about conditioning on a possibly nontrivial center flux sector.

## 4. Exact admissible adjoint weight, relative comparison and source scope

At fixed full adjoint Haar X on A the actual pushed-forward gauge weight, including normalized compact determinant, is a common finite factor times

    exp[F_r(X)+beta Σ |c_p(X)|] Z_c(X).

The cardinality |ker d| is constant on A, so the explicit reference probability nu_A on A with density proportional to exp[F_r(X)+beta Σ |c_p(X)|] relative to product adjoint Haar is well-defined and exact conditional-on-zero-defect (G_*). Its support is A, not all SO3; on A its ratio to the actual adjoint marginal conditioned on A is 1+O(N^-12/5) uniformly by (3) and normalization. For nonnegative test integrals this is a multiplicative comparison even with arbitrarily concentrated adjoint weights; for signed integrals use absolute testing. No bound on the reference mass of A if one instead integrates over all SO3, and no comparison that changes the admissible topological sector.

In particular for every fixed literal R127 packet F (a function of adjoint X) and any fixed adjoint observation Z(X) the conditional energies under actual mu and nu_A differ by O(polyβ (N^(-2.29644191995)+N^-12/5))=o(W²). One way to see this is the actual R130 event-gate estimate with observation and F independent of center lifts and G_*; the exact conditioned adjoint marginal is nu_A, so **no additional TV × sup f** estimate is needed. A second way: pay actual missing A by (1) and the growing-q MGF, then use pointwise density comparison (3) and variational characterization of squared projection norm as min squared residual/subtract mean. If comparing residuals under two positive densities uniformly (1±eps) relative, both infima of E|F−g(Z)|² compare multiplicatively for **all** admissible functions g, hence absolute energy effect O(eps E|F|²). This proves stability for literal energies, not arbitrary eigenvectors or inverses.

For relative-winding observations of R131 on a thin pair Y, once the entire X∈A is given and D=0, relative w(Y) is **deterministic from X**: local component references as in the strip quotient, and restrict R^+(X); changing it by any full flat cochain shifts both component loop signs equally. Thus the remaining finite relative bits can encode hidden **global adjoint liftability information**, even in the exactly zero-defect ensemble, rather than independent electric center degrees. This does not show w is a function of raw adjoints restricted only to Y. For centered literal F and observations on raw strips including the same relative bits, the reference full positive-lift ensemble is nu_A with uniform flat fiber; R130 can pay the whole G_* event just once at terminal energy. The much sharper R131 **local** syndrome bound should still be used for cumulative adjacent channel losses; global stronger gate p~N^-2.296 is not a uniform per-layer relative loss error at W rate. No inference of favorable source transport/overlap from (3). This supplier is useful for excluding nonflat center-sign fluctuations as a source of actual persistent mass signal and clarifying the admissible adjoint reference. Remaining task is true neutral adjoint dynamics and the actual physical lower innovation, not center-sign equilibration. No D06, tuning, continuum or score change.

Strict finite Lean checks closed-chain parity/minimum cardinality implication and polymer weight/price algebra; exact Python checks actual even torus dual-face incidences, modulo-two cycles, full small exact lift enumeration, rational stronger face threshold and series price. The physical curvature MGF, Haar disintegration and analytical polymer sum are the proof above; not full Lean formalization.
