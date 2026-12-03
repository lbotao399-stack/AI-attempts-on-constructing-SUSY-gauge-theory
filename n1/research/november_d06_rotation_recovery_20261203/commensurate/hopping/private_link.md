# A quantitative obstruction to recovering the tilted plaquette from the axial skeleton

Use the same original Wilson action, AP seam, dimensionless Dirac matrix and source conventions as the [separated-cubic proof](proof.md). The following result concerns an attempted same-fine-field identification by retaining straight axial products. The two-cubic proof separately concerns actual normalized separated test evaluations.

On a fine periodic lattice of side at least 9 fine spacings divisible by 3, retain all axial straight length-three link products based at sites in 3ℤ⁴. Use a chart with time fixed. The two tilted edge vectors for the ternary spatial rotation are v=(1,2,−2) and w=(2,1,2). Represent v by the word (+1,+2,+2,−3,−3) and w by (+1,+1,+2,+3,+3) in the spatial link directions. Write P_v(z) and P_w(z) for the translated paths. The macroplaquette is the concatenation P_v(0), P_w(v), reverse P_v(w), reverse P_w(0). It traverses the fine e₂-link e from (1,1,0) to (1,2,0) exactly once. No retained axial length-three link product contains e because its transverse first coordinate is 1 modulo 3. The [checker](check_hopping.py) verifies this incidence directly. For the tilted gauge mark W=(1/2)tr of the entire closed path, an elementary SU(2)-center flip U_e↦−U_e reverses its sign. The flip fixes every axial retained product and every fine adjoint matrix. In particular it fixes the complete Wilson–Majorana Pfaffian and adjoint-source complementary minors, even at singular backgrounds. It leaves the AP seam and all other links in place.

Let σU be this flip and Δ=S_g(σU)−S_g(U). At most six plaquettes change, each by at most 2β, so |Δ|≤12β. Let H be any bounded σ-invariant gauge test. Under the original normalized signed gauge marginal, when Z≠0, paired Haar integration gives

    ⟨WH⟩ = ⟨W tanh(Δ/2) H⟩,
    ⟨(W−W tanh(Δ/2))²H⟩ = ⟨W² sech²(Δ/2) H⟩.

Both identities hold before division by Z and permit invariant source minors in place of the vacuum Pfaffian. On a pair of configurations the common Pfaffian factors and the remaining two positive weights have ratio exp(−Δ), whereas the two W values are opposites. This proves the identities without assuming a sign for the common Pfaffian.

At m>0 the original gauge marginal is positive since d=4+m>4, as in PR 303. The average W tanh(Δ/2) is exactly the conditional expectation given the orbit under the flip. Every function G of the retained axial products, even allowing all fine adjoint matrices as additional arguments, is invariant on each such orbit. Conditional variance and |Δ|≤12β imply

    E |W−G|² ≥ sech²(6β) E W².

The right side has an explicit cutoff- and volume-independent lower bound at fixed β,m. Vary U_e arbitrarily while keeping its endpoints distinct and all other fundamental links fixed. Each of the two changed hopping blocks has norm at most 2 and rank at most 6; their rows and columns are at opposite distinct endpoints. Thus ||ΔD||≤2 and rank ΔD≤12. The determinants relative to any two values satisfy, in either direction,

    |det D′ / det D| = |det(I+D⁻¹ ΔD)| ≤ (1+2/m)^{12}.

The inverse norm bound is 1/m, the Pfaffian has its fixed onsite sign, and the oscillation of the Wilson action for this link is at most 12β even for arbitrary two chosen SU(2) values. The conditional density relative to normalized one-link Haar is therefore everywhere ≥exp(−12β)(1+2/m)^{−6}. Since e occurs just once in the trace word, Haar invariance gives ∫W² dU_e=1/4 by the SU(2) fundamental character orthogonality. Combining these estimates proves

    inf_G E |W−G|² ≥ exp(−12β) sech²(6β) / [4(1+2/m)^6]  > 0.

The result excludes exact source-level recovery, and excludes vanishing mean-square error in this particular recovery problem at fixed positive lattice mass and fixed β, uniformly over lattice sizes. The source is a bounded closed Wilson loop supported on the staircase. This statement concerns one marked integrand under a common fine gauge measure. Different cutoffs, weak comparisons of expectations, physically smeared or renormalized sums, and limiting critical parameters still require their own bounds. The use of positivity for the inequality is confined to m>0; the signed pair-of-configurations identities apply to every mass before normalization.

Independent AI scope review by the OpenAI Codex review agent checked the conditional identities, the sign of Δ, the rank and norm bounds, positivity on the stated interval and the conditional Haar square. The reviewer reran the exact checker and confirmed the distinction between recovery of the integrand and equality of its expectations.
