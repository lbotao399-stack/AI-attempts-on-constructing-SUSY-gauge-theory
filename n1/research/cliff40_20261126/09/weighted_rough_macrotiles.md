# Joint weighted suppression of connected thick rough macrotiles

Issue #143 / PR #208; independent finite-geometry research, actual bare W5 positive mass window. Pinned source and conventions as in `dense_rough_marginal.md`, `gauge_fixed_rough_boundary.md`, `dense_rough_raw_dobrushin.md`. No modification of the physical step.

**Scope.** Uniform *annealed* connected thick-rough patch probability and local canonical source-weighted absolute moments, using the actual full scalar joint denominator. This is not the fixed-V normalized connected logarithm, nor suppression of every connected native rough flag component. The macrotiles have side much larger than the native patch scale and, at moving threshold, grow with its inverse square. No artificial factor replacing the denominator is introduced.

## 1. Actual joint positive law and local conditional ratio

Use non-tree primitive variables, unit interval site/bond seeds Chooser as in raw Dobrushin and the original rooted-H exact Haar quotient; root H is identity at the coarse roots and does not transform V. Enlarge this probability product base by independent probability Haar coarse V_b, anchored at each bond's positive starting site. All reconstruction gauge variables h can either be retained in an independent product Haar or integrated out jointly in the physical source payload. The scalar law is exactly proportional to

    w(Z,s,V)=A_m(Z) exp[-β H(Z,V,t(Z,s))].

The global z_p^{-4N} cancels, including in all actual local conditional ratios. Integrating the seeds exactly reproduces every original tag likelihood (including zeros); we never divide by a tag probability. The positive bare A_m is the actual Pfaffian body, with all retained mass and dilation factors, under the actual signed window. The full scalar partition of this product-base law is exactly z_p^{4N} times the physical global scalar partition.

For any nonempty site set A, condition on **all** primitive coordinates anchored outside A, including V there. Its conditional density in A is w(x,y)/∫ w(x',y)dx', with the same exterior y; all conditional integrals use the original positive w. We do not condition on V inside A. The local Wilson and noise terms have fixed complete containing supports (choose radius R0=2J+12 as in gauge-fixed boundary, including also the anchor and coarse target coordinate). Define H_A as terms whose containing support lies fully in A. Other terms are exterior-only or crossing; let C×(A) be the sum of range caps of crossing terms. Surface counting from gauge-fixed boundary gives

    0 ≤ H_cross ≤ C×(A) ≤ C_bdy |∂A|,
    C_bdy=(12L^4+8p)(6R0+1)^4.

Terms are nonnegative so every pointwise upper bound may discard crossing energy in a numerator; the same energy is explicitly paid in a denominator. Exterior-only terms cancel exactly. Choose x* with all interior non-tree links and coarse V in A identity, and arbitrary interior seeds. The full Pf dependence is kept. As in gauge-fixed boundary §6, one-link log-A_m oscillation ≤10 r_L/γ, and at most 4L^4|A| non-tree link changes give

    F_y exp(-C1|A|) ≤ A_m(x,y) ≤ F_y exp(C1|A|),
    F_y=A_m(x*,y)>0, C1=40 L^4 r_L/γ.

This holds even for arbitrary changes to seeds and V because A_m is independent of them. Uniform exterior y and no global volume factor.

## 2. Deep-face local gap and interior reset entropy

For each coarse marked face F, include its full lift K_F (R=(J+4)L) from dense_rough_marginal plus all tag primitive seed reads and complete containing supports of every original energy term in its local proof. This gives a site set S_F contained in a fixed coarse-radius R* box about F's start, independent of period and β (choose R* conservatively larger than R0+2J+12). Choose only faces with S_F⊂A. Both the original gap and overlap estimate apply without any condition on other primitive coordinates, including at branch discontinuities and actual tags. Let

    k_A(V)=#{F:S_F⊂A, chord(V_F)≥τ},
    c(τ)= min(A0_gap, τ²/(2K²))/M_*>0.

Then H_A≥c(τ) k_A(V) by summing the full local gaps; no outside term is charged. The event D_A={k_A(V)≥δ|A|} depends solely on V coordinates anchored in A, not on any other randomness or exterior. Uniform denominator trial: take every independent interior fine non-tree link and coarse link within chord ε≤min(1,a_*) of I and all interior seeds unrestricted. Tree links already I; for every internal term all its full possible reads are then near I, so dense_rough_marginal §6.3 applies to each. Since term anchor lies in A and counts there are 6L^4 fine faces and 4 coarse links per cell,

    H_A ≤ A_trial ε² |A|,
    A_trial=48L^4+2p(2C+1)^2.

The product trial base mass is ≥b_ε^{4(L^4+1)|A|}, b_ε≥ε³/(12π)>0, by actual S³ Haar. (Using the count of non-tree links instead only improves it.) Thus, omitting the common exterior-only weight,

    Q_y ≥ F_y exp[-β(A_trial ε²|A|+C_bdy|∂A|)-C1|A|]
              b_ε^{4(L^4+1)|A|},
    T_y(D_A) ≤ F_y exp[-β c(τ) δ|A|+C1|A|].

Taking their ratio uses the actual conditional scalar denominator. Write g=c(τ)δ; then for every exterior y,

    P(D_A|y) ≤ exp{[-β(g-A_trial ε²)+2C1+4(L^4+1)log(1/b_ε)]|A|
                      +β C_bdy|∂A|}.                                    (1)

Integrating y under its exact marginal leaves the SAME bound for globally normalized probabilities. No point V=I is used as a positive measure event. This differs from the existing fixed-V clean-island result because V inside A is allowed to vary, so a true near-flat interior joint trial is available for any outside V.

## 3. Complete physical source norm in a local source index set

For the actual bare W5 canonical exterior polynomial `exp E`, use exactly the physical h,ρ source radii (no auxiliary scaling). Restrict source indices to fine and coarse generators with coarse parent in a set S; this means substituting all other generators zero, not changing any random-field coefficient. Dense_rough_marginal (8),(9) gives

    ||exp E|_S||≤exp(C_src|S|)

for every compact configuration. This bound remains after the single complete rooted-H average by triangle, and does not claim read supports in S. In particular for S⊂A, the exact conditional source-weighted absolute expectation on D_A is bounded by exp(C_src |S|) times (1). It is the scalar-normalized original source moment, with all retained χ/η contacts on those indices and no change to physical source algebra. For the full unrestricted canonical polynomial there is still the extensive C_src N source price unless additional factorization is established. We do not equate a restricted source-index estimate with a connected activity estimate.

## 4. Uniform joint rough macrotiles and rooted animals

At fixed geometry, threshold τ, density δ and β, choose a finite disjoint family of coarse cubes A_i of side ℓ, with internal face support collar R* and boundary ratio ≤8/ℓ (more generally use any disjoint regions satisfying the same bound below). Such tiles can be chosen on arbitrary sufficiently large admissible periods; to obtain a full equal-size periodic tiling, restrict to periods multiples of ℓ and 4. Statement (1) holds for every tile even if the exterior has arbitrarily dense rough. Choose

    ε=min(1,a_*,sqrt(g/(8 A_trial))),
    |∂A_i|/|A_i|≤ g/(8 C_bdy),
    2C1+4(L^4+1)log(1/b_ε)+C_src ≤ β g/4.                       (2)

The boundary condition follows e.g. ℓ≥64 C_bdy/g, taking ℓ≥2R*+2. The interior count condition may of course make D_A empty if δ too large; no issue for the upper bound. Fix S any finite set of distinct tiles. D_i is measurable in its own tile's coarse coordinates alone. Its conditional upper bound holds after observing every coordinate exterior to that tile; hence for any event involving others D_j, integrate (1) against that exterior event. Repeating gives exactly

    P(∩_{i∈S}D_i) ≤ exp{-[βg/2+C_src]∑_{i∈S}|A_i|}.

Independence of posterior tiles is not asserted or needed. This coefficient uses the stronger admission in (2): the original action saves 3βg/4 after trial and boundary; after paying scalar entropy ≤βg/4−C_src it saves βg/2+C_src. Thus for S_sources=∪_{i∈S} A_i,

    E[1_{∩D_i} ||(exp E|_{S_sources})_H||] ≤ exp{−(βg/2)∑|A_i|}.   (3)

This is a statement about the actual global physical marginal integrated jointly with source factors; the outer law is exactly the original normalized full scalar measure. It also bounds the norm of the expectation by triangle. Let the adjacency graph of tiles have maximum degree Δ≥2 (e.g. equal cubes using max-distance touching: Δ≤3^4−1). Define maximal connected components of bad tiles using this graph. At a specified tile root, for each k distinct connected tiles containing the root, deterministic rooted spanning-tree traversal is a 2(k−1)-step graph walk. Distinct sets cannot have the same visit sequence, so there are at most Δ^{2(k−1)} such sets. For exact component C the event {actual component=rooted C} is a subset of ∩_{i∈C}D_i; all source index sets ∪_{i∈C}A_i can be different but each is fixed on that event. With n_min=min_i |A_i|,

    Σ_{C rooted at o, |C|≥m} E[1_{component=C} ||(exp E|_{∪_{i∈C}A_i})_H||]
        ≤ Δ^{-2} q^m/(1−q), q=Δ² exp(−β g n_min/2)<1.          (4)

For any larger native weighted support cost per tile e^{a|A_i|}, simply replace βg/2 by βg/2−a in (3),(4), requiring it positive. Use full connected macro support, not c_B(Y) for arbitrary random read supports; if paying c_B of the macro support alone, c_B(∪A_i)≤∑|A_i| by connected max-step tiles with one B-ball per site. A fixed anchor or rooted component is required; summing all components adds an appropriate volume count. The same statements for D_i conditioned at an additional fixed exterior of the whole chosen tile union follow by the identical conditioning argument.

For the original moving threshold τ=temp(x) at fixed L,J,p, g∼ const τ², take ℓ∼ const τ^-2 and ε∼ const τ. β≥u x/2 pays scalar entropy O(log x) and fixed C_src because βτ²/log x→∞ (dense_rough_marginal §6.4). Then (2) holds eventually, and βg grows, q→0. The macro side necessarily grows; no assertion at original fixed B cover or across actual changing geometry. These thick region events require positive-density deep faces well inside their tiles. Very long thin rough paths, interfaces and bad regions below this density can evade every such event. Therefore this is not a proof that all native forced components are rare enough for the existing connected-activity graph.

## 5. Missing weighted restoration supplier (why exact conditional log remains open)

An actual complete restoration would require a local deletion/repair inequality for arbitrary connected native rough components, not just macroscopic high-density tiles: roughly, a *positive* physical comparison map or conditional bounded-integral competitor with action improvement proportional to the number of paid marked faces, while the crossing invoice after repair is smaller than that improvement and entropy/source costs are controlled. Our surface inequality alone gives β C_bdy |∂A|, prior to entropy. For thin components |∂A| is comparable to |A| and g=c(τ)δ≪C_bdy, so the invoice overwhelms the saving at arbitrarily large β. Enlarging to thick tiles does not automatically help: the rough-face density falls as the fourth power of tile size for isolated or one-dimensional components, whereas the boundary/volume ratio falls only inversely. In fact a tube with O(ℓ) rough sites in ℓ^4 box gains at most O(β g ℓ) and the crude boundary costs O(β C_bdy ℓ³), hence fails more strongly on enlargement. This is a precise limitation of (1), not a negative result about physical repair. A new localized energy-improving replacement theorem or genuinely small positive integrated rough-component activity with all boundary tag and determinant costs paid would be required. Neither global dense suppression nor fixed-V same-target pressure controls that deletion map.

Even if (4) or a stronger native-component probability is proved, it concerns integrated V. The exact fixed-V normalized log obeys the true quotient Z_src(V)/Z(V), not an integrated numerator divided by the global denominator. Relative fixed-V component coefficients require a positive conditioned normalization or a controlled change of formulation/acceptance. Our events are genuinely annealed and no pointwise conclusion for arbitrary V is inferred. The physical forced-cover identity cannot be obtained by replacing its actual denominator with a sum over coarse tiles. Complete all-source weighted connected estimates require factorization or another graph supplier in addition to (3), not merely integrating local moments. No C15 closure or criterion change.

## 6. Verification scope

`WeightedRoughMacrotiles.lean` seven abstract finite numerical reductions (actual conditional ratio, repeated conditional intersection, finite exponential product, invoices, deterministic weighted-cluster bound, witness union and fine half-gap) independently compiled exit 0; all #print axioms only propext, Classical.choice, Quot.sound; no sorryAx. `verify_weighted_rough_macrotiles.py` is exact rational finite control of conditional ratios and intersections in a nonindependent cyclic law, corresponding source-weighted scalar majorants, rooted animal tails, overlapping independent noise assignments and exact full-payload factorization, and two negative controls (2844 conditional, 1044 intersection, 1044 weighted, 66 rooted, 491 witness, 5 factorization). These tests do not substitute the finite spin model for the actual SU(2) primitive law; all binding to the actual physical law and geometry is analytic above.

## 7. Native noise-driven arbitrary components and the fine-curvature split

There is an exact decomposition that is stronger than (1) for a particular class of native rough witnesses and does not use the surface invoice at all. Under the global joint law perform the Borel, fixed-(U,t) bondwise Haar change of variables

    G_b=V_b P_b(U,t)^−1,  V_b=G_b P_b(U,t).

The normalizer z_p for *each* noise coordinate is unchanged by right Haar multiplication; for each physical fine configuration the tag sum is exactly one. Consequently the full actual normalized joint law in variables (U,t,G) is the product of the full original normalized fine Wilson–Majorana law, the actual conditional tag law ℓ(U,t), and independent one-bond compact noise laws dK_β(G)=z_p^−1 exp[−βp price(G)]dHaar(G). The collection G is independent of the pair (U,t). This is not conditional independence at fixed V. The canonical bare exponent E(U) is independent of V,t, and also the full H-projected source-polynomial moment uses only the physical fine field. For any event depending ONLY on G, its moment with the entire canonical E(U) equals its probability times the original complete fine source moment, algebraically even with all exterior degrees. For a subevent also imposing actual target flags, absolute norms are bounded by the corresponding noise-only event and the same independent nonnegative source norm.

For s∈(0,2] the exact single-bond tail obeys (upper integrand on chord≥s, lower on chord<s/2)

    p_n(s)=K_β{chord(G)≥s} ≤ min(1, 96π s^−3 exp[−3βp s²/8]).         (5)

The denominator includes the actual Haar ball b_{s/2}≥(s/2)^3/(12π), and price=chord²/2. This retains the same normalizer z_p. For the original moving s=τ/8, with fixed positive p and β lower band, p_n(s)→0 at a rate exp[−const βτ²] after the O(log x) entropy price.

An actual deep face F with chord(V_F)≥τ either has at least one of its four underlying coarse bonds with chord(G_b)≥τ/8, or it has a demonstrably large local fine curvature in K_F. Indeed if all four noises are <τ/8, branch-failure case in dense_rough_marginal §6.2 gives E_f>A0_gap. Otherwise its pure-gauge-comparator bound gives

    τ ≤ 48RC sqrt(2E_f)+Σ_{four b} chord(G_b)
      < 48RC sqrt(2E_f)+τ/2,

so E_f≥τ²/[8(48RC)^2]. If K_F contains at most F_*=6(2R+1)^4 fine faces, then one of those has chord at least

    s_f(τ)=sqrt[2 min(A0_gap, τ²/(8(48RC)^2))/F_*].                 (6)

Hence the flagged face witness splits into a compact independent-noise part and a local fine-quadratic-curvature part; this is a pointwise actual source-pinned classification, not a decomposition of a signed component weight. For specified k distinct coarse faces each having a noise witness, choose one of its four bonds. Each positive coarse bond touches at most six distinct coarse oriented faces, so at least ceil(k/6) distinct G_b in any assignment. Independence and union bound give absolute event probability ≤4^k p_n(τ/8)^{ceil(k/6)}. Actual flag conditions on the faces can only reduce this bound.

Use the original touched-sites flag convention: every flagged site touches at least one deep face. Define a noise-witness site to be one touching any deep face with a noise witness. If the lattice site supports k such specified sites, each can choose an incident face (≤24 faces, conservative) and one of its four coarse underlying bonds (≤96 choices). One fixed bond can belong to at most six faces with at most four sites per face, hence is responsible for at most 24 such sites. Thus the actual event D_S that all sites of S are noise-witness sites is contained in a noise-only union of probability at most

    P(D_S) ≤ 96^|S| p_n(τ/8)^{ceil(|S|/24)}.                        (7)

No fattening or surface estimate is used. For any fixed source index set T⊂coarse sites, full canonical restricted source-weighted moment satisfies

    E[1_{D_S} ||(exp E|_T)_H||] ≤ 96^|S| p_n(τ/8)^{ceil(|S|/24)}
                                      E_fine[||(exp E|_T)_H||]
                                ≤ 96^|S| p_n(τ/8)^{ceil(|S|/24)} exp(C_src|T|).

The equality of the noise-only event's source moment follows from exact independence above; for D_S the inequality is necessary because its actual flags may also depend on U,t. The positive norm dominates each coefficient of the actual integrated source moment. For T=S or a prescribed complete support with |T|≤a|S|, combine (7) with the native connected animal count Δ≤3^4−1 and root exactly as (4), using q_noise=Δ²·96·exp(a C_src)·p_n(τ/8)^(1/24). This q_noise→0 for fixed geometry and moving τ at late β. All actual source moments use the same global scalar denominator. This gives arbitrary thickness and connectedness for the noise-witness portions; it does not require the noise witness sites exhaust the original flag component. In mixed components the remaining sites are fine-curvature witnesses within fixed range by (6); each such witness can only cover a uniformly bounded number of flagged sites, but its events under the actual fine Wilson–Majorana law are not proved to be independent or have a uniform positive local deletion bound. A native connected fine-curvature large-deviation/contour supplier for that true fine law remains the precise missing step in a weighted forced restoration. No inference to fixed-V connected log is made, even for the noise-only bound.

For a genuinely mixed native flag component C of arbitrary shape, if at least f|C| of its sites are noise-witness sites for a prescribed f∈(0,1], sum over the possible subsets of these sites (≤2^|C|). The event of a specified C with this noise fraction is bounded by (2·96)^|C| p_n(τ/8)^(f|C|/24), again with the complete canonical source index norm charged over C or |T|≤a|C|. Rooted union bound now uses q_f=Δ²·192 exp(a C_src) p_n^(f/24), which tends to zero with fixed f at the moving threshold. Thus only components dominated in site count by the local fine-curvature witnesses resist this method. In a component with at least (1−f)|C| such remaining sites, assign to each one incident deep face and then one fine plaquette of chord≥s_f(τ). The whole finite K_F geometry bounds the maximum number of sites assignable to a single fine plaquette by 4·6(2R+1)^4. This forces at least ceil((1−f)|C|/[24(2R+1)^4]) distinct actual fine curvature witnesses. A uniform joint fine law bound for specified such plaquettes, with summable dependence and complete local source decorations, would combine directly with the above noise argument to handle arbitrary thin or thick connected native coarse flags. Nothing currently proved bounds this fine event by an exponential in their count independent of the full volume.

## Independent AI review
Fresh_scope_audit independently checked both the actual joint conditional macrotiling and the native noise factorization, including actual source scope, Haar tail constant, incidence counts 24/96/192, conditioned intersections and animal summation. Seven Lean declarations independently compiled exit 0, standard axioms only; exact Python checks 2844/1044/1044/66/491/5 and two negative controls passed. Fine-curvature-driven native component invoice and fixed-V connected log remain open.
