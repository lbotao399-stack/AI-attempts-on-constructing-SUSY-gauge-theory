# Root-fixed Haar projection, complete source slicing and exact regrouping

Task #143 (cliff40-09), Wilson–Majorana / C15. Human operator: Renko6626. Author: OpenAI ChatGPT Dot; separate same-family AI mathematical review and exact-algebra review. Continuation of draft PR #208 at science head `265d7a1a76c83834d080b5f7e3a5c0c17534108c`, unchanged main input `fbff43738c1be9307ca4ab90b6ad1d73aeedc163`. All additions in task's designated 09 directory.

**Result.** The scalar GaugeInvariant condition of the existing October push-column lemma is not necessary for an exact source-aware forest/sector slice. The existing root-fixed Forest.pack suffices after **joint** Haar projection of the complete physical numerator. We prove the exact sector identity with unchanged tags, denominator and scalar cut-charge; an exact compatible-gas regrouping for joint projection; and a sharp local canonical source-radius comparison for the bare F=I family. This addresses a structural obstruction from scalar Regular without assuming that the post-projection root-covariant tensor coefficients satisfy that stronger clause. It is not a complete conditional-chart or C15 closure.

## 1. The actual root-fixed subgroup and gauge kernel

Use the October archive at `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`, with the declared StepData S, ratio embed, physical branches and tag arrays. At each finite fine lattice let H be the product of SU(2) factors at the sites other than the embedded coarse roots; at each root a gauge transformation in H is identity. Equip H with product probability Haar. The actual Forest F has one root per coarse block, with F.fold_root independent of the free links.

In `YM/Tree/Cut.lean`, Forest.pack requires the following, not full gauge invariance:

    ∀ k : Site f → G.El, (∀ i, k (g.embed i)=1) →
      ∀ U, F_input (Lattice.gauge k U)=F_input U.

It then gives exact equality of the full Haar integral and the probability-Haar integral of F_input on Forest.drape. No conditional independence of chart links is required. Forest.pushing and the convenience theorem Output.push_columns in `YM/Push/SECTOR_MEASURE/Output.lean` instead assume full GaugeInvariant. We use pack directly, not those stronger lemmas applied to an inadmissible input.

For each original tag array k, the tagged kernel is invariant under H at fixed V. This is proved term-by-term inside StepData.covary in `YM/Branch/Covariant.lean` (likelihood equality and individual predictor/noise factors). To see the direct mechanism from `YM/RG/Patch.lean` and `YM/RG/Block.lean`: under a fine transformation l, an anchored frame transforms to l(center) frame(x) l(x)^(-1). This holds for the normalized axial fallback by telescoping; for the minimizing branch, the transformation bijects the anchored minimizers and uniqueness in Branches identifies the selected frame. All usesMin and axialCost/eligible tests are unchanged by conjugation, so the site tag mass is unchanged. The connector therefore transforms only at the embedded coarse endpoints. The predictor minimization objective is invariant under the corresponding left-right translations of both connector and candidate; uniqueness gives the transformed best predictor, and the fallback is the connector value at the same tag. Thus predictorMass is unchanged. For l∈H the predictor itself is unchanged. Each physical likelihood and each noise factor at fixed V is invariant without permuting tags. The same reasoning applies if V is varied in the original ordered coarse chart: fixing coarse endpoints keeps prediction unchanged, and all original ordered noise derivatives remain root-fixed invariant. The scalar body rho_k f_k is assumed gauge invariant and integrable, as required by the original exact block. In the bare Gaussian case it is invariant by Pfaffian covariance and the original normalized pin; positivity and boundedness follow in the pinned bare mass domain.

## 2. Exact source-aware forest and sector identity

Let A be the complete finite even joint Grassmann coefficient algebra, with original retained, fine and other stipulated source variables, or an absolutely summable complete extension for which all operations below are integrable. For the specific sharp norm bound below the fine family is F=I, with four spin groups of three adjoint color generators per site. Keep all original tags, including any spectator tags on which H acts trivially. The coefficient representation of H is denoted T(l), chosen with the appropriate dual convention on physical sources; it is induced by the direct product local adjoint action (the adjoint and its dual are equivalent orthogonally). If the physical numerator polynomial N(U,k;V) is gauge covariant, then N(l·U,k;V)=T(l)N(U,k;V) for l∈H, by covariance of the original sources, kinetic/Q operators and contacts. Define

    Pi_H a := ∫_H T(l)a dl.

Pi_H is a fixed linear map independent of U,V,k, the chart and derivative marks. It projects onto H-invariants. If the original source family has a different representation, use the actual T, rather than declaring extra sources trivial. For general non-equivariant input one can still define its orbit-averaged function, but the constant coefficient projector formula needs covariance.

For each tag k set W_k(U,V)=rho_k(U) f_k(U) taggedKernel(S,beta,k,U,V). With the obvious distinct uses of k for the RG scale and the tag, Haar invariance under l∈H, invariance of W_k, and Fubini give

    ∫ W_k(U,V) N(U,k;V) dU
      = ∫ W_k(U,V) Pi_H N(U,k;V) dU
      = ∫ W_k(F.drape a,V) Pi_H N(F.drape a,k;V) d(F.order)(a).     (1)

The first identity is group averaging of the COMPLETE numerator (including any products or marked exponential); it is not a replacement of the physical source family. The second identity uses Forest.pack on the full invariant fixed-V integrand and the actual probability Haar. For finite bounded integrands all integrations are ordinary finite-dimensional Bochner integrals; for infinite source families require the original absolute coefficient summability and dominated Fubini assumptions before applying it. Do not infer slice integrability from an arbitrary restriction to a measure-zero slice. Here it follows for bounded bare payloads by a direct envelope; more generally the two-sided Haar change of variables in Output.drape_integrable applies with its full-gauge invariance use replaced by the root-fixed clause (fold_root), or a separately proved slice envelope.

In the rooted gauge, sources at embedded coarse sites, including retained chi, remain as their original tensors: no averaging at the coarse roots. In particular it would be incorrect to project over the full fine gauge group holding V fixed. The vanishing of a charged non-singlet under (1) is a consequence of the physical integral at fixed V, not a truncation of the input.

Use the original Allocation D and Stores A of `YM/Push/SECTOR_MEASURE/Decompose.lean`. Its bill is a nonnegative scalar partition of unity at each slice and tag. Apply Allocation.partitions (valid for general complete vector codomain with integrable components) to the right side of (1). With C_A(N;V) the resulting intact sector column, the exact normalized polynomial is

    E(N;V) = [∑_A C_A(N;V)] / [∑_A C_A(1;V)].                        (2)

Assume the actual common denominator Z(V)=∑_A C_A(1;V)>0 for the real body (and nonzero on any complex marked germ where a normalized quotient is claimed), and integrability at each V under consideration. Neither follows from covariance alone. The bare positive gapped scalar body and strictly positive summed kernel supply the real denominator. The denominator is the same modified scalar body, not separately normalized per tag or sector. The tag sum uses counting and the noise retains its own probability-Haar prefactor. For marked noise and sources, apply (1) to the actual marked integrand; the denominator at the same coarse marks gives the normalized response. Alive-zero tags remain zero. The result is coefficientwise exact for every V under the declared Branches and integrability conditions.

One further quantitative consequence at the sector level is available, conditional on the SAME modified body admitting a scalar lawful Rep R with R.eval=rho_k f_k exactly, R.beta=the actual beta≥0, Presented.Fits and the corresponding actual PointCharge/Funds. Do not replace this assumption by positivity. From `YM/Push/SECTOR_MEASURE/Presented.lean` use_gap, and `Oriented.lean` turn_charge (arbitrary nonnegative integrable g depending on tag and slice), each coefficient c of the projected source numerator has

    C_A(c;V) = sieve(V) D.column_A( exposed(R) * enters * (Pi_H N)_c ),

    |C_A(c;V)| ≤ sieve(V) earn_A
              D.column_A( |exposed(R)| * leaves * |(Pi_H N)_c| ).    (3)

All terms are on the same actual slice, tags and V. This is triangle inequality in the complete (finite) coefficient space followed by turn_charge with g=|exposed| |(Pi_H N)_c|; scalar factors are real/nonnegative where required by the source lemma, and sieve is positive. The coefficient integrability/envelopes must hold. The factor earn_A is exactly the original scalar cut-sector charge, not a new tensor penalty. One can sum (3) at the stipulated source-radius weights; no projection of the body, independent tag assumption, new allocation, or hidden absolute-value normalization is used. This buys the exact tensor sector transfer under the real scalar supplier. Equation (3) is a real fixed-mark VALUE bound; it does not assert differentiated or complex bounds for the bill or the cut price, or establish all the later connected chart estimates.

## 3. A sharp local canonical comparison (F=I)

The physical bare linear fine source family has 12 generators per site, four spin slots each with three color coordinates. Assume within each spin/site adjoint multiplet the original radii are equal (they can otherwise vary by slot/site); if the original radii differ within a multiplet, a separate comparison is required. Orthogonal local adjoint actions preserve occupation numbers (r_1,...,r_4), 0≤r_i≤3. Exterior degree zero and three are trivial reps. Degrees one and two are the vector rep, the latter identified by Hodge star, a signed permutation of the canonical exterior basis. Hence each occupation block reduces, up to signed basis permutation, to k active vector factors, where k counts r_i∈{1,2} and k≤4.

Here is an elementary proof of the invariant basis in these tensor powers. Invariance under coordinate half-turns flipping two signs forces counts of the three colors in any nonzero component to have equal parity. For k=1 none survive; for k=2 only equal pairs, and signed determinant-one coordinate permutations give the common diagonal delta. For k=3 each color occurs once; the same signed permutations force epsilon antisymmetry. For k=4 only four equal indices or two pairs survive. The signed permutations reduce these to one value A for all-equal and three pair-pattern values B,C,D. A rotation sending e1 to (e1+e2)/sqrt(2) gives by multilinearity A=(2A+2(B+C+D))/4 and hence A=B+C+D. Thus exactly three independent delta-pairings span the invariants. Conversely each specified tensor (delta, epsilon, or product of two deltas) is SO(3)-invariant. This argument applies to SU(2) adjoint by surjectivity onto SO(3).

Haar averaging an orthogonal representation is the orthogonal projection onto its invariants: the group law gives invariance/idempotence and inversion of Haar gives self-adjointness. In the canonical coefficient l1 norm the operator norms for active k=0,1,2,3 are 1,0,1,1. For the four-active case, index the 81 rows by (a,b,c,d)∈{1,2,3}^4 and let M have the three delta-pairing columns. Its Gram has diagonal 9 and off-diagonal 3, with inverse (1/6)I - (1/30)J. The projection is M Gram^(-1) M^T. If r(i) is the binary row of M, then

    P_ij = [5 r(i)·r(j) - |r(i)|_1 |r(j)|_1]/30.

There are three all-equal rows (r=111), eighteen two-pair rows (six per pairing, r with one 1), and sixty zero rows. The all-equal row's absolute sum is [3*6 + 18*2]/30=54/30=9/5. A single-pair row's sum is [3*2+6*4+12*1]/30=42/30=7/5. Symmetry gives the same column sums. The exact sharp canonical l1 norm is **9/5**, not 1; this is an obstruction to an unqualified canonical radius contraction.

Let xi=(9/5)^(1/4). Each occupation with four active factors has total source degree n≥4. All others have norm≤1. Hence

    |Pi_H N|_(h,rho) ≤ |N|_(h,xi*rho_internal),                       (4)

where only root-fixed internal fine source radii are inflated on the RHS; retained and embedded-root radii, spectator tags and all physical coefficients are unchanged. The norm bound uses the tensor product of the local projections; costs multiply by occupied sites, never by total volume. This works also for W5's ordering of the coefficient sum OUTSIDE its Healthy supremum: a fixed column of each local projection has weighted absolute sum at most the claimed radius factor, so for each coefficient function apply triangle inequality BEFORE taking the supremum and sum the fixed column bounds. The same argument works for each original ordered derivative since the constant projector commutes with it. Hard flags are invariant and their original mask/read support is not differentiated. This uniform common internal radius multiplier is sharp: choose r_i=1 in all four slots and the all-equal-color canonical basis vector (a maximizing column), of degree exactly four. This proves a comparison, not that the actual original budget is paid at the slightly larger radius.

An alternative with no radius cost is a sitewise gauge-isometric projective exterior norm (such as the invariant norm studied in PR #205), since Haar averages of isometries are contractions. Transferring this alternative into the original canonical October coefficient and radius budgets remains a distinct comparison; it is not assumed merely because (4) holds.

## 4. Projection is not multiplicative; exact projected gas regrouping

One cannot project each marked activity separately. Two gauge-charged linear factors at the same internal site in distinct spin/source multiplets can have invariant product: common Haar sends e1⊗e1 to delta/3, while separately averaging kills both. In an even Grassmann polynomial attach distinct odd spectator tags to make each factor even; their joint projection remains nonzero with its correct exterior sign. Thus this is a genuine source-level obstruction even when using an invariant scalar body.

Let the preconditional finite compatible gas have even activities w_i and complete physical supports X_i with original symmetric reflexive conflict relation R (conflict implies overlap of physical supports). Each w_i has a fixed set H_i of internal fine sites at which its source variables may transform; include these sites in X_i and fix H_i independently of the Taylor coefficients. Assume local coefficient functions on X_i and original source actions as above. Extra labels with no internal sources have H_i empty. Keep actual algebraic label conflicts exactly, not asserting that physical overlap forces a conflict.

For every original compatible nonempty connected subset C of labels, with connectedness tested by H_i∩H_j≠empty among distinct labels, define a superlabel

    u_C = Pi_H (∏_{i∈C} w_i),    X_C=∪_{i∈C}X_i,    H_C=∪_{i∈C}H_i.

Singletons are included even if H_i empty. Two distinct superlabels conflict if they contain a common original label, any pair of constituent labels conflict under R, or their H_C intersect. Equal superlabels conflict by reflexivity. All conflicts imply actual X-support overlap; the support is fixed and contains all constituent reads including inspected masks. For the finite alphabet,

    Pi_H Gas(R,w) = Gas(R_super,u).                                  (5)

Proof: an original compatible family D has one and only one decomposition into connected components for the H-overlap graph. Components are compatible superlabels: they are distinct and have disjoint H-support, and no constituent original conflict. Conversely any compatible superlabel family gives an original compatible union with exactly those H-components. Since the local Haar representations are independent *over sites* of H, projection of the product over components factors as the product of their joint projections; even parity avoids intercomponent exterior signs. This is not a factorization of the conditional gauge law: the coefficient functions can depend on common gauge-link variables and these are held fixed during Pi_H. No illegal factorwise projection is taken within a component. Each coefficient of the original gas survives exactly as prescribed by (5). If an extracted reference factor carries internal charged source variables, it must be included in the joint projection/regrouping; one cannot project the gas separately and multiply an independently projected reference unless its H-triviality or the required factorization is proved. Fixed source supports give the same statement when introducing arbitrary finite mark variables/tags with their original order and weights.

## 5. Explicit rooted price for the new superlabels

Here use the original W5 support and jet prices at the inflated input radius of (4), or a proved invariant exterior norm with the same submultiplicative and Haar-contraction properties. Let b_i≥0 be the coefficientwise local jet majorants at a common anchor bound before shifting anchors. For the value-only bound suppose all supports are nonempty, a>=0, gamma>0, and

    sup_x ∑_{i:x∈X_i} b_i exp((a+delta) coverNumber(B,X_i)) ≤ gamma,
    q = 4(2B+1)^4 gamma/delta < 1,  delta>0.

These are precisely the positive inputs of W5 `gauge/complete_grassmann_cluster_bounds.md` equations (17),(22)–(26) at pin 8014ee... . They are conditional prices, not estimates of an actual chart yet. By (4) and submultiplicativity, |u_C| at original source radius is bounded by ∏ b_i; for connected C the cover of the union costs at most the sum of constituent covers. A connected subset has at least one spanning tree and all its H-overlaps are X-overlaps. To sum subsets hitting x, replace each size j+1 subset by ordered tuples divided by (j+1)!, choose a hitting root (at most j+1 choices), and bound its connected indicator by the number of rooted spanning trees. Inherited W5 (22)–(24) pays the child factor with the delta reserve and counts parent maps: j! * binomial(2j,j) ≤ j! 4^j. This is a positive bound, needing no signed Ursell cancellation. Exactly as its (26), with the original input price, it follows that

    sup_x ∑_{C:x∈X_C, |C|≥m} exp(a coverNumber(B,X_C)) |u_C|
          ≤ gamma q^(m-1)/(1-q), m≥1.                               (6)

For ordered derivatives at a common output anchor, use the W5 unshuffle and anchor transfer (11)–(12) with an independently allocated additional reserve epsilon>0 on the input support exponent a+delta+epsilon. This multiplies the bound (6) by (2B+1)^(4 power order) * (power order)!/epsilon^(power order). The constant projector commutes with every ordered derivative; it neither differentiates nor shrinks hard masks. If using inspected enlarged supports, charge their actual covers before applying this estimate. Countable alphabets require absolute weighted convergence, and the finitary theorem then passes to the joint projection via bounded linearity (at the paid radius). Do not infer an unrestricted mark analytic domain from finite-order jets.

The new superlabels are still **preconditional** activities or activities on the exact forest slice. The actual correlated gauge integration has not become an independent product. Thus (5),(6) solve the source-overlap regrouping and projector pricing, but not the postintegration gas identity of #144 (2).

### Marked price and the interface to #144

To make the estimate composable, pay a distinct regrouping reserve delta_H>0 and keep #144's downstream tree reserve delta_C>0 untouched. Use a=the downstream support exponent plus delta_C, with an additional epsilon for anchor transfer if needed. Let K_B=(2B+1)^4, c_H=4K_B/delta_H. For each input Taylor coefficient use the complete weighted Hit majorant gamma_alpha at the inflated internal source radius, and define the nonnegative formal series Gamma=∑_alpha gamma_alpha z^alpha. Apply (6)'s positive tree proof to coefficients BEFORE evaluation: all operations (sums, products, absolute projector majorants) have nonnegative coefficient comparisons. Thus the output coefficient prices are bounded by those of

    Gamma/(1-c_H Gamma),

for c_H gamma_0<1 and degrees/radii with normal convergence. In particular for one Schur mark s and one coarse score mark t, at zero marks,

    gamma'_0 <= gamma_0/(1-c_H gamma_0),
    gamma'_s <= gamma_s/(1-c_H gamma_0)^2,
    gamma'_t <= gamma_t/(1-c_H gamma_0)^2,
    gamma'_{st} <= gamma_{st}/(1-c_H gamma_0)^2
                   +2 c_H gamma_s gamma_t/(1-c_H gamma_0)^3.

The mixed input coefficient is kept, not silently set to zero. For the entire positive-order budget gamma_+=Gamma(z)-gamma_0 at chosen nonnegative mark radii, if both gamma_0,gamma_+ <= delta_H/(16 K_B), the output unmarked price is <=(4/3) gamma_0 and additional marked price is <=(8/3) gamma_+, by exact subtraction of the two fractions. Consequently sufficient preconditional allocations for the numerical threshold in #144's CONTINUE and its local logarithm theorem are

    gamma_0 <= min(delta_H/(16 K_B), 3 delta_C/(64 K_B)),
    gamma_+ <= min(delta_H/(16 K_B), 3 delta_C/(128 K_B)).

These make each projected preconditional price <=delta_C/(16 K_B). This is NOT a proof that these prices survive the actual remaining chart integration; the downstream threshold refers to postintegration activities. If ordered anchor factors are used, pay them in these prices before comparison. The exact retained Gaussian/reference coupling is not assigned to a small gamma_0 merely by bookkeeping. The companion #142 large-field handoff warns that charging the entire retained Gaussian as a small interaction already violates its smallness test at a flat configuration. Thus low reference matching remains an independent quantitative obligation. See #144 science pin 0e175ed47901ee45e0e6d9fbf9d54a6476915191 (CONTINUE.md) and #142 handoff comment 7169243367.

## 6. Current dependency and next physical estimate

- The root-fixed gauge restriction of the old push-column equality is now paid exactly by (1),(2); (3) lifts the same scalar cut charge to complete projected numerator coefficients if the actual scalar representation and envelopes exist. The projection is not an excuse to discard source coefficients or average the embedded roots.
- The sharp local price (4) and the regrouped compatible gas (5),(6) give a quantitative conditional input for source-marked payloads. The actual #208 near cubic price must next be re-evaluated at the inflated internal source radius, with the original support/derivative reserves and actual changing calendar. The low-degree reference, generated nonlinear input, and arbitrary other source representation remain to be paid.
- The remaining chart obstruction is now more precise: use the actual tensor sector identity to extend the analytic scalar Regular/Intake estimates to the residual coarse-root representations (or a proved equivalent covariant allocation), match all low Taylor coefficients/reference paths, and prove the joint forced restoration in the actual measure and postintegration connected activity identity. No numerical bound based on positivity or isolated finite samples replaces this. C15 and #143 remain open; no score or criterion changes.

## 7. Executed verification and review scope

`python3 -I -B verify_haar_projection.py` (SymPy 1.14.0): exact Gram/inverse and all 81 row sums; independent Lie-generator rational rank test for k=0..4 gives invariant dimensions 1,0,1,1,3; exact radius inequality checked for all 256 local occupations; negative control for common vs separate Haar. `python3 -I -B verify_projected_gas.py`: exhaustive 4096 pairs of four-label overlap/conflict graphs (all eligible subsets and partitions), unique compatible superlabel decomposition; exact two-even-factor Grassmann sign and joint-projection negative control; exact symbolic mixed coefficient of the marked regrouping majorant. Finite tests, not proof of the full infinite-volume model.

`HaarProjectionPrice.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles using kernel `decide` for all 81 column numerator sums ≤54, sharp column 0=54, and order-power lemma. `#print axioms` reports propext only for the two finite enumerations and propext, Classical.choice, Quot.sound for the real power lemma. No sorryAx or native_decide axiom. This formalizes the rational arithmetic certificate, not the complete Haar, forest, or cluster proof or their integration into October's 4.32 library.

Independent internal AI mathematical reviewer read the pinned Forest.pack, Output.push_columns, Allocation.partitions, and support cover declarations and confirmed root-fixed projection and compatible regrouping conditional arguments; specifically required not using unchanged push_columns for root-covariant coefficients, and required equal radii per adjoint multiplet/explicit coefficient-sup price. The final review also checked the term-by-term tagged covariance in Branch/Covariant and the original nonnegative real scalar turn_charge hypotheses. A further fresh-context mathematical reviewer independently checked Forest.pack, StepData.covary, Allocation.partitions, Presented.use_gap and Oriented.turn_charge, requiring explicit denominator positivity/nonzero marked germ, cover exponents and the joint treatment of charged extracted reference factors. It independently reran both Python scripts and Lean, all exit zero. Independent exact-algebra reviewer derived the elementary invariant-tensor bases and ran the rational matrix verification. These are separate same-family AI reviews, not external human refereeing. The earlier PR208 near reference theorem and checks are unchanged.
