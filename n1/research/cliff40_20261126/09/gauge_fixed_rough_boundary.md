# Root-fixed cell forest quotient and uniform conditional surface comparison on dense rough outputs

Issue #143 / draft PR #208, parent W5 (Issue #119), C15. Human operator Renko6626; OpenAI ChatGPT Dot; independent Astra derivation by astra_measure. Immediate previous science head 82e53c7b30373f8f81f652fa0cc9bf9d3e053a1c. Actual sources: October `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464` `YM/RG/{Block,Patch}.lean`, `YM/Branch/{Transport,Predict,Covariant}.lean`, Wilson Haar law; W5 `a901387556ac578738baa8c5e0c5360bcc865656` `conditional_measure/odd_ratio_and_complex_tube.md`, in particular (7),(10),(13)–(20). Uses the exact positive tagged density and compact fermion mixed oscillation from `dense_rough_raw_dobrushin.md` (same pins). No change to regulator, block map, noise, physical source projection, or actual conditional density.

**Result and scope.** At fixed actual geometry, any compact real output V (including dense deep rough), and the bare admitted mass, we construct exact independent-Haar rooted-H quotient coordinates and derive a volume-uniform surface-only comparison of their actual finite-region conditional laws, even versus a completely different exterior. In particular a far-exterior modification with a fixed intervening collar has exponentially small influence on the conditional law, without a small-coupling assumption. There is also a clean-island conditional large-deviation estimate with an explicit boundary cost, and a volume-uniform fixed-excess conditional energy-concentration theorem above the actual same-V essential minimum even for arbitrary dense rough V, including the full canonical source-weighted high-excess tail. These are fixed-V true conditional comparisons, unlike global rough marginal rarity. They are NOT a proof of uniqueness, unconditional mixing through a fluctuating collar, Dobrushin contraction, normalized connected log on arbitrary dense rough V, or C15 completion. The quotient removes the raw orbit obstruction but does not show contraction in new variables.

## 1. Exact product quotient: eliminate only the original rooted H

Each centered odd L-cell has its designated embedded coarse root o. Choose a deterministic spanning tree T_o using only fine links internal to the cell. For example connect each nonroot vertex towards o along its first nonzero centered coordinate; the max box is convex, distance to o decreases and this is a rooted tree. Across cells the trees are disjoint. Let T be their union; there is exactly one tree edge per nonembedded fine site. For each site x let h_x be the ordered fine transport from its root to x along its unique tree path, h_o=I. For each positive non-tree fine link e=(x,y) put Z_e=h_x U_e h_y^-1. Set all tree links Z_e=I. Here the action convention is the one in the original branch covariance; inverse conventions give the identical construction. Reconstruct U_e=h_x^-1 Z_e h_y on all links. This is a compact Borel bijection from the original link box to (h_x for nonroots, Z_e for non-tree edges).

Product Haar factors exactly: root trees can be enumerated parent before child. Along a positive parent-to-child edge h_child=h_parent U_e; along a negative edge h_child=h_parent U_e^-1. Conditional on already generated parents, Haar multiplication and inversion preserve Haar, so h_child is independent uniform Haar. Induction and Fubini yield independent Haar on all h. Conditional on these h, all remaining original links are independent Haar, and left/right rotations yield independent Haar Z_e. This proves exactly product Haar in the quotient, not an approximate Faddeev-Popov factor or a choice of a global axial gauge.

Represent the actual original tags using the independent seeds s as in `dense_rough_raw_dobrushin.md` §1. Its fixed-seed, same-label rooted-H invariance gives
  W_V(U,s)=W_V(Z,s).
Indeed h belongs to the original subgroup H (identity at every embedded root), and all actual predictor values and masses, Wilson and bare Pf body remain unchanged under its action. Thus the exact scalar posterior on quotient (Z,s) has independent base Haar on each non-tree link and independent uniform seeds, with exactly original density evaluated at the slice. Integrating out h has mass 1. The pure residual variable Z is a physical root-holonomy coordinate, not a remaining gauge redundancy in H.

For a canonical source payload or arbitrary bounded Borel tagged payload F(U,s), its actual posterior moment equals the quotient moment of
  F_H(Z,s)=∫_H F(h^-1·Z,s) dh,
using the independent product Haar h. In particular the entire projected canonical exterior polynomial retains the single original joint H projection, including cross terms; we do not separately project quadratic or higher atoms and do not claim unsliced charged payload is equal to its bare slice value. When a physical observable is H-invariant, no such average is needed. The construction is an integration chart for the original rooted-H quotient, not a modification of the physical Q, Wilson operator, or source norm.

## 2. Actual mixed oscillation on the slice

Assign each residual positive non-tree link to the coarse cell of its positive starting endpoint, each site seed to its coarse site, each bond seed to its positive starting site. Each coarse site anchors at most d_L=4L^4+5 such primitive coordinates. On the slice, the tree links are the fixed constant I. Varying one residual link is literally varying one original fine link with all other fine links fixed, so the actual read sets do not grow through the gauge-fixing map.

For variables i,j anchored at x,y, respectively, the compact Pfaffian-body contribution to the supremum rectangular oscillation of log W_V obeys
  δ^f_ij ≤ K_f r^(2(max(0,dist(x,y)-2))),
  K_f=max{20r_L/γ,200r_L c_γ²}, r_L=12(L^4+2),
  γ=2/[L³(L²−1)], r=1−γ²/400, c_γ=γ/[100(1−r)].
This is zero if either variable is a seed. By the source-pinned finite-link proof in raw Dobrushin §2, K_e has either both fine endpoints or its one internal cell as well; its cell support is within one coarse site of the chosen anchor. Hence the two-support separation is at least dist(x,y)-2. For d≤2 use the uniform near bound, and for d>2 the mixed perturbations are necessarily additive. No smooth branch choice enters this fermion estimate. In particular it remains valid with the full curved actual Q Gram.

Wilson and noise log potentials are local bounded terms −β price and −βp price, respectively. Choose fixed R_0 integer≥1 such that for each term labelled by a coarse anchor, all its possible residual reads and tag seed anchors lie in its coarse max-ball of radius R_0. This is possible independent of torus volume because `Patch.radius=(J+3)L`, `Block.connector` uses two such finite translated patches and L-link transport, and the Wilson face is elementary. One may take e.g. R_0=2J+12 (overestimate), including possible reads of all frame/predictor labels, not just the selected branch. There are ≤6L^4 Wilson terms and 4 noise terms anchored at each coarse site (Wilson anchor the original positive plaquette base cell; noise anchor the coarse bond start). No other scalar local potential occurs. Domination of these terms uses only price∈[0,2], including all branch discontinuities. The support diameter in anchor metric is ≤2R_0.

## 3. Exact two-exterior uniform conditional comparison

Let A be any coarse subset; let x denote all its anchored primitive coordinates, and y all others. A has internal boundary ∂A={a∈A: d(a,A^c)=1} in coarse periodic max distance. When A or A^c is empty, statements have immediate trivial versions; assume both nonempty. The everywhere-defined exact conditional on the positive product box is p_y(x)=W_V(x,y)/∫W_V(x',y)dx'. Compare any two exteriors y,y'. For every x,x', the four-term rectangle in log W_V is bounded by
  S(A) = 4β N_W^×(A) + 4βp N_P^×(A)
          + K_f d_L² Σ_{a∈A,b∉A} r^(2(max(0,d(a,b)−2))).
Here N_W^×, N_P^× count terms WITH actual possible read sets meeting both sides (if desired use any finite containing sets). A crossing term contributes at most twice its range; noncrossing contributes zero. The fermion bound follows by successive coordinate changes on each side: the rectangular difference telescopes into one rectangle per ordered cross pair of changed variables. This does not presume additivity of the full Pf log. Thus for each fixed exterior pair the range over x of log W_V(x,y)−log W_V(x,y') is ≤S(A). Integrating exp of that difference with respect to p_{y'} shows
  exp(−S(A)) ≤ p_y(x)/p_{y'}(x) ≤ exp(S(A)),
  ||p_y−p_{y'}||_TV ≤ tanh(S(A)/4).
The second, sharper formula uses exactly the sharp normalized likelihood-ratio range inequality in raw Dobrushin §3. There is no volume factor from Z(V), and no global rarity argument.

**Surface summability.** A crossing term has anchor within 3R_0 of ∂A: find an inside read a and outside read b, distance≤2R_0, choose a shortest max-step path from a to b, and let a_* be its last inside point before the first exit. The potential anchor is at most R_0+2R_0 from a_*. Hence its number of possible anchors is at most (6R_0+1)^4|∂A|, even on periodic lattices (smaller periods only decrease the upper ball count). Consequently
  N_W^× ≤ 6L^4(6R_0+1)^4|∂A|,
  N_P^× ≤ 4(6R_0+1)^4|∂A|.

For the fermion sum, choose one fixed minimal periodic signed integer representative z∈Z^4 for each relative displacement, breaking ties consistently. Let d=||z||∞ and choose a fixed (translation-invariant) deterministic max-step path of length d from 0 to z. For starts a∈A with a+z∉A, there exists a first exit step k∈{1,...,d}; the previous translated path point lies in ∂A. For each k the map from a to that boundary point is a fixed translation, hence injective on the torus. Therefore the number of such starts is at most d|∂A|. Summing by displacements,
  Σ_{a∈A,b∉A} r^(2(max(0,d(a,b)−2))) ≤ |∂A| B_r,
  B_r=Σ_{z∈Z⁴{0}} ||z||∞ r^(2(max(0,||z||∞−2)))<∞.
This is a genuine area bound for arbitrary (possibly disconnected) A, independent of side-length or exterior. B_r converges by the integer-shell count (2d+1)^4−(2d−1)^4=O(d³). Combining, put
  C_loc=(24L^4+16p)(6R_0+1)^4, C_Pf=K_f d_L² B_r.
Then S(A)≤(β C_loc+C_Pf)|∂A|.

The estimate is uniform in all actual V, not only globally likely targets. The constants depend on fixed L,J,p,γ and are intentionally crude; the comparison factor is not small at late β.

## 4. A fixed collar gives direct exponential conditional influence decay

If two exteriors agree for all anchored coordinates whose distance to A is less than D, for integer D>2R_0, no local interaction term meeting A can read a differing exterior variable. In the four-term telescope only cross pairs with b at distance ≥D from A remain. Therefore the same proof strengthens the exponent to
  S_D(A) ≤ K_f d_L² |∂A| B_r(D),
  B_r(D)=Σ_{z∈Z⁴:||z||∞≥D} ||z||∞ r^(2(max(0,||z||∞−2))).
For every fixed 0<µ<−2log r, the moment C_µ=Σ_z ||z||∞ e^(µ||z||∞) r^(2(max(0,||z||∞−2))) is finite, so B_r(D)≤C_µ e^(−µD). In particular the direct far-exterior influence is uniformly exponentially small, independent of β and target roughness, when the intervening collar is FIXED.

Equivalent conditional-dependence formulation: take disjoint anchored blocks A,C at separation≥D>2R_0 and condition on every coordinate outside A∪C. For bounded real observables F of A and G of C, with ranges osc(F),osc(G), the conditional covariance satisfies
  |Cov(F,G | outside)| ≤ (osc(F)osc(G)/4) tanh(S_{A,C}/4),
  S_{A,C}=K_f d_L² Σ_{a∈A,c∈C} r^(2(max(0,d(a,c)−2))).
Indeed all local cross terms vanish. Given the held exterior, arbitrary changes in C vary E[F|C,outside] by at most osc(F) times the TV bound. The covariance is that of this conditional mean and G, and the elementary range covariance bound follows from Cauchy-Schwarz and variance≤range²/4. The same result applies to genuine physical H-invariant observables whose slice dependences are supported on these anchored blocks. Otherwise one must track the full H projection; it is not a blanket claim about source-support locality.

This is not spontaneous spatial mixing: in the desired connected log the intervening collar is itself integrated and may mediate correlations from local Wilson or noise interactions. Averaging the conditional covariance does not bound the covariance of the two conditional means. The law of total covariance explicitly displays the unproved second term. No inference from these direct conditional bounds to finite-order actual unconditioned cumulants is made.

## 5. Exterior-independent restricted block law with a surface Radon–Nikodym cost

A useful exact comparison differs from merely changing exterior. Let H_A(x;V) be the sum of original Wilson prices and p-weighted original noise prices whose complete possible primitive read sets lie in A (one may use finite containing sets and omit ambiguous support). Terms with no variable read are constants and can be discarded. This is an actual internal local action independent of exterior, not a weakened approximate predictor. Use a deterministic exterior y_* setting all remaining residual links I, and arbitrary fixed seeds. Define the exterior-independent restricted block law
  barν_A(dx) ∝ exp(−β H_A(x;V)) f_m(Z(x,y_*)) dx.
The original global f_m anchored to exterior identity is retained, not an unjustified cell-diagonal Pfaffian. Its volume-dependent constant cancels from this ratio; divide by f_m(Z(I,y_*)) if desired. It is strictly positive.

For any actual exterior y, after removing x-independent terms, log of the unnormalized likelihood ratio of ν_A^y to barν_A consists of the negative β crossing energy and log f_m(Z(x,y))−log f_m(Z(x,y_*)). The first has range≤2β(N_W^×+p N_P^×), and the latter's range is bounded by the same cross-pair sum in §3. Hence normalized densities have exact comparison
  exp(−B_A) ≤ dν_A^y/dbarν_A ≤ exp(B_A),
  B_A=2β(N_W^×+pN_P^×)+K_f d_L² Σ_{a∈A,b∉A} r^(2(max(0,d(a,b)−2)))
      ≤ (β C_loc/2+C_Pf)|∂A|.
The corresponding TV bound is tanh(B_A/4). Expectations of any nonnegative payload depending on A alone enjoy the same two-sided multiplicative comparison. Thus the full interior fixed-V local pressure, potentially containing extensive frustration, is normalized within barν_A exactly before paying only the boundary price. No lower bound against a flat global denominator is asserted.

This supplies a rigorous interface comparison around arbitrary dense rough regions, but a boundary activity smallness or a local normalized rough block supplier would still need new estimates on barν_A. For adjacent large cells their common boundary may already cost O(β times area); absolute comparison alone is not a polymer smallness receipt.

## 6. Clean-island consequence (actual conditional rarity, not global marginal rarity)

Here is one genuinely nontrivial normalized statistical consequence. Let A be an island with every coarse target bond used in H_A exactly I. The outside V is arbitrary, possibly all deeply rough. All statements condition on every actual quotient coordinate outside A. Fix a target energy threshold e>0 per coarse site. For 0<ε≤ε_0 choose every non-tree internal variable in A within chord ε of I, tree variables already I; leave all seeds in A unrestricted. Here ε_0 depends only on L,J and cutoffs, chosen so the quantitative clean branch estimate of dense_rough_marginal §6 applies. Every term in H_A reads only these near-I coordinates. It obeys, uniformly in seeds,
  H_A ≤ A_0 ε² |A^+|,
  A_0=48L^4+2p(2C+1)^2,
where C is that packet's connector comparison constant and A^+ is the coarse R_0-neighborhood of A. The elementary count |A^+|≤(2R_0+1)^4|A| gives a fixed C_0=A_0(2R_0+1)^4. (Use exact core-term counts if better.) Choose ε=min(ε_0,1,√(e/(2C_0))). Then H_A≤ e|A|/2 on this product event. Its Haar mass is at least b_ε^(4L^4|A|), b_ε≥ε³/(12π) by the S³ Haar chart. In the anchor reference Pfaffian the difference from F_0=f_m(Z(I,y_*)) is bounded by 4L^4|A|·10r_L/γ by the one-link telescoping bound; thus F_0 exp(−C_1|A|)≤f_m≤F_0 exp(C_1|A|), C_1=40L^4 r_L/γ. The actual core action may be discontinuous, but these uniform trial bounds do not require continuity.

Consequently for the exterior-independent reference, by elementary upper and lower integrals,
  barν_A{H_A ≥ e|A|} ≤ exp{−β e|A|/2 + (2C_1+4L^4 log(1/b_ε))|A|}.
Using the exact surface comparison §5,
  ν_A^y{H_A ≥ e|A|}
       ≤ exp{−β e|A|/2 + (2C_1+4L^4 log(1/b_ε))|A|
                        +(β C_loc/2+C_Pf)|∂A|}.
All exterior fine field and seed assignments and all rough target bonds outside the internal reads are allowed. If ≥δ|A| internal fine plaquettes have chord≥τ then H_A≥δτ²|A|/2; take e=δτ²/2. At fixed δ,τ>0 choose an island with |∂A|/|A|≤e/(4C_loc), and then sufficiently large β that (2C_1+4L^4 log(1/b_ε))+C_Pf|∂A|/|A|≤β e/8. The conditional tail is ≤exp(−β e|A|/4). (A cube of increasing volume has boundary ratio O(side^-1).) For moving τ, the same explicit inequalities must be rechecked; one needs size at least order τ^-2 and entropy log(1/τ) paid by βτ². The conclusion concerns extensive local excitation in a clean island and does not assert single-defect or connected contour probabilities or absence of multiple local phases. It cannot control a genuinely dense deep target region with no such clean island.

### 6.1 Arbitrary dense rough same-V local pressure and normalized excess-energy tail

One can replace the clean-island assumption by a uniform entropy estimate at any **fixed** bulk excess e>0. This is a different statement: the core energy is compared to its own same-V minimum, which may be extensively positive on dense rough V. It does not say these rough conditional configurations become flat.

Use the same fixed complete containing support sets for every local term, independent of A, x, V; only nonvariable terms may be dropped globally. Let m_A(V)=ess inf H_A(x;V) under the independent probability base of A. For any t>0 the sublevel mass
    b_A(V,t)=base_A{H_A≤m_A(V)+t}
is strictly positive by the definition of essential infimum, with no branch continuity assumption. The exact anchored local normalizer Q_A=∫exp(−β H_A) f_m(Z(x,y_*)) dx satisfies
    F_0 exp(−β(m_A+t)−C_1|A|) b_A(V,t)
      ≤ Q_A ≤ F_0 exp(−βm_A+C_1|A|),                       (20)
where C_1=40L⁴ r_L/γ from §6. Thus for an excess threshold e|A|,
    ν_A^y{H_A≥m_A+e|A|}
      ≤ exp{−β(e|A|−t)+2C_1|A|+B_A}/b_A(V,t),             (21)
with B_A the exact crossing surface exponent in §5, and this is already true for every fixed rough V and every held exterior. We now make the near-minimum entropy in (20) volume-uniform at fixed e>0, by local tiling; relying only on positivity for the full A could not establish this.

**A small crossing invoice by shifted coarse tiles.** Let C_t=(12L⁴+8p)(2R_0+1)^4. Every internally-supported term has at least one variable anchored in A; its potential anchor is within R_0 of A. Therefore the sum of ranges of all H_A terms (Wilson range 2, noise range 2p) is at most C_t|A|. Choose an integer ℓ≥max(2R_0+1, 64 R_0 C_t/e). In each coarse periodic coordinate of period n≤ℓ use a single entire circle tile with no cut; for n>ℓ, divide into ceil(n/ℓ) contiguous intervals of length at most ℓ (the last may be shorter), then uniformly translate the cuts. Make the shifts independently for each of the four axes. Cartesian products are tiles; no lower bound on n in terms of ℓ is needed. A potential's whole read set lies within R_0 of its anchor; if that whole ball does not cross any tile cut then the potential cannot cross tiles. For any given coordinate with cuts, the probability of a cut in the 2R_0 consecutive edges from anchor−R_0 to anchor+R_0 is ≤2R_0 ceil(n/ℓ)/n≤4R_0/ℓ, and is zero on uncut coordinates. A union bound over the four coordinates makes the crossing probability ≤16R_0/ℓ. Thus the expected sum of ranges of H_A terms whose complete support lies in more than one tile is at most e|A|/4. Fix a shift with sum of ranges no greater than that expectation. In particular this holds for any disconnected A and any V, since term supports and their range caps, not their actual values, chose the shift.

Let A_i be the nonempty intersections of A with these tiles, and H_{A_i} their internal core actions using the same support convention. The original H_A is exactly ∑_i H_{A_i} plus the nonnegative crossing core action, which is pointwise ≤e|A|/4. Base measures of the A_i are independent. Write m_i(V)=ess inf H_{A_i}; then m_A(V)≥∑_i m_i(V). Discarding these nonnegative terms is not a change of physical law, merely an order bound on a trial sublevel event.

**Uniform tile entropy over arbitrary compact real target values.** For any fixed nonempty shape B contained in a tile of side ≤ℓ, the map V↦H_B is uniformly Lipschitz over x: only actual noise prices depend on V, and the original compact SU2 chord comparison gives
    |H_B(x;V)−H_B(x;V')| ≤ 2p ∑_{b internal noise term} chord(V_b V_b'^−1).
The right side depends on a finite set of local coarse target bonds. Consequently m_B(V) obeys the same bound. Let t_B=e|B|/4. The compact target box has a finite net such that for each V some net V_j satisfies sup_x |H_B(x;V)−H_B(x;V_j)|≤t_B/4 (e.g. chord sup radius e/[128 p (2R_0+1)^4], since the number of relevant noise terms is ≤4(2R_0+1)^4|B|). For that V_j,
    {H_B(x;V_j)≤m_B(V_j)+t_B/2} ⊆ {H_B(x;V)≤m_B(V)+t_B}.
Each of finitely many net sublevel masses is >0. Their minimum gives b_B(e)>0 uniformly over all compact targets for this B. The number of tile shapes B is finite at fixed ℓ. For each coordinate with period n>2ℓ+4R_0 the tile and its complete support collar can be lifted injectively along that axis and considered modulo translation. For smaller periods there are only finitely many possible n, including any actual winding identifications; retain those exact cyclic geometries and lifted tags, not a nonperiodic replacement. The original periodic frame, branch and seed rules are translation-equivariant at coarse cell shifts (fix identical tag enumerations and cell trees), so there are only finitely many actual B geometries in this comparison, independent of arbitrary torus periods. This finite-shape reduction applies to the local Wilson/noise action only; the Pfaffian is still the original global one, already bounded by rank telescoping. No global continuity of predictor branches, or uniform lower bound for their probability masses, is used. Take b(e)>0 to be the minimum of b_B(e) over these finite shapes, and at most 1. This is an existence entropy constant with generally unknown dependence on e, L,J,p and cutoffs; it is not the explicit Haar mass of a flat trial.

For each A_i require H_{A_i}≤m_i+e|A_i|/4. The product event has independent base mass ≥b(e)^(#nonempty tiles)≥b(e)^|A|, and on it
    H_A ≤ ∑_i m_i+e|A|/4+e|A|/4 ≤ m_A+e|A|/2.
We have proved the promised volume-uniform genuine same-V near-minimum entropy:
    b_A(V,e|A|/2) ≥ b(e)^|A|.                             (22)
Substituting (22), (20)–(21) yields
    F_0 exp{−β(m_A+e|A|/2)−(C_1+log(1/b(e)))|A|}
       ≤ Q_A ≤ F_0 exp{−βm_A+C_1|A|},
    ν_A^y{H_A≥m_A+e|A|}
       ≤ exp{−βe|A|/2+(2C_1+log(1/b(e)))|A|
                      +(β C_loc/2+C_Pf)|∂A|}.             (23)

For clarity, use the convention that the event is strict > if one wants e=0 excluded; (23) is valid as written for e>0. At fixed e choose |∂A|/|A|≤e/(4C_loc) and β sufficiently large, e.g. βe/8≥2C_1+log(1/b(e))+C_Pf, to get the actual uniform excess-energy conditional tail ≤exp(−β e|A|/4), including dense rough V. All constants are independent of volume and V with the stated fixed geometry and fixed e; arbitrary allowed torus periods, any disconnected A and every held exterior are allowed. This result uses same-V local pressure exactly and not the globally rare-output argument. It supplies a robust low-temperature *energy* concentration only, not concentration near a unique minimizer or any spatial mixing of minimizing configurations. There may be many low-energy components, and no current proof controls their relative conditional weights or source cumulants. Since b(e) has no quantitative small-e rate, no moving e→0 schedule is inferred from (23). The fixed clean-island estimate above has a separately quantified small-threshold entropy.

### 6.2 Full actual fixed-V conditional, including absolute complete source payload

Take A to be the entire lattice with N coarse sites. The crossing and surface terms vanish exactly, y is empty and barν_A is ν_V itself on the rooted quotient, the original actual positive tagged posterior at a fixed V. H_A is simply the original joint scalar Wilson-plus-noise energy, modulo any dropped primitive-independent constants (both its value and essential inf shift equally). Then (23) gives for every real compact V, including the everywhere-flagged dense quaternion field,
    ν_V{H≥essinf H(·;V)+eN}
       ≤ exp{N[−βe/2+2C_1+log(1/b(e))]}.                  (24)
This is a same-V normalized statement in the actual physical conditional, not an average over output V or a globally normalized rarity. In the same regime the actual scalar fixed-V normalizer (including the deterministic penaltyZ factors if desired) obeys (23)'s two-sided comparison to the true same-V essential energy minimum with a finite entropy per volume. The all-tag fine marginal also inherits any H-invariant event depending only on fine U; (24) itself is the actual joint tagged energy event.

For the complete original canonical source polynomial restricted to source generators whose sites have coarse parents in A, the deterministic coefficient norm bound from dense_rough_marginal §5, equation (9), gives
    ||exp E|_A||_{h,ρ} ≤ exp(C_src |A|),
at fixed admitted physical radii h,ρ and fixed geometry. Indeed the same block row count starts only at cells in A (restricting the other matrix index to A can only reduce the absolute sum), with the same summable inverse kernel factor; the full H-projected moment obeys the same bound by averaging the exact compact gauge-rotated kernels. This is a source-index restriction, not an assertion that its random-field read support is A; coefficients can still depend on every fine variable. Multiplication by the event in (23), the norm triangle, and the same deterministic bound yield
    || E_{ν_A^y}[1_{H_A≥m_A+e|A|} (exp E|_A)_H] ||_{h,ρ}
       ≤ exp{−βe|A|/2+(2C_1+log(1/b(e))+C_src)|A|
                       +(β C_loc/2+C_Pf)|∂A|}.            (25)
In particular A=entire lattice is the full projected canonical source moment on the actual same-V high-excess-energy event with the explicit scalar normalizer already paid. In particular the full same-V posterior also satisfies E_{ν_V}[1_event ||exp E||]≤exp{N[−βe/2+2C_1+log(1/b(e))+C_src]}; if βe/4≥2C_1+log(1/b(e))+C_src the right side is at most exp(−β e N/4), including the full joint H-projected payload by triangle. This is an absolute restricted-event coefficient majorant with an extensive source factor that is dominated by βe at late β for fixed e,h,ρ. It controls neither the normalized connected source logarithm of the low-energy sector nor the correlations between its modes. It uses no change to the physical radii and no independent projection of individual source atoms.

## 7. Remaining bottleneck

This construction removes the raw local gauge-variable obstruction without adding any regulator or independent posterior tags. It rigorously separates actual normalized rough internal pressures from boundary interactions and proves quasilocal direct conditioning and uniform fixed-excess conditional energy tails at arbitrary V. The boundary invoice grows at late β, and the physical local normalized rough sector may itself have multiple competing low-energy modes. The needed all-V fixed-V connected log bounds involve correlations propagated THROUGH such fluctuating regions; they do not follow from a surface pressure comparison or the existence of the root-fixed quotient. A new physical coercivity/mixing or exact strong rough-component resummation is still required. No mathematical counterexample to that stronger task is supplied here. No new G entry, route/score/criterion change or Issue #146 takeover is proposed.

## 8. Finite verification and limits

`GaugeFixedBoundary.lean` independently compiled exit 0 against Lean 4.36.0/Mathlib v4.36.0. Five declarations `first_exit_card`, `row_telescope`, `rectangle_telescope`, `normalized_ratio_bounds`, `tail_exponent` print only propext, Classical.choice, Quot.sound; no sorryAx. These prove the abstract injection bound, exact double rectangle telescope, normalized positive-ratio comparison, and clean-island exponent reserves. The SU2 Haar change of variables, concrete read support, original matrix estimates and covariance/integral binding remain written analysis.

`python3 -I -B verify_gauge_fixed_boundary.py` exact finite tests: noncommutative Q8 forest-coordinate bijection and counting-measure factorization, first-exit/cross-cut weighted surface counts for periodic dimensions, rational rectangular telescopes and positive normalized ratio bounds (32768, 522, 49, 196 checks respectively), plus 1365 exact shifted periodic-cut probability tests (short final tile/uncut coordinate included) and 100 exact arbitrary nonnegative finite product tile energy/sublevel tests on disconnected sets. It does not substitute Q8 for SU2 in any physical claim.

Independent astra_exact derived the finite entropy reductions and separately checked §6.1 (fixed support, periodic cut, essential inf and same-target local denominator). `BlockEntropy.lean` adds six compiled declarations, using only propext, Classical.choice, Quot.sound: crossing_shift_exists, crossing_invoice, near_minimum_net, tile_sublevel, tile_product_entropy, normalized_excess_tail. Root replay both Lean files exit0 (11 declarations, no sorryAx). Root exact Python replay exit0 all listed cases. Independent fresh_scope_audit re-read the actual October rooted-H gauge and seed covariance, checked exact Haar tree induction, mixed-Pf support and decay, conditional surface and held-collar bounds, local restricted same-V reference, clean island constants, shifted periodic tiling with arbitrary disconnected A and finite compact target nets including small-period winding shapes, no assumption of uniform b(e→0), and actual full H-projected absolute source charge without LocalOn overclaim. PASS at declared scope, same-family AI review, not external human refereeing. The physical measure/geometry, tiling entropy compactness and complete source estimates are written analytic proof, not entirely Lean formalized.
