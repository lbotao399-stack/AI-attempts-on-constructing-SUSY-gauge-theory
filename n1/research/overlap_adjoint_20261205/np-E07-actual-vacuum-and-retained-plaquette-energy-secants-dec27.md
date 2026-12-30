# Actual same-lattice plaquette action bound from the exact vacuum scalar and axial-tree upper bound

Signed Dot research lane, December 27, 2026. Research-only, no grade. This is an actual normalized massless gauge bound, not the conditional grade-2 moment conjecture. Pins Startup 71c4234fcddd2237c65bbe7ace0651e1700e4e4d (1); Words 72170af7001bbbb355ebe1409d7f09eb4df5b1f1 (2); spectral mass a810a09999f758d7e4cd4db668409fff03e6bf27 §§2–4; gauge weight b488… (w≤w(1)); Reset 24c9d1a2838b102f244d857bf10b0a29ab61f043 (7); Integration 6733e4b85872a5f19ef58c725d7b51242c4d2bd8 (3),(5); Common c07cdcd69795530093b3566ba10ce8640ca61923 (3); Reflection beb174559c379ad9e4ffc9b8e89671e49aeee1ba (10); Retained 59e21bc5fe4d4585840a014a9160bcfbcc16b8d2 (1),(2), Variation 12bdbf486f0432f8c14c37b4f4e2107536bf0b27 (1).

## 1. Exact reduced vacuum lower bound

Let V=V_N=n_N^4, β the actual physical bare Wilson coefficient (β_first−2κ at startup), x_N=y and a_p=2−Tr U_p≥0. Same fixed microscopic lattice, all-axis AP spin, original massless half overlap D independent of β, smooth collar w(U) independent of β. Define the reduced finite vacuum
  Zred_N(b)=∫[dU] exp[−(b/2)Σ_p a_p] ∏_p w(U_p)/w(1) Pf(CD(U)).
The unmodified original vacuum is (e^b w(1))^{6V} times this reduction. Pf(CD) is nonnegative at mass zero and ≤1 by the exact polynomial of spectral_mass §§2–3 (the antiunitary proof applies unchanged to all real AP seam signs). Strict integrated positivity at fitted b=β holds by Common. Haar is probability; 0≤w/w(1)≤1. The support is independent of b. This is not a change of the physical normalized gauge law; the removed scalar is exactly constant on configurations.

Startup(1) is an exact identity of full kets for the reduced gauge product; its empty word is Pf(CD) by Words(2). Thus in the scalar recursion, after removing the same one bare vacuum constant on both Z and u_N, the top scalar is u_N=0. There is no further volume-dependent free fermion factor hidden in the normalized microscopic ket. Reset(7) says exactly
 u_s−u_{s+1}=−|E_s| log Z_{β_{s+1}α} + N_nt log[(2π/β_{s+1})^{3/2} j(0)]
               −(1/2)log det A_flat + log λ_z(1,1)+Σ_short c_i,
where |E_s|=4V_s, N_nt=(3L^4+1)V_s. The bond normalization Z_{bα} is between fixed positive multiples of b^-3/2 at real b and fixed stiffness (Reset after (7)); the flat cut precision and inverse are bounded at each fixed ratio, so the determinant term is bounded by C'_j V_s, allowing the ratio-dependent dimension factors. The Gram/wave logarithm and short constant sum have bounded sums per site by Reset(7) and Integration(5)'s estimates; their bound uses fixed-ratio constants and actual small regular norms, no extra log β factor. Therefore the explicit logβ coefficient is exactly
  −(3/2)(N_nt−|E_s|)=−(9/2)(V_{s+1}−V_s),
and
  u_s−u_{s+1}=−(9/2)(V_{s+1}−V_s) log β_{s+1}+r_s,
  |r_s|≤C'_j V_s.                                                (1)
The physical bare collar shift remains in the top relation; all fitted β_s are ≤C y by the actual trajectory/Stationary bounds and β~y. The possible difference log β_s−log β is bounded above by a fixed constant, enough for a lower bound. No RG claim for b=β/2.

By Integration(3) all these finitely many fixed-ratio remainder constants at a given stage satisfy C'_j≤(1+loglog x_s)^{1/10} after the common delays; the original proof permits adding this finite list before placing the schedule. Since V_s/V_N≤3^{-4(N−s)}, Σ_s |r_s|≤C V_N(1+loglog y)^{1/10}. Summing (1), using Common(3) in the same reduced units and V_0≤V_N, gives
 log Zred_N(β) ≥ −(9/2)(V_N−V_0) log β − C V_N (1+loglog y)^{1/10}.      (2)
Even the weaker Integration(5) scalar estimate alone would give log Zred≥−C V_N(1+log y)(1+loglog y)^.1; (2) keeps the exact leading entropy coefficient. No lower bound on Pf pointwise.

## 2. Matching upper bound at half the bare β; axial tree integration

For any b≥1, drop the Pf and collar factors (each nonnegative ≤1) and bound the pure gauge integral of exp[−(b/2)Σ a_p]. Exact gauge invariance and Haar probability permit axial spanning-tree gauge: along direction 1 set all nonwrapping links to identity at each transverse site; on the x1=0 slice perform the corresponding tree gauge recursively in remaining directions. This uses V−1 tree links and leaves 3V+1 non-tree links in dimension 4. The standard tree change of variables can be proved by successive root-to-leaf site gauge rotations, each Haar multiplication measure-preserving; the original integral over tree-coordinate gauge rotations is one. Only the gauge upper bound uses it, not charged source observables.

In dimension d on an n^d equal-sided periodic torus, select actual distinct plaquettes and integrate non-tree link variables in this order:
(i) leave all links in directions j>1 held. The direction-1 boundary wrap links U_1(n−1,x_perp) form n^{d−1} variables. Select a spanning tree of the transverse (d−1)-torus, and for each edge choose its actual boundary 1j plaquette. Integrate wrap variables in leaf-to-root order, except the single root wrap. Each selected plaquette contains current leaf wrap variable once and its parent wrap plus held transverse links. Other selected boundary plaquettes no longer contain the leaf after children are integrated. Exactly n^{d−1}−1 such integrals; after deleting these factors the remaining selected interior plaquettes read no direction-1 wrap link at all.
(ii) For each j>1 and each transverse coordinate, integrate U_j(x1>0) in decreasing x1 order by the interior 1j plaquettes joining adjacent x1 slices. They have direction-1 links in the tree (identity) and contain the current variable once and its lower-x1 neighbor once; any j link has distinct site/direction index, and different j families read only their own j variables plus tree links. Exactly (d−1)(n^d−n^{d−1}) such integrals. The selected boundary plaquettes have already been integrated away, so their transverse links need not be retained. Remaining variables on x1=0 carry only the chosen lower-dimensional gauge tree and its plaquettes.
(iii) Repeat on that slice. Dimension 1 has no plaquettes, so count C_d=n^{d−1}−1+(d−1)(n^d−n^{d−1})+C_{d−1}=(d−1)(n^d−1). In dimension4 this is 3(V−1) actual distinct plaquettes. The residual four global non-tree variables need not be constrained: probability Haar integrates them to one.

Before this procedure drop every unselected plaquette factor, bounded by one. At each integration the selected plaquette containing the leaf is a left/right translate of that single group variable or its inverse. Haar integral is exactly I_b=∫_SU2 exp[−(b/2)(2−Tr U)] dU regardless of held links. Thus the pure gauge upper bound is I_b^{3(V−1)}. The SU(2) class angle has density (2/π)sin²θ on [0,π]; 2−Tr U=2(1−cosθ)≥c θ², sin²θ≤θ², so I_b≤C b^-3/2. This gives
 log Zred_N(β/2) ≤ −(9/2)(V−1) log β + C V.                     (3)
No use of an approximate gaussian determinant, gauge fixing Jacobian, or a thermodynamic limit. Same finite lattice for (2),(3); Pf and collar dropped only in the upper bound.

## 3. Convex secant and arbitrary fixed plaquette

Set F(b)=log Zred_N(b). Positivity and compact integration on the same b-independent support imply convexity by Hölder (or F''=Var(Σ a_p)/4), and F'(b)=−E_b[Σ a_p]/2. At the actual fitted positive β,
 F'(β)≥2[F(β)−F(β/2)]/β.
From (2),(3), −F(β)+F(β/2) ≤ C V (1+loglog y)^.1 + (9/2)(1−V_0)logβ; the latter can be discarded for V_0≥1 (or use harmless O(log β)). Consequently
 E_β Σ_p a_p ≤ C V (1+loglog y)^{1/10}/y.
Original physical normalized gauge probability is invariant under every microscopic translation and the proper signed axis permutations (all-axis AP is invariant up to the exact seam gauge/spin frame). Pf(CD) is conjugation-invariant under these maps, collar and Wilson factors invariant, and each of six unordered plane orientations is equivalent by a proper permutation. Hence every elementary plaquette has the same expected a_p. We obtain on the actual fitted selected sequence, fixed d beyond onsets,
  E_β[2−Tr U_p] ≤ C (1+loglog y)^{1/10}/y                         (4)
uniformly over arbitrary p. This is near-sharp weak action scale up to the stipulated delay factor. No source-dependent normalization or derivative of a moving fitted trajectory entered. If one does not separate the leading scalar (1), the weaker O(log y (loglog y)^.1/y) estimate follows by F(β/2)≤0 and Integration(5) alone.

## 4. Retained positive complete-line analogue and its exact scope

At fixed retained t, define H_t(U,draws)=||T_empty,t||, as in Joint Variation §1. By Retained(1) with no microscopic slots, this norm is P_t(empty), an exact positive complete-line evaluation; no absolute signed source denominator. Pointwise H_t≥Pf(CD) because its empty output coefficient is precisely that Pfaffian by the original centered row definition and Words(2). Also H_t≤2^{6V_t} uniformly in N at fixed t,d: the original microscopic ket is unit norm, the actual composed B_t has norm ≤1 (Reflection §4 actual box+wave factors contract), so each ordered output coefficient is bounded by the Gram/product norm ≤1, and there are at most 2^{12V_t} such coefficients. Any more precise norm bound is unnecessary.

Keep the entire actual conditional history law (probability kernels at the fitted β, choices fixed) independent of the new scalar test variable b. Define
 Zret_t(b)=∫[dU] exp[−(b/2)Σ a_p] ∏ w/w(1) E_{hist at actual β}[H_t(U,draws)].
This is positive convex log partition in b, not an alternative physical fitted history. Its value at actual β is exactly the numerator of the original total variation ||ρ_t||, using the original raw vacuum denominator; Variation(1) gives Zret_t(β)/Zred(β)≤C_{t,d}, and pointwise empty coefficient gives ≥1. At β/2 we can use H_t≤2^{6V_t} in the same triangular pure-gauge bound (3); the extra log constant is fixed t,d. Applying the same secant inequality yields
  (1/Zred_N(β)) ∫ Σ_p a_p H_t dμ_red ≤ C_{t,d} V_N (1+loglog y)^.1 / y.      (5)
Here dμ_red includes original reduced gauge weight and actual history probabilities, with no change in normalization. This is a genuine positive retained coefficient energy estimate (and controls arbitrary signed evaluations dominated by H_t with fixed norm). It requires no inverse Pfaffian on zero-mode strata.

For an individual fixed plaquette in this retained measure, (5) alone does NOT give (4): the fixed auxiliary blocking grid and retained test break fine translations. It DOES give (4) for the exact microscopic-translation/axis-averaged retained norm measure, by averaging the numerator and using (5), and for any actual weighted sum Σ_p b_p a_p with deterministic b_p≥0 and max b_p≤C m/V_N, giving ≤C_{t,d} m (loglog y)^.1/y. In particular if source roots are summed with a_N^4 and each detour face appears at most C m times (a translated/bounded-incidence path family), (5) yields the same source-weighted bound for arbitrary bounded retained signed coefficient. Arbitrary site-dependent measuring paths may all read one fixed plaquette, violating this incidence bound; a separate local marked free-energy comparison is then needed. No inference that all original fixed retained spin observations share the microscopic invariance of the physical scalar marginal.

## 5. Research scope and thin-path consequence

A second independent same-model-family mathematical pass accepted Sections 1–4, including the axial-tree count, the exact vacuum entropy coefficient, and the restriction to averaged or bounded-incidence retained reads. No external-family review is claimed.

For an elementary SU(2) plaquette, the normalized adjoint-character scalar is s_p=1-4a_p/3+a_p²/3, with a_p=2-Tr U_p. On a sufficiently small collar 0<s_p≤1; the actual unweighted estimate (4) gives E|1-∏_{p∈A}s_p|≤C|A|(1+loglog y)^.1/y for a fixed finite plaquette collection. The same estimate for the unnormalized retained insertion holds under the bounded-incidence condition of Section 4, with the corresponding retained norm bound. This concerns scalar products of elementary plaquette characters, not arbitrary open marked Wilson graphs. It is not a uniform control of physical bare elementary mixed spin contacts, and it does not prove E07.2 or modify any grade.
