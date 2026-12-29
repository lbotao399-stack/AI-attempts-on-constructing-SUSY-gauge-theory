# Exact original source for SurfaceRemainders (947local, Dec 29)

Scope: mathematical source registration, not a Lean compilation or H1 award. Main inspected at 23bc73daf504f91b74137eb1b1e4b64bc7bdd6c0. The precise recipient is XuGap.SurfaceRemainders in mass_gap_formal_20261227/XuGap/SurfaceRemainders.lean, passed to NativeSchwartz.gap_from_finite_angular_tests in mass_gap_h1_native_point_transfer_20261228/FiniteAngularGap.lean. Primary Energy f372b946… §1 (1),(4),(5), §6 (20) and vacuum paragraph; primary Expansion d30933e9051322c756825cefb24e514532ac7276 Thm1 and (26); Operators 5fdc4007b02847b5bae766d53876d553a19fee4e Thm2/3. Use the actual common one-PolynomialRows table of Native-CircleInputs-1397-actual-one-PolynomialRows-covariance-moments-WilsonIdentity-original-source-947local-dec29.md (SHA9e1952ca…). Same selected e=0 sector, same augmented common label quotient and actual physical chart; no independent fit or nonspatial fiber OPE norm.

## 1. The exact one-pair statement

Write X=halfSite ω, ω0=0, unit norm, so 2 spaceVector X=ω and X≠0. For a,b common labels in the same finite kept full-copy TensorWindow, put

  P_ab(r,ω,c) = C.linePair physicalUnit X (-X) a b r c,
  L_ab(t,ω) = O.value a b (1,A.eval ω) t.

Here O=T.table.extend A.read is the SAME #1397 table, t=-log r. Primary (5) uses the physical ordered product at +rX and -rX; this is distance r, not 2r. Primary uncentered local sum is ω_common(A_r)·1 + centered O(D_r^eq); the scalar and centering constants MUST remain in L_ab after augmentation; do not recenter in sector.

The literal source relation sufficient for the whole recipient is

  ∃m,B,δ>0, t0, ∀t≥t0, ∀ω spatial unit, ∀basis a,b,
    ∃D_ab(t,ω), ‖D_ab‖≤B e^{-δt} ∧
    ∀c>0, P_ab(e^{-t},ω,c) - C.full (L_ab(t,ω)) c
          = J.restore m D_ab(t,ω) c.       (P)

Only one finite basis of the actual kept input window is needed. Mixed parities cancel or split by actual parity. All required slots s, F.rayCurrent u, F.oneForm(spaceVector X) z, Y.primitive u X lie in this window by the FULL-copy roster construction. Their coefficient norm is bounded on the compact spatial unit sphere and normalized u,z (spinRay u 0 = 1 is unit norm); in particular even if this uniformity is omitted, theorem SurfaceRemainders allows m,B,δ per direction and word. Finite sums still suffice.

## 2. Original Energy yields (P), including actual chart pair read

Primary (4) fixes the weighted form on the dense common heat range by actual original Wightman points at e=0 (explicit §6). (5) bounds its two-sided weight (1+H)^-m with exponent δ=varpi+1−barσ−ε′. Choose a single varpi ≥ max pair total degree, ε′=1/4, so δ≥3/4. By (20), the *same* covariant local coefficients, including the scalar, satisfy (5); previous finite reconstruction can change by at most O(r^δ) in the same finite output norm, and one increases m to accommodate its finitely many weighted point fields by (6). Alternatively, use primary continuous D_r directly and its compact average before decomposing into polynomial orbit harmonics. No arbitrary coefficient fit from merely sampled Euclidean equalities.

Exact physical chart bridge: actualFaithfulChart in main mass_gap_actual_fz_chart_circle_helpers_replay_20261229/ActualFaithfulChart.lean supplies sample on all compact tests via true real/imaginary decomposition and chosen representative with mkQ equality. For this chart, C.part p is the compressed actual origin form of the same tagged parity label. The definition C.full sums the two actual parts. At physicalUnit=1 (ChartMotion), C.pair_eq (ChartPair) is literally J.atPair 1 positions of those same C.full operators. PointApprox constructs the actual original real compact bump sequence for each of the two labels, with radius tending zero. FieldApprox.paired (PairedApprox) gives the norm limit at *every real cut* of the actual two displaced smeared CoreField.product corners in true order, since choose bump radius < distance/16 and positive disjoint time window. CoreField.product.act is original ordered graph-domain product, not product of two operators independently compressed at the final cut. ChartPair.pair_sum expands four parity pairs linearly; no new label needed.

To identify this limit with primary (4), use the actual same reconstructed Wightman matrix distributions of Operators Thm2/3; the spacelike point restriction in Energy §6 is the continuous boundary near each positive separation (same distribution, no contact singularity). Test on vectors in range P_c (all in the smooth domain). The above norm-convergent smeared products have matrix limit the physical ordered spacelike form. Equivalently use first smaller spectral cut or heat-range matrix elements and density, with finite weighted bound providing continuity. For the local term, C.full is the original same point form by MultipletChart.weak uniqueness. Thus restoring (1+H)^-m R (1+H)^-m between P_c(1+H)^m on both sides gives literal equality (P), by JointSpectrum.restore_eq. Original §6 explicitly keeps common ω and centered O even in fibers. There is no substitution of a fitted finite pairSlice for a continuum product.

Remaining formal source binding: exact record proof that the ContinuumFields form/read/smear in the selected original sector are those of Operators and Energy (the chart above is only conditional on K,A,L0 actual designated labels); the original theorem's heat-matrix distribution extension to the literal selected spectral-cut form must be imported as an actual theorem, not inferred from the fields' covariance axioms. This is stronger than abstract MultipletChart.sample. The only needed comparison is the equality of these two matrix limits of the same ordered product, not an unproved separate norm estimate. Primary Energy is itself conditional on its cited construction/November inputs.

### Uniform sector selection

Apply common operator norm bound to the countable finite roster and a countable dense set of (r,ω) in rational positive annuli of the spatial sphere; the common decomposable operator bound passes to almost every selected sector. Extend by original (6) on annuli to all (r,ω): derivative in each spatial position is a sum of products with one actual derivative label; finite enlarged roster and compact shape with distance ≥ r_min supply weighted two-sided derivative bound, by integrating heat estimate against the two inverse-power Laplace weights (increase m). This is the same argument as primary §6 radius derivative, now along smooth coordinate chart arcs on S²; finite atlases cover sphere. In a fiber, actual compressed linePair continuity also follows from its original smooth separated product construction. Coefficients continuous in all positions by (26)/(20). For each fixed cut c, the restored bound holds on the dense parameters and extends by continuity of physical linePair and C.full. To avoid any uncountable c null-set selection, use actual decomposable bounded weighted remainder on the dense parameters and the identity at every c by operator equality; alternatively check positive integers and use spectral coherence. No time-direction fiber norm, no assumption about absence of atoms. This yields one selected sector for all actual SurfaceRemainders rays, not fiber chosen separately after ray.

## 3. Exact CutRemainder and three combinations

Official CutRemainder C M K is ∃ m b δ, δ>0, eventually t→∞, ∀n natural, ‖J.dampedCut m (C.residual M K t) n‖≤b exp(-δt). By DampLift, dampedCut m reads the single cut c=1+n and applies lower m. DampKernel.lower_restore gives

   lower m (restore m D c)=compressed (J.cut c) D,

whose norm ≤ ‖D‖ by contraction. Therefore (P) directly gives this bound with *no* factor depending on n, not merely ||cut residual|| ≤ B(1+n)^(2m) r^δ with an unspecified order. Since all finite basis orders can be raised by contractions, expand each actual input label linearly and sum norms; for a fixed direction R_ab can be chosen by classical choice (or the original weighted error) and the needed block sum is exact.

The official definitions in LineWords/LogMotion/RadialDirections/RadialTable/WilsonSheet then give precisely:

  gradient: M(c,-t)= r(P_vs−P_sv), K(t)=r(L_vs−L_sv),
    D=r(D_vs−D_sv), ‖D‖≤2B' r^{δ+1};
    v=F.oneForm (spaceVector X) (spinUnit i).

  current: M(c,-t)=P_as+P_sa, K=L_as+L_sa,
    D=D_as+D_sa, ‖D‖≤2B' r^δ; a=F.rayCurrent u.

  curl: M(c,-t)=r(P_bs−P_sb + P_va+P_av),
    K=r(L_bs−L_sb + L_va+L_av), D same four signs,
    ‖D‖≤4B' r^{δ+1};
    v=F.oneForm (spaceVector X) (conj u),
    b=Y.primitive u X.

Here P evaluated at r,ω,c; L,D evaluated at t,ω. All three formulas use the same ordered table. In particular two odd terms have *plus* sign (the order in chart is fixed +X then −X; the graded reversal is already in LineWords.lineM). N and M acquire ONE radius factor exp(-t); current has NONE. The velocities depend on X not rX. For common δ use r≤1. Thus exact SurfaceRemainders.gradient/current/curl from (P) via linearity of restore, dampedCut and full. No derivative of short-distance coefficient error or asymptotic term.

## 4. Local integrability and germ representatives

WilsonTable.integrable is ∀j,t≥0, IntervalIntegrable (O.c j) 0 t. Primary canonical coefficients are continuous on positive radii ≤r0 (Expansion (26), Energy §6). In the finite radial germ basis choose actual representatives on one common tail after all linear identities stabilize. Extend each scalar continuously to finite inward times by clamping t to t0≥0. This preserves all eventual identities (FP, sampleMeasurements, CutRemainder), termwise coefficient covariance (which is in the constant op basis), and gives local_c by continuity on every compact [0,t]. This is not claiming the primary approximate relation for early radii. The official ShortExpansion.near is explicitly eventual, and RecoveredWord/WeightedRay reconstruct the early interval from actual AnnularCuts (continuity and local growth of the original point products); hence no independent early physical radial fit or arbitrary truncation of the actual radial integral. The actual R over early radii corrects any chosen coefficient representative. A basis change in radial germs does not change actual finite mean because real-compatible FinitePart respects eventual equality.

Conclusion: (P) is the strongest compact typed-shaped original relation; primary Energy mathematically supplies its bound and sector selection; existing faithful chart, true corner approximation and source Wightman identification supply the equality when the actual ContinuumSector is registered. Given those actual construction inputs, all four fields of SurfaceRemainders follow for the same #1397 table and all rays. Remaining Lean work is registration of original Energy theorem and same ordered point product read in the actual selected sector, and a tiny direct assembly using existing equations. This is not a new abstract energy hypothesis (and not a proof from just the current #1397 finite sample assertions). No official H1/A2/B3 increment or U1 strict ξ claim.

## Independent review and exact safe matrix bridge addendum (945)
945 narrow ACCEPT, with the following precision: ordinary Wightman distribution restriction alone does not automatically test arbitrary smooth cut vectors. Use the independently accepted buffered exterior-word analytic neighborhood, original normalized physical bump weak limit on these actual exterior words, and fixed-separation uniform PairCost for the same bumps at every internal integer band. The actual two-sided heat sandwich then makes the double band sum absolutely convergent uniformly (each polynomial band growth is dominated by the exponential weights). Termwise norm convergence on cuts and dominated heat series give the bounded heat-sandwich limit of the chart pair. On the original heat-buffered dense word tests, this limit equals the original Energy(4) primary form by the original physical Wightman point restriction and bump normalization. By heat-form uniqueness/density this identifies the heat sandwich; on each actual fixed cut undo heat by the bounded P_c e^{sH} on either side. This is the safe actual same-field chart pair equality in §2, not a claim that arbitrary smooth vectors have analytic continuation merely by smoothness. Need the original buffered exterior-word analytic theorem as part of actual source registration. The three CutRemainder inequalities, radius factors, common table, dense parameter extension and early clamped germs with actual annular correction were independently ACCEPTED as stated. No Lean or score.
