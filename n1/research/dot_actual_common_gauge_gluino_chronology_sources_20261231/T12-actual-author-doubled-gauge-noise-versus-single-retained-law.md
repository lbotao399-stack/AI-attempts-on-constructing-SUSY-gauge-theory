# Literal doubled author block noise is not the old single retained noise

Pins author ef5a9e726da30d9cb0538ff7c4d457f5913cb20f, upstream 986dd35e0c0c930b90b0cd5886fb066ff7126be0. This is a concrete conditional-law distinction, not a new obstacle to the correctness of the author's own original source construction. Do not infer the exact author Step12 from the earlier single-grid chronological source by an unsupported identification.

## 1. Actual same-tag product noise

Paper/Flow.lean Ladder.blockStep integrates T.density β W.1 V.1, with actual gauge Pane twice the spin side at every stage, and separately the true Fock forest mean. YM/RG/Block.lean StepData.density is the sum over actual t of likelihood(U,t)*noise(β,prediction(U,t),V); chosen states the likelihood sums to one. At fixed U,t write Q=prediction(U,t). The actual StepData.noise is the product over **all** physical stored output gauge bonds e of penaltyZ(β,G)^−1 penaltyWeight(β,V(e)Q(e)^−1). It is a law relative to product probability Haar, not a density on only retained spin links. The actual pressure kernel penalty parameter κ is fixed in S.kernel. Section YM/Gauge/MatrixGroup.price and YM/CF/Matter/Rep.group give in the physical SU(2) defining representation exactly price(g)=1−Re tr(g)/2. Thus each residual Z_e=V(e)Q(e)^−1 is independent, with probability law

μ_c(dz) = exp(c t(z)) / ∫ exp(c t) · dHaar(z), t(z)=Re tr(z)/2, c=βκ.

The common exp(−c) cancels once in its normalized one-link density. This statement is conditional on the *same* selected tag; we do not assert unconditional independent residuals after marginalizing t and changing Q. It follows directly from the literal noise product and right Haar invariance; StepData.noise_mass is its special constant-test consequence.

A small actual author-native source candidate ActualAuthorDoubledNoiseProduct432.lean uses the exact donor YM.RG.Block and proves the complete finite product identity for residual real tests A_e:
∫ noise(β,Q,V) ∏_e A_e(V(e)Q(e)^−1) dprior(V)
 = ∏_e ∫ penaltyZ(β,G)^−1 penaltyWeight(β,z) A_e(z) dHaar(z).
It is the existing physical product Haar Fubini and measurePreserving_mul_right, not a new generic noise law. Its second theorem gives the exact relative two-link product in the actual gauge group:
(V(e)V(e'))(Q(e)Q(e'))^−1
= Z_e [Q(e)Z_e' Q(e)^−1].
The order is important: the second residual is conjugated by the actual predictor at the first physical half.

Actual Paper.Index.node_is and links_is identify the physical odd node and the exact two stored adjacent edges needed for a retained link. They identify the group coordinates and local link product, not the probability law. On More n=2n with n≥1 these two edges are distinct: their stored start differs by one in a period of at least two. The law μ_c is invariant under conjugation by any actual Q(e) because t is trace and Haar bi-invariant. The independent residuals therefore give the convolution law μ_c*μ_c for this relative retained product. No independence across arbitrary overlapping read supports is inferred; only the two different stored edge noises at fixed U,t.

## 2. A strictly different moment at finite coupling

Let a(c)=∫ t(z) μ_c(dz). For c>0, 0<a(c)<1. The symmetry z↦−z of Haar rewrites the numerator as ∫ t(z)sinh(c t(z)) dHaar(z)>0, since t is a nontrivial continuous real function and Haar has full support. Strict upper bound follows from t≤1 and t<1 on a nonempty open set with positive mass. By centrality the matrix integral of z is a scalar times identity: it commutes with the diagonal phase matrices and an offdiagonal SU(2) matrix, hence all offdiagonals vanish and both diagonals agree. Inversion invariance gives that scalar real, or use real trace on SU(2). It equals a(c). Independence and finite matrix multiplication imply E under μ_c*μ_c of matrix = a(c)^2 I. Consequently its normalized fundamental trace is a(c)^2, strictly different from a(c) for a single retained-link noise with the same positive κ.

Even replacing the one-link κ by a different fixed positive κ' does not give exact equality of this family for an interval of β. Haar on SU(2) is the uniform unit quaternion 3-sphere; symmetry among the four coordinates gives E_Haar t²=1/4, E_Haar t=0. The function a(c) is real analytic for all real c (compact integral of exp(ct) and strictly positive denominator), and a(c)=c/4+O(c³) near zero (odd numerator, even denominator). Thus a(βκ)^2 begins at order β², whereas a(βκ') begins at order β. Equality on any open interval of β would extend along the connected real line by the identity theorem and contradict this Taylor coefficient. This excludes a fixed rescaling of the penalty as an exact two-link-to-single-link replacement law. It does not exclude a true, separately established conditional transport with nontrivial effective action or a β-dependent matching of one selected moment; neither is an equality of full law supplied by this calculation.

## 3. Correct interpretation for T12

Original hard2+ordinary source studied previously combines the initial deterministic hard two with one soft penalty to the ordinary retained gauge side M; later ordinary steps act on gauge and spin at that same retained site grid. The actual author history retains the doubled gauge lattice and uses one soft noise on each raw doubled bond at every stage, with true Fock averaging on spin sites. Therefore even the projected hard-link output of one selected author gauge noise step is not the single soft noise of the earlier ordinary source. No inference of exact all-stage History, SiteCost, IncX, Fits, or Certified.cost from this earlier price is permitted. This is compatible with equal universal one-loop coefficients and our previous mathematical source comparison. The actual author original doubled recurrence needs its own exact source verification, already claimed by the source chain in the companion PressB/Pane crosswalk; this note neither disproves it nor increases the score.

Source pins SHA256:
Paper/Flow 4e295f9758b71dce2fdc487d5cd5164354cc53dec0bad136c77ffbe22d2d6d6c; Paper/Index 95f41eefa79f8a2681f6f769f6fdf6c2486a50118cb834dff4c37d6a982d96f9.
YM/RG/Block cbd2ec894d5c7429e565d47039ff2db228498837b94a13e5d0f5420222bdd0db; YM/Gauge/MatrixGroup dfa5f7411b6482cfe2544a58677ecabf9e484b390520736ca0a18daf8dd006cb; YM/CF/Matter/Rep 4433138827fe428d13425c301da2ff00a125324fe80f96a44be34db337882cab.

Native candidate ActualAuthorDoubledNoiseProduct432.lean SHA 02b3c24de712b2de8f96af1ec6281ed8a0f7a85f8105cad9cc555eb899c12b1f. Source-only. Exact local import closure of YM.RG.Block: 13 local source modules, 7 existing local objects, six absent in dependency-first order YM.Space.Configurations, YM.Lattice.Scale, YM.Wilson.Law, YM.RG.Patch, YM.RG.Measurable, YM.RG.Block. This is a feasible narrow replay target for the literal normalized author local finite operation, unlike the entire Step12 closure. Full moment/convolution argument above is mathematical, not claimed native until its actual integration and SU(2) scalar moment identities replay.
