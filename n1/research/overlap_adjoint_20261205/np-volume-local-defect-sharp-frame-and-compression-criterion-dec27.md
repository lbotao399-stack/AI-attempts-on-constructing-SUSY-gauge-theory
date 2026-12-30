# Sharp local defect frame criterion and relative compression counterexample

Dec27 UTC, /root/np_coefficient_rg. Research-only. Exact finite quaternionic occupied/source algebra used by the original AP overlap construction. This does not assert every algebraic model below is realized by an admissible Wilson gauge configuration. Companion corrected-ket conditional lower and oblique local determinant notes.

## 1. Exact source-saturated minor coherence on a decomposable history

Let reference neutral occupied plane E have complex rank r, quaternionic structure, plus projection A=P_+E (orthonormal E columns) square invertible. Let charge-four occupied E' have complex rank r−4, A'=P_+E' injective. Denote by K' an orthonormal complex four-frame of ker(A'^*) preserving quaternionic pairing, hence quaternionic rank 2. Then [V,K'] is a unitary plus frame, V=A'(A'^*A')^{-1/2}. For two orthogonal normalized quaternionic plus lines u,v (each contributes u,Ju or v,Jv), put U=[u,Ju,v,Jv]. Direct block triangular determinant gives

 |det(P_+[E',U])|/|det A|
 = [sqrt det(A'^*A')/|det A|] |det(K'^* U)|.

The first factor T is the full relative occupied compression; the second equals det_M(K'^* P_U K'), using complex determinant of 4×4 and Moore determinant of quaternionic 2×2 PSD. This equation also fixes the precise power: no extra square or square-root of the relative T. If A' loses rank, every such saturated amplitude is zero.

For any orthonormal quaternionic coordinate lines in a local plus subspace J, set K_i=K'^*P_i K', PSD quaternion rank≤1. For rank2 Moore determinant D(H)=1/2[(tr_H H)^2−tr_H(H²)], so

 Σ_{i<j in J} det_M(K_i+K_j)=det_M(K'^*P_JK').

This is exact Cauchy–Binet, without Pfaffian phase choices. For disjoint separated J1,J2, sum i∈J1,j∈J2 equals
 M(K_1,K_2)=tr_H K_1 tr_H K_2−tr_H(K_1K_2),
 K_a=K'^*P_{J_a}K'.
For positive matrices, this is nonnegative. It is strictly positive iff both K_a nonzero and their ranges are not contained in a common quaternionic line (including full rank case). If one range is full rank, strictly positive provided other nonzero. If K_a≥δ_a I, M≥2δ_1δ_2. This is a direct quantitative local source visibility test. With nonnegative profile coefficients, replace projections by weighted local positive operators. Actual raw two distinct centered pure-chiral mass sources have these sums with their prescribed normalization/engineering, per prior fixed-period bridge; at a single decomposable coarse reference the result applies to its mass insertion only, not automatically corrected integrated ket.

Thus the total separated source relative amplitude for a decomposable history with a finite set of local coordinate-line pairs is precisely T times M. No-common-zero for this family is equivalent to T>0 and M>0. Uniform lower is implied by T≥c_T,M≥c_M; no geometric information about A' merely from a gap of the Hermitian Wilson sign kernel ensures T lower.

## 2. Exact finite-mode counterexample to inferring a relative margin from index and projector locality

Use a quaternionic plus space with orthonormal e1,e2,e3 and corresponding minus f1,f2,f3; arbitrary spectator quaternionic lines may be appended unchanged. Old E spans all e lines (A=I), new E'_ε has only the line w=εe3+sqrt(1−ε²)f3, with 0<ε<1 (spectators unchanged). Rank deficit is exactly two quaternionic lines, and A' is injective for every ε>0. K' is the fixed span of e1,e2, in two disjoint local source regions. Source visibility M=1 for these two lines. The relative saturation is nevertheless exactly ε². Both projectors are confined to the same fixed active finite core, their trace-class difference is uniformly bounded, and the flattened Hermitian signs I−2P_E and I−2P_E' have fixed spectral gap 1. At ε=0 all pure plus-saturated amplitudes vanish due to an opposite occupied direction; approaching it suppresses them arbitrarily strongly, even with perfect hole visibility. Appending arbitrarily many unchanged exterior lines preserves every statement. This is an exact counterexample within the finite CAR/occupied-source algebra, not a claim that these projectors are produced by the actual coupled gauge cone. It proves that locality, finite rank, Hermitian sign gap, fixed relative index and pointwise minimal kernel alone cannot imply a uniform volume margin. Actual allowed-exterior compactness must avoid such common-zero approach or use a different core family that repairs it.

## 3. Sharp finite-dimensional boundary-frame statement for corrected exterior

After a genuine finite-mode corrected-gluing reduction, let v be the old local neutral vector, w_θ the local pure-mass-saturated defect vectors including their positive scalar price and local source normalization, and Λ the remaining exterior linear covector. Keep the exact original assigned packing requirements; this representation is not supplied merely by regular CAR cocycle locality. Let family θ have a normalized replacement measure σ on open admissible cores. Put

 D=∫ |w_θ><w_θ| dσ(θ), PSD.

Then for arbitrary Λ the sharp quadratic inequality

 ∫ |Λ(w_θ)|² dσ ≥ c |Λ(v)|²

holds for c>0 iff v∈ran D (finite dimensions), with largest c=1/<v,D^+ v> (nonzero v). Proof: if v has a component in ker D choose Λ its dual; otherwise weighted Cauchy–Schwarz with D^{-1/2}v, and equality Λ represented by D^+v. For continuous families and σ positive on every allowable local open neighborhood, ran D=span{w_θ}; compact common exterior parameters with a uniform lower nonzero singular value on the needed range imply a uniform c, but variable rank or tending zero singular values prevent that inference.

The actual original pure same-chiral scalar integrates amplitudes (not squared arbitrary exterior matrix elements). The exact L1 inequality is

 ∫ |Λ(w_θ)| dσ ≥ c_1 |Λ(v)|.

By finite-dimensional convex duality it holds iff v belongs to span{w_θ}, and best c_1 is reciprocal of the minimum dilatation placing v in the closed balanced convex body of vectors ∫ f(θ)w_θ dσ with |f|≤1. In particular a finite frame reconstructing v=∫ f w with ||f||_∞≤C yields the required inequality directly with c_1≥1/C. For bounded continuous w one explicit reconstruction is f(θ)=<w_θ,D^+v> (consistent complex inner product), with ||f||∞≤sup||w_θ|| ||D^+v||. Thus a uniform local frame condition supplies precisely the L1 ratio used by the earlier Fubini conditional-probability theorem. A mere quadratic margin without bounded reconstruction is not enough when exterior covector norms diverge.

If Λ is restricted to actual compatible exterior covectors and Λ(w_θ)≥0 (as after exact original microscopic averaging, not signed packing coefficients), define their closed positive cone C. The sharp necessary and sufficient criterion on this cone is ̅w−c v∈C^*, where ̅w=∫w_θ dσ and real pairings are used. This follows immediately from definition of dual cone; it can be weaker than universal span. In particular a physically constrained cone could prove volume margin even if full arbitrary Λ span fails. Conversely, a family of compatible exterior states Λ_j normalized Λ_j(v)=1 with Λ_j(̅w)→0 disproves any uniform ratio for that chosen family. Positive finite-volume amplitude or raw coarse finite-energy does not rule out this sequence.

## 4. Remaining actual supplier

Actual previous accepted local surgery provides admissible collar, index shift, trace-class/coarse spectral locality, finite-energy for auxiliary raw links and exact fixed-period positivity with corrected local mass columns. Missing is a local finite family of **actual** (full corrected) saturated defect vectors, preserving original edge/tag law and assigned far packing, satisfying a uniform reconstruction of old neutral ket against the physical exterior cone. Alternatively prove directly T and separated M lower on a positive old probability set in compatible microscopic decomposable histories and a bounded local replacement kernel, then Fubini avoids corrected packing. Neither known. No infinite-volume ξ or intrinsic κ correction follows. This criterion and counterexample identify collapse of relative plus-compression or boundary-frame angle, not overlap Hermitian sign gap, as the mathematically relevant obstruction.

Signed /root/np_coefficient_rg.

## 5. Analytic extended-occupation path criterion (finite reference level)

This gives a potentially useful way around direct uniform plus-compression gap, but requires a new actual gauge controllability supplier. Let H(t;b) be a real-analytic finite Hermitian quaternionic Wilson kernel along a local core-deformation path, exterior b fixed. Suppose at t=0 the negative spectral subspace has quaternionic rank n and its plus compression is nonsingular. Suppose for all t in a connected interval I containing 0 and a final open defect interval J, the gap between the n-th and (n+1)-st quaternionic eigenvalues is nonzero (the gap is NOT necessarily at spectral zero). The rank n projector P_ext(t) of the lowest n eigenvalues is then real-analytic, even through zeros of eigenvalues INSIDE that band. Local analytic frames exist by Kato parallel transport; in one real interval global frame exists. The squared plus-compression determinant d_ext(t)=det(P_+P_ext(t)P_+|plus) is real-analytic/nonnegative and d_ext(0)>0. It cannot vanish throughout J; its zeros are discrete. If each t∈J has negative subspace W'(t) of quaternionic rank n−2 (desired index shift four), then at every nonzero-d_ext point W'⊂ran P_ext implies P_+|W' injective. Thus a path of extended occupied rank through local topological transition gives a pointwise minimal desired kernel for some open set of defect cores, without knowing inverse norms along the path. The original sign-kernel admissibility gap may close at intermediate t; only endpoint cores used as physical replacements. The analytic extended band is proof-only, not a change of regulator.

With separated positive source profiles J1,J2, one must moreover show the local mixed Moore kernel visibility M(t)>0 somewhere on that nonzero-d_ext open branch. If a single point has M>0 where A' full rank, continuity gives positive open mass source. Analyticity then rules out open zeros in that connected defect component unless M identically zero. An ambient total-source sum over all sites is automatically nonzero when A' injective, but does not supply a FIXED local source pair. A strict local unique continuation or controlled overlap-kernel visibility remains needed.

If the above path and source test can be supplied for every member of a compact allowed exterior family, with local priors continuous, then finite subcover yields finitely many open core neighborhoods and a uniform local averaged relative lower. This is a topological compactness route to the exact Fubini comparison without uniform rank-gap estimate on every candidate. Crucially, pointwise analytic continuation on every finite exterior volume does NOT by itself give volume-uniform margin; compact weighted oblique boundary data and continuous determinant limit/replacement dependence must be proved first. Degeneracy avoidance for the n-th band is not a consequence of Wilson sign gap at the endpoint or generic Hermitian transversality without demonstrating actual local gauge-link controls. Kramers pairing requires using quaternionic rank bands. For the actual corrected nondecomposable ket, masks and packing changes also obstruct global analytic continuation of a single boundary vector, so this theorem currently only applies to an exact decomposable microscopic or reference history under the stated path assumptions.

Signed addendum /root/np_coefficient_rg.
