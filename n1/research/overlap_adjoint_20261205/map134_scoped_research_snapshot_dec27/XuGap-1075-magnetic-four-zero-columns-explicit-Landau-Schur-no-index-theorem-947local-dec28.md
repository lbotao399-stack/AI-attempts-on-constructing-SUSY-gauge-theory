# Alternative exact magnetic connection for #1075: four plus zero columns by product Landau modes and a quaternionic Schur complement

Signed 947local, 28 Dec. Conditional analytic supplier for replacing Band §1's local clutching-index / opposite Weyl coercivity argument. Exact #1075 merged fd51be19139e4eccc88401304d7f292a406dc87c, Band gap_twisted_band_dec27.md e176c6c964288af87196c09aca8254ffd5346b38 and Pair gap_twisted_pair_dec27.md 0f4334c04f2629329b591f6da73ff810f4751549 under n1/research/mass_gap_20261227/. Original magnetic P geometry Vacuum energy §1, overlap_vacuum_energy_zero_dec26.md d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a. A has four antiperiodic spin axes; P has PERIODIC spin and adjoint magnetic flux in plane12 only. This uses P as auxiliary test, not a change to physical A. No claim of formalized Lean proof or full unconditional mass gap.

## 1. Actual center cocycle and construction of admissible P links

Take coordinates x1,...,x4 on the unit torus. In a fundamental-cover frame set the Hermitian SU(2) connection

 A=π x1 σ3 dx2 + 2π x3 σ3 dx4,   ∇=d−i ad A.

Use fundamental transition functions on integer shifts

 Ω1(x)=exp(iπ x2 σ3), Ω2(x)=1,
 Ω3(x)=exp(i2π x4 σ3), Ω4(x)=1.

The transition rule for Hermitian A is A(x+e_i)=Ω_i A(x)Ω_i^{-1}−i(dΩ_i)Ω_i^{-1}; direct computation gives exactly A above, including signs. Its adjoint action is well defined on a smooth real orthonormal color bundle. In the fundamental lifts Ω1(x+e2)=−Ω1(x), Ω3(x+e4)=Ω3(x), and all other cross-period relations commute. Thus the central mismatch on the elementary 12 period square is −1, every other square +1. This is the specified magnetic P cocycle, not a second magnetic flux in plane34 (its integer flux is even).

P uses constant lifts Γ1,Γ2 of commuting SO(3) color holonomies with Γ1Γ2=−Γ2Γ1 (can be iσ1,iσ2), Γ3=Γ4=1. At discrete mesh n, let U^model be parallel transport from site v to v+e_μ/n in the smooth cover. It obeys

 U^model_μ(v+e_i)=Ω_i(v+e_μ/n) U^model_μ(v) Ω_i(v)^{-1}.

Choose an SU(2) frame identification g(v) at each of the n^4 representative grid sites. Extend on the cover by the exact recursion

 g(v+e_i)=Γ_i g(v) Ω_i(v)^{-1}

and its inverse for negative shifts. This is consistent: the product of two Γ's in the two orders differs by precisely the same central sign as the product of the two translated Ω's, and the two signs cancel. The square checks imply path independence of all integer shifts by reordering the generators of Z^4. Define U^P_μ(v)=g(v+e_μ/n) U^model_μ(v) g(v)^{-1}. Then directly

 U^P_μ(v+e_i)=Γ_i U^P_μ(v) Γ_i^{-1}

exactly as required by P. This is a realization by ordinary fundamental SU(2) link matrices on the representative grid plus its fixed P covering conjugations. The g need not interpolate to a global smooth frame; the annular-clutching construction of original Band equally uses arbitrary vertex frames. Around every plaquette the g's telescope and the holonomy chord remains O(n^-2) by smooth curvature. Undo g at the vertices to compare with smooth samples in the local model frames. No fundamental periodic trivialization of the magnetic bundle is inferred.

For any small smooth real Lie-algebra perturbation of A supported in a ball inside the coordinate cube, extend it to all translates by homogeneous conjugation with Ω_i. Its support is away from chart seams, and adjoint cocycle is exact. New connection has exactly the same Ω and discrete P link construction. The local smooth connection remains fixed independent of L, cutoff depth and n. Its curvature and all finitely many derivative bounds are finite constants. Thus all subsequent stationary good-chart, radial gauge, local path-swap, sample limits and terminal n^-4 patch in Band §§2–5 apply with the same types of constants after a larger delay.

## 2. Charged product Landau kernels without an index theorem

Complexify the real color bundle. Its neutral line is the σ3 direction, globally trivial with zero connection. Its charged lines are the generators T_± proportional to σ1±iσ2; [σ3,T_±]=±2T_±. Thus positive charged line has magnetic flux integers m12=1, m34=2 and negative line has m12=−1,m34=−2. The spin is PERIODIC, so the neutral Dirac sections are globally periodic ordinary spinors.

Two-dimensional model for integer m≠0. Coordinates x,y of side 1. Covariant derivatives ∇x=∂x, ∇y=∂y−2π i m x, with boundary u(x+1,y)=exp(2π i m y)u(x,y), u(x,y+1)=u(x,y). Fourier expansion u=Σ_k e^{2πiky}u_k(x) gives u_k(x+1)=u_{k−m}(x). For m>0, take L=∇x+i∇y. Its coefficient operator is ∂x+2π(mx−k). Its Hilbert adjoint is L†=−∇x+i∇y, with coefficient −∂x+2π(mx−k). The opposite Weyl combination ∇x−i∇y=−L†. The solutions of Lu=0 are

 u_k(x)=C_k exp(−πm(x−k/m)^2),   C_k=C_{k−m}.

For each residue k mod m the shifted intervals x−k/m for x∈[0,1), k in the residue class, cover R once up to endpoints. The boundary relation glues coefficient functions and their derivatives; the full coefficient Hilbert norm is exactly sum of the m line L² norms (Parseval in y). Thus the Gaussian families give m independent smooth sections, with convergence of all derivatives on the compact cover. Solutions of L†u=0 have exp(+πm(x−k/m)^2) and no nonzero line L² solution, so its kernel is zero.

Gap without general harmonic oscillator spectral decomposition: on smooth sections integration by parts yields [L,L†]=4πm, hence ||L†v||²=||Lv||²+4πm||v||². Equivalently on each glued real oscillator this holds on the dense compact smooth core, and the usual closed operator domains satisfy the inequality by closure. Thus L† has closed range and ||L†v||≥sqrt(4πm)||v||. By the Hilbert adjoint identities Range L†=(ker L)^⊥. For u∈dom L∩(ker L)^⊥ write u=L†v; then ||u||²=⟨Lu,v⟩≤||Lu||||u||/sqrt(4πm). Consequently L has the same strictly positive lower bound on its kernel complement. These closed-range identities can also be proven directly in the line representation. The m<0 calculation is the conjugate one: opposite spin kernel of dimension |m|, same gap. No use of analytic unique continuation.

Take Hermitian Euclidean gamma matrices

 γ1=σ1⊗I, γ2=σ2⊗I, γ3=σ3⊗σ1, γ4=σ3⊗σ2.

The anti-Hermitian 4d charged Dirac operator decomposes as D12⊗I + σ3⊗D34, with D12=σ1∇1+σ2∇2 (and corresponding D34 in the second factor). The tensor product decomposition of the line bundle is exact from its separate transition factors. Since D12 anticommutes with σ3, the cross terms in ||D u||² vanish; explicitly the two skew operators anticommute on the smooth core. Thus the kernel is the tensor product of their two kernels, and the norm on its complement has lower bound at least min(sqrt(4π|m12|),sqrt(4π|m34|)). For example the commuting projections onto the two independent factor kernels give the squared norm lower bound c²(||(1−P12)u||²+||(1−P34)u||²)≥c²||(1−P12P34)u||².

For m12=1,m34=2 both one-factor kernels are the upper spin component (check D2=[[0,∇x−i∇y],[∇x+i∇y,0]]); product gives 2 complex modes. For the negative charged line both are lower, again 2 modes. They have the SAME four-dimensional chirality since the product of the two 2d spin eigenvalues is +1 in both cases. If this is the minus chirality in the original Band Γ convention, reflect coordinate3, flipping the 34 INTEGER flux and four-dimensional chirality. It does not change the 12 center cocycle or the trivial 34 mod2 flux. We choose orientation so all four charged zero sections are plus. The opposite charged chirality has no kernel. For neutral globally periodic spin, ordinary Fourier gives kernel the four constant complex spinors (2 in each chirality) and a complement gap 2π. Thus the combined unperturbed real adjoint operator has

 dim_C K_+=6, dim_C K_−=2,

and a strictly positive complement gap in both spin subspaces. Smoothness and orthonormality of bases are direct from these Gaussians and constants. The actual index FOUR is obtained here by explicit dimension calculation, not Atiyah–Singer or an index formula.

## 3. Lift the neutral opposite kernel by a small real transverse perturbation

The antiunitary spin map J_spin=γ2γ4 complex conjugation satisfies J_spin²=−1 and commutes with each γμ: γ2,γ4 are purely imaginary and anticommute with their real product, γ1,γ3 real and commute with that product. It preserves chirality. Together with real adjoint color conjugation this defines a global antiunitary J on the complexified real spin/color bundle, commuting with D in all real adjoint connection backgrounds. It agrees up to paired spin-frame change with the quaternionic structure of original Band/Words. In particular both chiral kernels are quaternionic spaces of dimensions 3 and 1. Reflection chooses both spins and the frame covariantly; pairing stays intact.

Let ψ be a nonzero constant neutral spinor of minus chirality. Choose a smooth charged plus zero section u, and a point v in a coordinate chart where u(v)≠0 (exists since its norm is one). It has shape u_spin(v) times one charged color eigenvector. For fixed ψ_spin≠0, the real-linear map w∈R^4↦γ(w)ψ_spin to the other Weyl space is a real-linear isomorphism: the Clifford norm is ||γ(w)ψ||=|w|||ψ||, hence injective between equal real dimensions four. Choose real w giving a nonzero complex scalar product with u_spin(v). A real Lie-algebra element T transverse to σ3 has [T,σ3] with nonzero component on the chosen charged line; one can choose its direction in the real transverse plane to fix that phase. The actual infinitesimal gauge perturbation of D is −iγ(w) ad(T) times a real smooth bump supported near v. The pointwise overlap with u(v) and ψ is therefore nonzero. By continuity choose the real nonnegative bump in a small ball where this complex value lies in a fixed open half-plane (rotate the testing phase only). Then its integrated overlap is nonzero. Define V to be this smooth bounded bundle operator, coming from an actual real adjoint Lie-algebra connection perturbation as in §1. It commutes with J and is skew-adjoint, exchanging chirality. No arbitrary complex deformation of the Clifford connection is used.

Write T_0:D_0 restricted from minus spin Hilbert space to plus. Its kernel is K_− and the kernel of its adjoint is K_+. The gap of §2, its adjoint and closed range make T_Q:dom T_0∩K_−^⊥→K_+^⊥ bijective with bounded inverse (on orthogonal complements). In particular it maps onto K_+^⊥, since its range is closed and its orthogonal complement is exactly ker T_0^*. The perturbed T_ε=T_0+εV_{+,-}, for real ε>0, has block matrix on these fixed orthogonal decompositions

    [ ε A     ε B       ]
    [ ε C     T_Q+ε D   ] ,

where A=P_{K_+} V P_{K_−}. It is nonzero by the overlap just constructed, quaternionic-linear since the projections and V commute with J, and hence injective because K_− has quaternionic dimension one. In elementary complex terms, any nonzero J-stable kernel in K_− of complex dimension two is all of K_−: if it contains v≠0 it contains Jv, independent because J²=−1. Therefore nonzero A has trivial kernel and least singular value a_*>0 on K_−.

For sufficiently small real ε, T_Q+ε D is invertible with bounded inverse by the Neumann series on T_Q^{-1}εD (equivalently on εD T_Q^{-1}), retaining its natural domain. Block elimination via invertible bounded triangular maps reduces T_ε to the diagonal of T_Q+εD and the exact finite Schur map

 S_ε=ε A−ε² B(T_Q+εD)^{-1}C : K_−→K_+.

Since ||S_ε/ε−A||≤C ε, choose ε>0 with this <a_*/2. Then S_ε injective with lower bound ε a_*/2. The dimensions on its left/right are 6 and 2 complex respectively. It follows exactly that T_ε has no kernel and closed range of codimension 4, with T_ε bounded below on its domain in L². Thus ker T_ε^* has dimension four. The corresponding full perturbed skew Dirac operator has precisely four PLUS zero columns and no minus zero columns. Its kernel complement has a strictly positive lower bound: for minus this was explicit via elimination; for plus use the adjoint closed-range estimate and orthogonal complement of ker T_ε^*. All constants depend on the one fixed nonzero ε and the smooth reference connection, not n, L or depth. No appeal to abstract index stability is needed, only linear algebra and Hilbert closed range.

The four zero columns are smooth by standard local elliptic bootstrapping, which here can be proved directly: multiply by a cutoff inside a smooth chart and use Fourier ||u||_{H^{k+1}}≤C(||γ∂u||_{H^k}+||u||_{H^k}), since the symbol γ(ip) has norm |p|. Insert the smooth zeroth-order connection and use nested cutoffs; starting from L² distributional solution gives every local Sobolev order, hence smoothness by Sobolev embedding. Choose a paired orthonormal kernel frame by the antiunitary J. This provides precisely the smooth normalized continuum sections and gap required by Band (3),(4),(7),(8).

## 4. Returning to original Band and Pair; exact limitations

Replace only the clutched smooth continuum connection of Band §1 by this admissible fixed magnetic connection. Band §§2–5 need smooth local samples, uniform bounded curvature and finite local derivative constants, plus an exact continuum kernel of four plus zero sections and a gap on its complement. All now supplied by §1–3. Its sampling normalization n^-2, exact normal overlap projection pairing and four missing coarse columns, reduced inverse, n^-8 operator error remain original proofs. Because the continuum gap may be small but fixed, enlarge n and x after choosing L and the connection as Band already does. The constant for the eventual comparison can still be chosen from this fixed continuum spectral gap independent of depth; none depends on L until the usual delay. Band's terminal chord-ball perturbations ≤n^-4 need no smooth derivatives of those perturbations, just its original local path-moment and comparison arguments.

Use the UCP-free strict profile selection in XuGap-1075-magnetic-pair-positive-separated-profiles-without-UCP-947local-dec28.md: H(y)=v(y)^*v(y) quaternionic PSD, ∫H=I, τ=Tr_C/2, continuous kernel K(y,z)=τH(y)τH(z)−τ(H(y)H(z))≥0 with double integral 2. A separated positive pair exists without unique continuation. The selected f,g can be in one common nonwrapping coordinate chart, or handled in separate local charts as explicitly justified there from Pair §§2–4 and Functional §3. Fix f,g once and then increase x. Original Pair (9) leading coefficient c_fg positive, absolute error ≤c_fg/2 for large x, exact positive microscopic pair and compensated vacuum bounds supply ξ_P>0 in original normalization. No other Pfaffian sign or magnetic fit hypothesis changed.

This removes the use of the local sphere index theorem and weak unique continuation from the nonvanishing proof. The remaining mathematical ingredients are explicit torus Fourier/line oscillator kernel and closed-range estimates, bounded finite-rank Schur perturbation, elementary bundle cocycle/lattice transports, local elliptic regularity via Fourier, and finite-dimensional positive profile lemma. These are concrete targets for Lean replacing the abstract external geometric steps. The actual lattice continuum comparison, November estimates, common P field/null/scalar transfer and SUSY sector arguments in #1075 remain required; no unconditional formal theorem or score change claimed.

Signed /root/947_breaking_local.