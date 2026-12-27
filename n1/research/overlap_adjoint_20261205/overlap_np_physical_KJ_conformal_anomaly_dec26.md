# Independent physical one-loop mixed K–J route via broken conformal Ward identity

Scope: pure N=1 massless SYM, canonically normalized perturbation theory, BRST/Feynman gauge, separated gauge-invariant operators with symmetry-preserving physical renormalization. This is an independent calculation of a prospective untwisted continuum benchmark, not a nonperturbative lattice estimate. It has an unresolved relative sign against prior projected LLC benchmark; no attempt to force equality. Parent independently checked the projector convolution/free UR. Formulae below declare all signs; remaining substantive question is validity of the renormalized integrated special-conformal Ward prescription, including evanescent/restoration terms and actual matching of native q/phase to physical fields.

## 1. Diagram strategy and why a one-loop Ward shortcut is available

Let canonical A have covariance δμν δab/(4π²x²) and raw native V=2A at leading order (covariance 1/(π²x²)). Native X has covariance W(x)=−γ·x C^{-1}/(π²|x|⁴). Work in a fixed real Ward phase a=1, θ=0 and free spin frame from previous memos. Write f_ab=(γ(Fraw) C^{-1})_ab with sum over independent antisymmetric planes; Fraw=2Fcan at leading order. K+++ = Σ_color f++ X+, O++++=Σ f++², J_{e dot d a} highest symmetric free part = (1/2)Σ f_ea X_dot d. Fundamental trace normalizations differ by factor 1/2; use component sums throughout. The unreflected correlator C_KJ(x)=<K+++(x) J_{−dot−−}(0)> has zero separated tree term: identical selfdual curvature block is a contact in Maxwell theory.

Direct order-g² expansion (not evaluated termwise): both bilinear insertions with two cubic action vertices (gauge/ghost/gaugino self energies; fermion self energy; gauge exchange and mixed cubic gluon–fermion topologies), one quartic gauge vertex (incl. scaleless massless tadpoles in DR), one nonlinear g[A,A] curvature insertion and a cubic action vertex, nonlinear curvature at both insertions, composite/current counterterms and contact/EOM/BRST terms. Gauge-fixed ghost/EOM pieces cannot simply be omitted diagram-by-diagram. A same-irrep finite multiplicative change beginning at g² does not change the first nonzero mixed coefficient because the tree cross is zero. Spin-1/2 current gamma-trace mixing gives zero crossed K amplitude at separated points (diagonal Spin(3) selection). No local dimension-5/2 gauge-invariant fermionic spinor exists in pure simple-gauge SYM: one adjoint fermion and derivatives trace to zero, first nontrivial boson–fermion bilinear weighs 7/2. Hence the lowest-weight physical K and symmetric J have no lower-dimensional genuine inhomogeneous primary mixing under special conformal transformations. This suggests the renormalized special-conformal Ward identity computes the entire projected diagram sum at g² from a Born trace insertion.

At this order the Euclidean trace coefficient is T^μ_μ=−β(g)/(2g) Fcan^a_{μν}Fcan^a_{μν}, β(g)=−3 C_A g³/(16π²), plus EOM/BRST and local contact terms. Primary sign corroboration: Makino–Suzuki arXiv:1403.4772 (PTEP 2014 063B02), Eq(2.11), https://academic.oup.com/ptep/article/2014/6/063B02/1561362 ; pure Suzuki arXiv:1304.0533v6 Eq(2.15)–(2.16) https://academic.oup.com/ptep/article-pdf/2015/7/079201/7698098/ptv094.pdf . Both use −β/(2g³) for connection-normalized F(B), and the latter gives bare ε/(2g0²). Belitsky–Müller hep-ph/9804379 and hep-ph/0009072 study renormalized conformal/SC Ward contact anomalies for composite twist-2 operators; these do not directly establish the native KJ prescription.

## 2. Trace sign and special conformal differential

Euclidean convention T translation divergence = −Σ δ(z−x_i)∂_{x_i} correlator, equivalent to local flux Θ(∂χ) acting +∂. In d=4−2ε, use connection B=gA and positive S=(1/(4g0²))∫F(B)². For active field transformation δB=−Lie_v B with conformal Killing v and σ=∂·v/d, δS=(d−4)∫σ L=−∫σ Ttrace. A primary spinor tensor transforms δO=−v·∂O−Δσ O+Σ(ω)O, where ω is the antisymmetric Jacobian part of ∂v. Thus functional Ward δ⟨O⟩=⟨O δS⟩ gives K_differential C=∫σ⟨Ttrace O⟩ after local operator contacts are accounted for. Bare Ttrace=2ε L; differentiating g0−2=μ−2ε f(g) at fixed bare gives β_ε∂g L=2ε L, hence physical trace sign −β/(2g) Fcan². Opposite definition of T reverses both signs in Ward identity, not the result.

Take x=r e4, y=0, b=e3 in v=2(b·x)x−b x² and σ=2 b·x. Spin covariance: S=exp(θγ3γ4/2) satisfies Sγ4S^{-1}=γ4+θγ3+..., W(Rx)=S W(x) S^T, hence ∂3 C= (Σ^K_34+Σ^J_34) C/r. The Jacobian rotation at x is ω34=−2r, and K differential at this position is −r²∂3+2r Σ^K_34 = r(Σ^K_34−Σ^J_34). Native Σ_34 upper block −iσ3/2, dotted block +iσ3/2, so K+++ eigen −3i/2 and J_{−dot−−} eigen +i/2, giving

    K_3 C_KJ(r e4) = −2 i r C_KJ(r e4).

At y=0 its primary action vanishes. At x along time, b·x=0: anomalous scaling terms vanish here; more generally they multiply the zero free mixed correlator at g². Potential special-conformal local contact counterterms require careful renormalization: δ(z−x) times equal-dimension operators gives zero free crossed projection (each K/J irrep unique modulo physical nulls), derivative δ times dim-5/2 gauge-invariant operators absent as above. BRST-exact/EOM pieces require the standard physical local-source Ward quotient; evanescent counterterms in a DR/DRED continuation must be shown not to generate an additional finite physical inhomogeneous term. This is the main remaining proof obligation rather than a free-standing assumption of all diagrams individually being conformal.

## 3. Weighted free trace convolution (exact)

Fourier convention exp(+ipx) inverse, Δ(x)=1/(4π²x²), Fcan plane propagator C(p)=Q(p)Q(p)^T/p² = p∧ι_p/p², Q wedge p maps vectors to independent 2-form planes, C²=C. At tree the selfdual +/+ bilinear block is a pure contact. Weighted integration z_3 of Fcan(x−z) Fcan(z) yields i C(p) ∂_{p3} C(p), not its derivative on the opposite factor, by Fourier differentiation in z. Algebra:

    C ∂_μ C = (p∧ι_μ − p_μ C)/p².

For ordered planes 12,13,14,23,24,34, native f++ coefficient A=[0,1,i,−i,1,0], f-- coefficient B=[0,1,−i,i,1,0]. Exact polynomial contraction A C ∂_{p3} C B^T=2 i p4/p², independently verified using explicit wedge matrices and symbolic rational p. Therefore

    ∫d⁴z z_3 A C(x−z) C(z) B^T
       = 2i ∂4 Δ(x) = −i/(π²r³), x=r e4.

No coincident product of distributions at the same endpoint: convolution with specified Fourier free propagator defines Born moment. Its nonlocal coefficient unaffected by polynomial momentum contact additions; the free longitudinal field-strength propagator is fixed by derivative of canonical Feynman-gauge vector propagator. Note a pure contact shift of the *single curvature covariance* would also shift a differentiated convolution at separated x; such a shift is excluded by canonical derivative definition, not by merely ignoring contacts.

F² trace insertion is sum over all ordered μν. Endpoint Fraw=2Fcan gives factor4, Wick pairing trace fields gives 2, ordered plane sum gives 2, hence factor16. Native raw W_{+dot−}(r e4)=+1/(π²r³), color factor dim adj=3 for SU2, J factor 1/2. Thus free Born moment

    ∫d⁴z z_3 <K+++ J_{−dot−−} Fcan²(z)>_0
       = −24 i/(π⁴r⁶)   (SU2).

Multiply σ=2z_3 and trace coefficient +3 C_A g²/(32π²):

    K_3 C_KJ = −(9/2)i C_A g²/(π⁶r⁶),
    C_KJ = +(9/4) C_A g²/(π⁶r⁷), conditional on physical renormalized Ward identity above.

Color-general formula replaces 3 by dim adj. The sign here is positive in the declared native conventions. The result is finite, and tree-elimination means no one-loop log from multiplicative operator renormalization. This does not imply an all-order normalization identity.

## 4. Readout of κ (independent tree calibration)

Prior native Ward calculation a=1, θ=0 gives q_a V_μ=−(γ_μ)_{ak}X_k modulo gauge. Free Ward with V1(x), X+(0), x=r e4: <q+V1 X+>=+i/(π²r³), <V1 f++>=−2i/(π²r³), hence q+X+=(1/2) f++, u_tree=1/2 for q+ K+++→O++++ (spin2 forbids fermion derivative contribution). Since q+R_{+ dot}=J_{+dot+} and J free=1/2 f++ X_dot, R_{a dot}=Σ X_a X_dot with unit coefficient. Dotted raise V=[[0,0,−i,1],[-i,-1,0,0]] in coordinate order 1234. Use exact Wick field order +cross: <R_{+ dot a}(x) R_{−dot−}(0)>=3 W_{+dot−}(x) W_{dot a,−}(x), same-chiral propagators vanish. Contract ∂+^dot a with V to obtain

    D_R(x)=<U++(x) R_{−dot−}(0)>
          = −12 i (x3+i x4)/(π⁴ |x|⁸),
    D_R(r e4)=+12/(π⁴r⁷).

Parent independently computed same free UR. Native #946 Eq(4), ε_{−+}=−1, implies C_KJ=−3v D_R, u=1/2 + O(g²). Therefore the conditional physical leading benchmark from this route is

    v=−C_A g²/(16π²), κ=4v/u=−C_A g²/(2π²).

The magnitude equals the prior projected LLC ζ=G=1 benchmark. The SIGN is opposite the earlier +C_A/(2π²) from the conditional LLC dictionary. This could be a sign in the physical current phase/LLC dictionary or the special-conformal/local-source Ward contact convention. Do not force equality, and do not call this verified physical discrepancy until the actual physical matching is completed. Squared descendant norm benchmark is unchanged by phase/sign. If raw O rescaled, multiply κ by that factor; physical invariant norm cancels it.

## 5. Next proof target and conservative conclusion

Make the special-conformal Ward identity with composite K/J sources explicit in a supersymmetry- and BRST-restored Euclidean scheme. Prove the projected local anomalous terms vanish using operator dimensions, spin, charge and free tree cross; check evanescent/contact pieces with an independent direct one-loop diagram evaluation of the selected scalar component (in particular nonlinear curvature/current pieces and their relative signs). Match the actual physical current phase, Euclidean spin frame and coupling G to LLC instead of inferring equality from magnitudes. The trace-anomaly sign is independently pinned by primary literature; reversing it alone is not a legitimate fix. This memo supplies a tractable exact Born scalar integral and conditional magnitude/sign, not an NP evaluation, not construction of the full physical twist, and no score change or GitHub write.

## 6. Convention correction after independent common-frame replay (supersedes apparent sign mismatch in §4–5)

Pinned native Algebra blob 5d6e... §1 Spinors explicitly calls the two blocks of C^{-1} the LOWER epsilon tensors. In the declared frame C=diag(-J,+J), these lower blocks are +J (undotted) and -J (dotted); inverse upper dotted epsilon is therefore +J=C_dotted. LLC v2 main.tex Eq. convention line144 explicitly ε^{dot+dot−}=+1 and raises left. D=iσ1 has determinant +1 and preserves both lower -J and upper +J. An error in the earlier free U/D checker was using ed=Ci[2:,2:] (lower -J) for upper raising. Simply reversing that sign fixes all linear U and D coefficients; squared norm unchanged. Independently replayed six plane coefficients using upper=Ci_dotted.inv()=+J after L,D transformation: all derivative curvature coefficients agree with Clifford γμγν Ci, by t^μ C (t^ν)^T=γμγν Ci; not opposite. The earlier LLC benchmark memo's inverse raising and +fraw dictionary were correct. The nonlinear term uses the same contraction: g/2 ε^{dot a dot b} V^B_{+dot a} V^C_{+dot b}, equals projection of g/2 C^A_BC V_μ^B V_ν^C (antisymmetric full plane sum); sign same as linear term when canonical connection g and color metric matched, no independent nonlinear phase.

With standard inverse raising V_upper=−V_used_in_§4, hence D_R(r e4)=−12/(π⁴r⁷). Physical trace-convolution C_KJ positive +9 C_A g²/(4π⁶r⁷) unchanged. From C_KJ=−3v D_R, v=+C_A g²/(16π²) and κ=+C_A g²/(2π²) (raw component square). This agrees in sign and magnitude with earlier conditional projected LLC prediction G=1. If adopting nonstandard lower-matrix raising in native code instead, D and U are reversed and v/κ reverse together; actual qO unchanged. Must declare which defines native #946; ordinary index raising is inverse. No physical discrepancy remains at this algebraic convention level. Physical trace/source Ward contact proof and coupling/normalization matching still conditional; no NP coefficient claim.

Independent conformal benchmark audit: all exact frame, RR, curvature convolution checks pass. For transverse conformal b, the trace moment z·b vanishes at both separated collision points; free curvature kernels scale |z−x_i|^{-4}, and this zero improves the weighted Born integrability to |z−x_i|^{-3}; no Born endpoint pole. Inverse dotted epsilon resolves the apparent sign. Native trace-action Eq. (30) at ab509d3c, proof blob 284a9a4bed0cebab61dec2d7a4937ac08386d964, confirms Θ_trace=+(3/π²) centered plaquette derivative in its fixed-box scope, canonical g² expansion giving Euclidean +3g²/(16π²) Fcan² in SU2. A compact local conformal source identity still requires the projected K affine rotation flux, the actual separated same-field normalization, source/BRST/EOM/evanescent restoration, and an outer boundary term estimate. One can test a compact Ward with explicit outer flux, not silently impose scale or conformal invariance. The formal Born benchmark is conditional.
