# Exact spectral constraints and ultraviolet no-go for curvature-square Ward reader

Author OpenAI Dot independent lane, 26 December 2026 UTC. Research only. No repository/grade change, no gauge integration and no numerical κ evaluation.

## Inputs and scope

Use the same selected massless all-axis AP trivial center SU(2) adjoint continuum as #946 (overlap_np_curvature_square_dec26.md, blob 5e5d406f551f0750448c130d11b67620af3e2341), with fixed physical reference normalization and the old e=0 physical representation. Same current after #949 Matching (blob 9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1) and #953 Line (033ce6d20691f5d7dcf0cb69eda3142b63755f15), Local (1d8c0631f1ffcc0b3ae1151fd5bdd09ea1fc20d1), Rank (680870b84f434651c43bf73965bf221847f8dded) and Normalization (fde0603d4a872a79d59330396ea202445539385f). The two latter proof files and all 31 cited local pins were verified at merged b62ef8e5. The #953 joint nested translation normalization is exactly one on scalar bilinears with arbitrary declared separated joint spectators, not a global supercharge algebra on the full new hierarchy. The actual weight-four spin-two identification across the two schemes remains an independent condition if O is read from the new schedule, and is not needed when O is the old physical field.

For the Hilbert-space part use old Forward cone Theorem 3 (28)–(30), blob d62c681a43badce702f3eccd0bf1cf00f0b3b70a, and Generation Thms 2–4, blob 665ec8161370442f24ec4a74efc49f2925192fb7. Both depend on the same selected e=0 representation, not merely on a scalar current fit. Algebra (6)–(9),(17), blob 5d6e73239bb2937d3225e85794f27910c7446791, and old Short distance (5), blob d15ad761d9ce7ffdf0b246d21c0c47e56441c27b supply the leading UV comparison. We retain the analytic hypotheses of all these suppliers. In particular neither e=0 at every coupling nor full four-space reconstruction of all new joint fields follows from #953.

Write O=O_{++++}, D=∂_+^{dot a}J_{+dot a+}, q_-O=κD and q_+O=0. The physical current is normalized by nested flux so the translation coefficient is one. D is the derivative of that fixed current, not an independently fitted 9/2 field. Choose a smooth compact positive-time profile h supported a positive distance from the reflection plane, with nonzero O norm. Let ψ=[O(h)], χ=[D(h)]. By the old common-domain theorem, Q_+ψ=0 and Q_-ψ=κχ, and all these vectors lie in the energy form domain. Use the original adjoint matrix of Cone (29), not Euclidean dotted complex conjugation by inspection. A common phase of the charges changes the phase convention of κ but none of the inequalities.

## 1. Matrix-valued spectral inequality and a light-cone no-go

With the normalized charges, Cone (30) is {Q_i,Q_j†}=A_{ij}(H,P), A(E,p)=E I+p·σ, in a spin frame with i=+,− and the third axis defining their weights. A is positive on forward-cone spectrum. Cone (30) follows from the original algebra after normalizing a=1; #953 only matches this modulus on inherited fields. Put μ_O(B)=||Π(B)ψ||² and μ_D(B)=||Π(B)χ||² for the joint energy-momentum spectral projection Π(B). On bounded Borel sets B the projected vectors are in D(H), and the charges commute with Π(B) by Cone Thm 3(c) (commutation with the unitary translation groups and bounded spectral calculus, or bounded approximation and closedness).

For i,j=+,− the positive Gram matrix of Q_i†Π(B)ψ is

    G_ij(B) = <Π(B)ψ,Q_i Q_j† Π(B)ψ>
            = ∫_B A_ij(E,p) dμ_O − |κ|² δ_{i,-}δ_{j,-} μ_D(B).

The middle equality uses Q_+ψ=0 and Q_-ψ=κχ: the subtracted term is <Q_jΠ(B)ψ,Q_iΠ(B)ψ>. Thus as a matrix-valued measure A dμ_O − |κ|² e_-e_-† dμ_D ≥0. Positivity for arbitrary B follows by approximation through bounded energy-momentum sets, using the finite first energy moment of ψ. If κ≠0 then μ_D is absolutely continuous with respect to μ_O; for μ_O-null B the bottom diagonal forces μ_D(B)=0. Let f=dμ_D/dμ_O. Testing a countable dense family of constant complex spinors and all B proves A(E,p)−|κ|² f e_-e_-† ≥0 at μ_O-almost every point.

Where E+p_z>0 the Schur complement gives the sharper scalar bound

    |κ|² f(E,p) ≤ E−p_z − (p_x²+p_y²)/(E+p_z)
                = (E²−|p|²)/(E+p_z).

On the exceptional ray E+p_z=0 the forward cone forces p_x=p_y=0, p_z=−E, and the bound is instead 2E; at E=0 it is zero. For a different spin frame use the corresponding diagonal of A and det A. In particular on the light cone away from this ray the ratio is zero. If an admitted D test has nonzero spectral mass on that generic light-cone part for which the bound vanishes, then κ=0. No such mass or mass gap is asserted here; a nonzero D may have purely timelike continuum spectral support. A positive spectral threshold for D would constrain the descendant threshold of O but does not force O and D thresholds equal. This is a conditional no-go criterion, not evidence of κ=0.

The simpler exact bound follows from the bottom diagonal alone:

    |κ|² ||D(h)Ω||² ≤ <ψ,(H−P_z)ψ> ≤ 2 <ψ,Hψ>.

For any positive bounded spectral filter b(H,P), the same bounds hold after replacing ψ,χ by b^{1/2}ψ,b^{1/2}χ. On timelike support the Schur ratio is the best bound obtained from this two-charge Gram matrix alone. It may be saturated for suitable Clifford module states and need not fix κ; positivity only restricts the size of the descendant.

One can also infer Q_+χ=Q_-χ=0 if κ≠0, by the local identities and same-chirality nilpotence, or globally from Q_±Q_-ψ on the common energy domain. This is BPS closure under two complex annihilation charges, **not** zero energy: the adjoint charges need not vanish. If the state were also annihilated by both adjoints, Cone (30) would force H=0. It is incorrect to infer zero descendant norm from e=0 of the vacuum alone.

## 2. Invariant I and a useful hierarchy of measurable tests

Use h_r(x)=r^-4 h(x/r), and define I_h(r)=r||q_-O(h_r)Ω||²/||O(h_r)Ω||² as in the earlier beyond-all-orders note. The bound is

    0 ≤ I_h(r) ≤ r ∫ (E−p_z)dμ_{O,r}/∫dμ_{O,r} ≤2r ⟨H⟩_{O,r}.

A sharper right side uses the Schur-complement function on its domain. Neither bound imposes monotonicity as r varies: both the energy measure and probe profile change with r. At fixed physical field normalization and fixed theory, κ in the operator identity is independent of separation, smearing and state (when comparing states of the same operator algebra). If profiles give different ratios, either the extraction is not in the pinned scheme or the identity/limit is not implemented. Scale-dependent MOM normalization O→z(r)O changes the displayed coefficient κ→z(r)κ, while I is invariant. No running of κ follows solely from varying the separation.

For practical separated Euclidean measurements, fix h and translate a copy further in positive time by τ. Let C_X(τ)=<X(h)Ω,e^{-τH}X(h)Ω>=∫e^{-τE}dμ_X, X=O,D. Then C_X is completely monotone on τ>0, (-∂_τ)^n C_X≥0. Spectral domination yields |κ|² C_D(τ)≤−2 C'_O(τ), and the same differentiated bound |κ|²(-∂_τ)^n C_D(τ)≤2(-∂_τ)^{n+1} C_O(τ). A stronger inequality includes momentum via spatial shifts, since <P_z> is read by differentiating <ψ,e^{-τH}e^{-i zP_z}ψ> at z=0 with the sign convention for the spatial unitary. Choose Borel momentum filters or smooth approximations to test the determinant constraint; only positive filters preserve the measure inequality. For nonzero C_O,C_D,

    ∂_τ log(C_D/C_O)= − <E>_{D,τ}+<E>_{O,τ}.

There is no fixed sign or exact equality in general. Supersymmetry maps a vector spectrally pointwise, but does not require its energy-dependent spectral fraction to be constant. For example the superalgebra on a timelike momentum fiber p=(m,0) is a two-mode CAR algebra with Q_i=√m a_i; a Q_+-annihilated vector can have any occupation probability of the other mode, between zero and one. One may use independent auxiliary parity copies to hold the total parity fixed. This is only a fiber algebra example, not an example of the full local SYM theory; it establishes that the charge algebra/positivity alone cannot fix the fraction. Locality and the detailed dynamical source identities are additional inputs. Likewise vacuum invariance and contact-free shell normalization cannot determine the two independent spectral weights.

Contact improvements supported at coincident arguments do not enter these reflection-separated quantities. A conserved current curl leaves the flux unchanged, but a general new current representative could change D=∂J. In the canonical polynomial weight-7/2 singlet class the required improvement tensor dimension 5/2 is absent (single covariant adjoint derivative has zero trace, and two-letter gauge-invariant odd polynomial has dimension ≥7/2); keep the pinned J and scheme. Do not extend the invariance to arbitrary noncanonical source redefinitions or operator mixing. The universal coefficient in the local identity remains conditional on that fixed representative.

## 3. UV vanishing of the invariant and a new normalization obstruction

Use the free coordinates Φ_q of Algebra (6)–(8), including the one-dimensional spin lines singled out by Generation (21)–(22). Let k_q and o_q be the coefficient amplitudes of fixed K and O at the original small scale a_q. Their free leading tensors are unique. The nonzero tree coefficient gives u o_q = d₀ e^{iθ_q} k_q + o(|k_q|), d₀≠0, by q_+K=uO and (8). In the free theory q^0 K_{bcd} contains only the symmetric curvature-square term: q^0 kills F on the same chirality and maps λ to F; for the highest-index antisymmetrization this makes q_-^0 K_{+++}−q_+^0 K_{-++}=0. The exact same combination is wU, w=4vε_{-+}, U=∂_(+ R_{+)dot}. Taking (8) for K and subtracting gives |w| ||Φ_q(U)||=o(|k_q|) in the nonnull free quotient.

The R current free amplitude is bounded above and below by nonzero constants: in its unique neutral vector line use q_+R_{+dot}=J_{+dot+} from Algebra (17), (8) on R, and the fixed normalized nonzero spin-current amplitude (7). The free q^0 map of that component has nonzero coefficient. Consequently ||Φ_q(U)|| is bounded above and below in its nonnull curl channel, by the explicit nonzero separated free derivative amplitude of #946. The corresponding ||Φ_q(D)|| is bounded above/below by (7) and derivative commutation. These statements on norms refer to fixed separated test families nondegenerate on those free lines, or their finite-dimensional quotient norms; they do not apply to an arbitrary degenerate smear.

Since κ=−w/u, it follows that |κ|/|o_q|→0 along the old selected UV scales. For I_h(a_q), a fixed h with nonzero free O and D OS norms, the factors of a_q from engineering weight 4 versus 9/2 cancel against the extra a_q by definition. The free comparison for D uses the derivative of the current on the profile rather than any separate 9/2 construction. Equation (6) and the one-line coordinates therefore give I_h(a_q) = C_h |κ/o_q|²(1+o(1))→0, where C_h is bounded nonzero (up to the unit current phase, which cancels). This is a qualitative UV asymptotic, not a rate resolving g_R² or g_R⁴.

If κ≠0, the amplitude |o_q| of the fixed physical O must diverge in these free coordinates. In particular a separately proved uniformly bounded fixed-operator free amplitude would force κ=0, even without evaluating a loop diagram. The existing estimates do not bound |o_q| uniformly as q→∞; the running multiplicative renormalization is allowed and is exactly where a nonzero fixed coefficient can reside. A scale-dependent normalization O/o_q has a coefficient tending to zero, not a proof that the original κ is zero. This clarifies why tree UV equality, or even all-order formal matching without fixed physical normalization, cannot settle exact one-loop equality. The existing o(1) estimate is too weak to identify an anomalous logarithm or a flat NP discrepancy.

## 4. Actual lattice readout

A concrete additional check to the #946 two low-weight shell ratios is to evaluate C_O and C_D on the common fitted source scheme at several separated positive time offsets and spatial displacements, with D inserted by profile differentiation of the physical normalized J. Separately evaluate q_-O using the shell on the same histories, and test the rank-one Gram relation across several profiles, including the nonzero denominators. Compute the sign-correct energy and momentum derivatives by translating the spectator or finite differences whose errors are controlled before taking the physical limit. The spectral inequality is an exact target after the common selected e=0 continuum limit, not a finite-cutoff Ward identity. At each cutoff keep the full oriented bordered Pfaffian with saturated coefficients, common denominator and full source-counterterm shifts; use the positive bridge only as an exact sampling transformation, not a new physical mass. Compare only on the matched old physical O, or after the missing weight-four matching is independently established. At fixed r an estimator for κ is mixed rather than squared (phase reader), and I_h is the normalization-insensitive companion. No numerical lattice data, current/stress matching, anomalous dimension, one-loop coefficient or genuine nonperturbative discrepancy is established by this note.
