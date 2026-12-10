# R111: actual Wilson cell-centered divergence accounts; one noncontact input survives

**Scope.** D06, Issue #300 / PR #303; human operator Renko6626, native Dot stress lane (author, not referee); branch input d79e73b39f650cbbad1223400788c7324e028833. Original 4D Wilson–Majorana physical temporal AP seam and gauge-periodic links. Use exactly the Wilson specialization (4),(5),(8),(19),(21),(23),(29)–(31) of n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md (blob c0622959cf28b586e86b71bf18abdea4ca146998, merged at 20c81a7a584bd7bbb7f075150311114b44cb6b7f). Only the Wilson portion: no sign function, admissibility collar or overlap transfer. For normalization use the original nonzero partition on |m| ≤ 1/2592 (eventually all selected strict-negative-strip masses); before normalization the basic Ward identity is undivided. No action on G, score or another owner’s work.

**Delta.** One finite-range operation puts all 16 bond components at a common cell center without a momentum denominator, puts the *entire* original gauge tensor in a symmetric representative, and gives the lattice BL/CL accounts with their actual breaking insertions. Fully longitudinal double-stress data are equal, *off a fixed contact neighborhood*, to the double correlator of the divergence of the true complete breaking. This last equality identifies the payment, does not make it small. An explicit original free Wilson background prevents eliminating the remaining raw integrated fermion shear by a spin-commutator improvement alone.

### 1. Actual Ward, common cell center, no missing sign

Write Δ⁻_μ=1−τ⁻_μ, D_μ=(τ⁺_μ−τ⁻_μ)/2, A_μ=(1+τ⁺_μ)/2; these translate **gauge-invariant even local insertions** on their periodic labels, not a bare AP gluino. Keep the unmodified total E14 bond stress T=T^g+T^Haar+T^f, respectively (19) Wilson, (8), (30). Define L_ν=Σ_μ Δ⁻_μ T_μν. Let V_ν(x) be the coefficient of ε(x) in the *complete* two undifferentiated-ε terms of (23), with the Wilson replacements: g⁻² times the complete (21) with force mismatch, Bianchi and both product-increment lines, and +λᵀ C{ε,δ_1,ν D_W−[∇ᶜ_ν,D_W]}λ/4. The + sign is Wilson; Haar is already in T. Define δ_ν,x by (4) with ε=1_x, including differentiation of all link-dependent spin rows as in (5). Periodic summation by parts gives
```
J_ν(x)=V_ν(x)−L_ν(x),       ⟨J_ν(x) O⟩_c=⟨δ_ν,x O⟩.                  (1)
```
Indeed (23) first gives the uncentered identity; O=1 yields ⟨J⟩=0. Holds also for local finite translated sums and products of these insertions built before integration. The score J is a compact *contact against local spectators*, not a pointwise-zero operator. The local insertions are defined before Berezin integration; (1) is an integrated Ward identity in the common normalized expectation, not pointwise equality; no division by a held Pfaffian, quenched replacement, or positivity of the signed measure. R102's additional spin projector displacement and accompanying changed breaking are **not** substituted into this Ward law.

Put H=∏_ℓ A_ℓ, H_μ=∏_{ℓ≠μ} A_ℓ, U_μν=H_μ T_μν. Since A_μ Δ⁻_μ=D_μ,
```
H L_ν = Σ_μ D_μ U_μν,     S_μν=(U_μν+U_νμ)/2,   E_μν=(U_μν−U_νμ)/2.       (2)
```
Geometrically H_μ averages the μ-bond over all transverse corners of one unit cube. No division by cos(k_μ/2), nonlocal half translation or lattice-error expansion. The filter discards a mode if its relevant symbol vanishes; no reconstruction of removed Nyquist data is claimed. At any fixed physical momentum as a→0 all centered averaging multipliers tend to one. The gauge site stress G_μν in (19) is symmetric and T^g_μν=A_μ G_μν exactly. Hence U^g_μν=H G_μν is *already* symmetric at every gauge configuration. U^Haar stays diagonal. In this representative E is exactly the antisymmetric part of H_μ T^f_μν alone. This does **not** say R81's polarized improved gauge tensor is symmetric: the corresponding force representation here pays all of (21), rather than removing the product residual and retaining its bond torque.

### 2. Exact original-mass Fourier tensor and both donor accounts

For any even periodic insertions F,G let Q_FG(k)=|Λ|⁻¹ Σ_xy exp[−ik·(x−y)]⟨F(x)G(y)⟩_c. Define b_k(F,G)=(Q_FG(k)+Q_FG(−k))/2. This is a symmetric **bilinear** form by exchange of the two even marks and x,y. No reality, reflection, positivity or hypercubic invariance is required (the temporal AP seam is unchanged). Let Odd K(k)=(K(k)−K(−k))/(2i), p_μ=sin k_μ, h(k)=∏_ℓ [(1+exp(ik_ℓ))/2]. For any k-independent local G define D_ν;G(k)=|Λ|⁻¹ Σ_xy exp[−ik·(x−y)]⟨δ_ν,x G(y)⟩. Fourier transforming (1)–(2) gives the actual divergence source
```
s_ν(G;k):=Σ_μ p_μ b_k(S_μν,G)
 = Odd { h(k)[Q_{V_ν,G}(k)−D_ν;G(k)]
            −i Σ_μ p_μ Q_{E_μν,G}(k) }.                              (3)
```
The odd projection acts on the entire complex expression including h and sin, BEFORE multiplying by any further k-dependent coefficients. For G built as a linear combination with momentum-dependent coefficients use linear extension at the chosen k *after* evaluating the primitive marks; equivalently freeze those coefficients during the ±k projection. This convention matters for an odd coefficient multiplying a single shear. Unimproved gauge force, fermion commutator defect, Haar stress, derivatives of the stress mark itself, and raw remaining fermion shear are all retained. Formula (3) is an exact finite stress–stress source law, not “source=contact”. Affine source Hessians use their own local seagulls when not the covariance of two fixed insertions.

Fix a direction i. At fixed k freeze scalars p, let X=S_ii, Y=Σ_{a≠i} p_a S_ai, Z=Σ_{a,b≠i}p_a p_b S_ab. Let u(G)=s_i(G;k), v(G)=Σ_{a≠i}p_a s_a(G;k). Then u=b_k(p_i X+Y,·), v=b_k(p_i Y+Z,·), by the component symmetry built into S, separately from pair exchange of b. Set (A,B,C)=(b(X,X), b(Y,Y), b(Z,Z)). Directly on the original measure, with no assumed continuum Ward identity,
```
B=p_i² A + u(Y)−p_i u(X),          C=p_i² B + v(Z)−p_i v(Y).        (4)
```
The two accounts are the finite-symbol counterparts of the donor Constraints.lean BL_law/CL_law (blob 86a97db50109098e86992cccccb62095758889d8 at QCD 53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7). Proof: expand the two differences, using only b(X,Y)=b(Y,X) and b(Y,Z)=b(Z,Y). There is **no** assertion of donor accounts_cost, accounts_sink or stress norm comparability; these invoke actual conservation, Strong and additional Portrait moment hypotheses. The present X,Y,Z have not been matched to that continuum register, nor to a mass scalar.

### 3. What is short-range exactly, including in the double divergence?

First-debt channel (3) contains true off-contact correlators with V and E. In a special combination, E cancels deterministically: since all site differences commute and E is alternating, define
```
P=Σ_μν D_ν D_μ S_μν=Σ_ν D_ν H L_ν,
W=Σ_ν D_ν H V_ν,       K=Σ_ν D_ν H J_ν=W−P.                      (5)
```
For any fixed even local O, ⟨K(x) O(y)⟩_c is a finite signed sum of true displacement contacts. The exact sufficient separation is: for every translate z of x occurring in D_ν H, no link/fermion varied by δ_ν,z occurs in the support of O(y), for each ν. The dual condition applies with x,y interchanged. This defines a cutoff-independent finite contact set for O=W,K,P: all three are explicit finite-stencil functions of original variables and contain at most a fixed-radius neighborhood. By (1),
```
⟨P(x)P(y)⟩_c − ⟨W(x)W(y)⟩_c
 = −⟨K(x)P(y)⟩_c − ⟨W(x)K(y)⟩_c  = 0 off that contact set.        (6)
```
No assumption about the magnitude of a signed covariance is used. In Fourier, Σ p_μ p_ν p_ρ p_σ b_k(S_μν,S_ρσ) is the even Fourier two-point function of P, hence agrees with that of W up to an *actual* finite-support contact polynomial. No use of the anti-vertex obstruction below is needed for (5)–(6). A norm bound for W–W is still missing; controlling even this one fully contracted longitudinal channel would not supply v(Z),u(Y), etc., individually. For a different fixed spectator such as the actual scalar mass, the one-sided version also holds off contact. Neither fact proves angular covariance decay or rotational restoration.

### 4. Why the remaining original fermion shear is not simply a spin change

Before testing flat fields one *can* remove one exact spin EOM term on **every** link history. This is specifically the zero external momentum (uniform insertion) identity, not a local k≠0 improvement for (3). Write C_μ=(T_μ+T_μ†)/2, ∇_μ=(T_μ−T_μ†)/2 on AP spinors, W_μ=I−C_μ (here W_μ is a hopping operator, not the breaking observable W in (5)). For μ≠ν set Σ=γ_μγ_ν/2 and B_μ=Σ_e [(D_W)_e^+−(D_W)_e^−]=−∇_μ+γ_μ C_μ, where the sum uses μ-links. Name the *whole* link-curvature term of uniform (30) inside its bracket
```
Fop_μν=−(1/4)Σ_{e=(x,μ)} X_{e,F_{νμ}(x)−Ad(U_e)F_{νμ}(x+μ)} D_W.
```
The antisymmetric **difference** of the kernels inside (30), with no extra 1/2 from antisymmetrization, is exactly
```
[Σ,D_W] −(γ_μ/2){W_μ,∇_ν} +(γ_ν/2){W_ν,∇_μ} + Fop_μν−Fop_νμ.     (7)
```
Indeed the −{∇_μ,∇_ν}/2 terms cancel between the two orderings without commuting transporters, and [Σ,D_W]=γ_μ∇_ν−γ_ν∇_μ by Clifford and spin-color commutation. Since ΣᵀC=−CΣ and tr Σ=0, the uniform Berezin variation δλ=Σλ gives ⟨(λᵀ C[Σ,D_W]λ/2) O⟩=−⟨δO⟩ with the full undivided Wilson integral; no force is induced by this *pure* constant spin variation. This removes just the first term for a spin-invariant spectator. In particular the trace obstruction below detects the residual from (7), not the continuum-leading spin generator. The Wilson second/first covariant-difference anticommutators suggest three derivatives only on suitably smooth fields. They are not uniformly small on arbitrary compact backgrounds, and both Fop terms stay. With nonconstant smearing additional hopping/weight commutators and derivative contacts appear as follows.

**Exact nonconstant extension and a quantitative single-particle bound.** For any complex periodic test f on the stress center indices (site multiplication also denoted by f), let g_μ=H_μ* f be the transverse average translated *backwards*; the star means transpose on counting measure, without conjugating f. Put δ_f=max_{x,ℓ}|f(x+ℓ)−f(x)|. In (30) the original smeared difference kernel for U_μν−U_νμ is
```
K_μν(f)= {B_μ(g_μ),∇_ν}/2 −{B_ν(g_ν),∇_μ}/2
        + Fop_μν(g_μ)−Fop_νμ(g_ν),   B_μ(g)=−P⁻_μ g T_μ +P⁺_μ T_μ† g .
```
Fop(g) weights each actual link derivative by the value of g at its lower endpoint. Let R=K_μν(1)−[Σ,D_W], precisely the last four terms of (7); define L_μ=B_μ(g_μ)−{f,B_μ(1)}/2 and Fdiff_μν=Fop_μν(g_μ)−{f,Fop_μν(1)}/2. Then
```
K_μν(f) = [fΣ,D_W] + {f,R}/2 + e(f),
e(f) = −{Σ,[f,D_W]}/2
       + {L_μ,∇_ν}/2 + [B_μ(1),[f,∇_ν]]/4 + Fdiff_μν
       − {L_ν,∇_μ}/2 − [B_ν(1),[f,∇_μ]]/4 − Fdiff_νμ,
‖e(f)‖_2→2 ≤ C δ_f, uniformly in volume, held link history, constant m.   (8)
```
Proof of equality: {{f,B},N}−{f,{B,N}}=[B,[f,N]] and {f,[Σ,D_W]}+{Σ,[f,D_W]}=2[fΣ,D_W] since f commutes with Σ. The charge-skew zero-trace change δλ=fΣλ gives the first term of (8) as the exact **smeared** microscopic spin EOM contact with its negative sign above, including f at the actual fermion factors of the spectator. No transformation of the links. To see the uniform bound, ‖g_μ−f‖∞≤3δ_f/2 by averaging over three backward corners, ‖[f,T_μ]‖, ‖[f,T_μ†]‖≤δ_f by AP transporter unitarity, ‖∇_μ‖≤1. Thus ‖L_μ‖≤Cδ_f and ‖[f,D_W]‖≤Cδ_f (the onsite term commutes). In each Fdiff hopping coefficient the single common factor is g_μ(x)−[f(x)+f(x+μ)]/2, of modulus ≤2δ_f, times the actual bounded curvature-difference link generator. Each oriented direction is a weighted shift, not a sum of its per-edge norms; its norm is bounded by the supremum coefficient with unitary transport. Thus both Fdiff also cost Cδ_f. This proves the uniform **one-particle** bound in (8). For e^{ikx}, δ_f=max_ℓ 2|sin(k_ℓ/2)|. The relevant Grassmann insertion is still λᵀCe(f)λ/2, not a scalar bounded by Cδ_f under the complete signed integration; volume/thermal contractions, division by physical a-powers and the R–spectator covariance remain unpaid. In particular (8) isolates a definite higher-difference input; it does not prove that (3)'s noncontact source is small.

Already on the flat original link field, at zero external insertion momentum (H_μ=1) the *integrated* fermion tensor has free vertex V_μν(p)=sin(p_ν) ∂_{p_μ}D_W(p) by (31), where D_W(p)=(m+Σ(1−c_ℓ))I+i Σγ_ℓ s_ℓ and c_ℓ=cos p_ℓ, s_ℓ=sin p_ℓ. Let M=Σγ_ℓ s_ℓ. M commutes with D_W(p), so tr_spin M[D_W(p),K]=0 for every spin matrix K. With color-entangling K use the full spin-color trace and M⊗I; the answer is multiplied by three. Non-diagonal momentum generators do not evade this test since the p,p block of a commutator is [D_W(p),K_pp] at the flat field. But
```
tr_spin M(V_μν−V_νμ)=4i s_μ s_ν(c_μ−c_ν).
```
Along the physical N multiple of 36 choose two spatial momenta π/2 and π/3, remaining spatial momentum 0, temporal AP momentum π/N. The answer is −i√3, independent of the constant sea mass; a periodic divergence at zero insertion momentum is zero. Thus the raw full integrated antisymmetric fermion kernel is not a periodic divergence plus a charge-skew change-of-basis commutator [D_W,K] identically on fields. The statement is about the kernel in (30), not its ensemble expectation, general EOM reductions with a Jacobian, improved definitions, or the size of its divergence at nonzero external momentum; at k=0 its contracted source vanishes automatically. This is not a counterexample to a continuum symmetric stress. Separated full V–S, E–S and their mixed estimates with original sources remain genuine tasks.

The diagonal traceless and off-diagonal symmetric hypercubic sectors are not equated here; trace is separate. The gluon and gluino normalizations need not coincide between these sectors (cf. Katz–Nogradi, arXiv:2611.40592, §3, as a caution only). Equation (1) fixes its own microscopic displacement; it does not identify every continuum EMT renormalization or its contact counterterms. Separate Z factors would change (3) by divergences of the reweighted differences unless matched explicitly.

**Replay.** verify_stress111.py checks exact 4D stencil operators on all 81 labels, signed BL/CL algebra, and a four-component Clifford/cyclotomic specialization on the admissible original spatial/temporal momenta, m=−1/7 only as an algebra check (the obstruction is m-independent). Stress111.lean checks the clearing of recentering multipliers, both bilinear accounts and the antisymmetric contraction. It does not formalize Berezin integration, E14, or a continuum estimate. No Codex or GitHub writes.
