# Actual all-V bare generated quadratic gap from independent coarse-root orbit variance

Issue #143 / PR #208, W5 (Issue #119), human Renko6626, OpenAI ChatGPT Dot. This is an actual bare direct odd-L generated **retained quadratic coefficient** estimate, not a bound on the full generated interaction. Original October source yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464, YM/RG/{Patch,Block,History}.lean and YM/Branch/Covariant.lean. Actual physical normalization and bare signed mass window: n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md at a901387556ac578738baa8c5e0c5360bcc865656, (1),(7),(10)-(13), and operator/open_covariance_supplier.md, same pin. Previously checked literal same-tag StepData.covary in quartic_fisher_obstruction.md §4. No changed regulator or source normalization.

**Result.** Fix one actual direct odd L≥3 bare step, fixed p>0, real compact V arbitrary including dense rough, the original Patch.Branches receipt, and compatible periods with at least two coarse cells per direction. At mass m=0 the exact body-normalized retained quadratic operator D_out(V,0) has Re D_out ≥ c_L,p/(1+β) I uniformly in volume, without a next pin or any chart price. This is stronger than finite-volume strict positivity or an exp(-Cβ) finite-energy bound, but it is NOT the β-independent next-stage admittance demanded by a bare gap calendar. An actual next pin adds a positive operator, and an explicitly restricted signed mass window is given below. No physical source radius shrink: extraction is exact degree two at zero original external sources.

## 1. Bare generated operator and a uniform diagonal energy floor

At fixed real compact U, let M=D_W(m)+Q^TQ, u=M^-1 Q^T v, D(U,m)=L(1-Q M^-1 Q^T). The complete normalized retained polynomial at zero external sources and no incoming W is E_{ν_{V,m}} exp(-χ^T C_c D(U,m)χ/2); its exact degree-two logarithm gives D_out(V,m)=E_{ν_{V,m}} D(U,m). The expectation is with the same actual positive Pfaffian scalar conditional law, including original tags and physical normalized noise. Unique skew C_c D and same linear averaging make the extraction literal. The root-fixed subgroup H acts trivially on the retained field; unsliced computation is equivalent to the rooted representative.

Write H(U)=Re D(U,0) in Hermitian operator sense. The physical Wilson identity (11) and Q adjoint give exactly
    v^* H(U)v = L[||v-Qu||² + (1/2) E(u)],
    E(u)=Σ_μ ||(T_μ-1)u||²,
at m=0. Indeed Re(u^*Q^T v)=Re(u^* M u), so completion of the square gives the claimed energy; no normality of M needed. For m≥0 the right hand side has the additional nonnegative Lm||u||². All nearest transports include the unchanged real thermal signs, hence are unitary. Thus H≥0.

We need a uniform lower bound on each diagonal block H_XX (not the whole H). Test v supported only at root/cell X and choose an adjacent distinct root Y. Let ell=2(L-1), A=||v-Qu||. Each root-to-cell path in raw Q has length ≤ell. By telescoping and Cauchy, the norm of transported u_y minus root u_{r_X} is ≤sqrt(ell E(u)); the actual positive normalized shortest-path combination preserves this inequality. The physical Q coefficient L^-2 on each of L^4 sites implies
    ||Q_Xu - L² u_{r_X}|| ≤ L² sqrt(ell E(u)).
Same for Y. Each signed shortest path from r_X to r_Y of length L gives
    | ||u_{r_X}|| - ||u_{r_Y}|| | ≤ sqrt(L E(u)).
Each of these separate path bounds may use the whole E; it is a diagonal-block estimate, no summation of overlapped paths. As v_Y=0, triangle including the two errors v_X-Q_Xu and v_Y-Q_Yu yields
    ||v_X|| ≤ sqrt(2) A + L²(2 sqrt(ell)+sqrt(L)) sqrt(E(u)).
Thus, with b_L=2+2L^4(2sqrt(ell)+sqrt(L))²,
    H_XX≥d_L I,  d_L=L/b_L >0.
This does not assert a uniform global massless Schur gap. It is valid for arbitrary compact links U and original thermal seam because all path transports preserve norm. The same diagonal bound holds for nonnegative m in the admitted bare window.

## 2. Exact coarse gauge-orbit mixture with original tags

Take one fundamental SU(2) g_X per coarse root and extend it constantly to its whole fine centered cell (the earlier quartic gauge orbit). The map U→U^g preserves original fine product Haar (or rooted forest trunk Haar slice), Wilson energy, bare Pfaffian ratio, and every original same-tag likelihood pointwise, including zero-likelihood tags. The last is exactly the same-tag proof inside StepData.covary (Covariant.lean: local equality he via frame_gauged and bond_gauge, followed by predictor covariance through updateGauged and bond_gauge), not a smooth branch assumption. The predictor transforms P_b(U^g,k)=g_X P_b(U,k) g_Y^-1 for b=XY. The original fixed V is NOT gauged simultaneously. On retained spin-color vectors, D(U^g,m)=R_g D(U,m) R_g^-1, where R_g is real orthogonal adjoint at each coarse root and identity on spin. These follow from covariance of all raw Q shortest paths and thermal Wilson hoppings; the fermion Pf ratio is invariant by similarity of M and oriented Pf sign (13).

Insert normalized coarse product Haar dg into both physical integrals using fine Haar invariance. Conditional on arbitrary reference U,k with positive tag likelihood, the orbit variable g has actual conditional density proportional to
    Π_{b=XY} exp[(βp/2) tr(V_b g_Y P_b(U,k)^-1 g_X^-1)]             (1)
against product dg. All scalar factors not depending on g cancel; the target V stays fixed and the pin normalizer and exp(-βp) per bond also cancel. This is a disintegration of a joint representation of the same actual measure, not an assertion that U,k under their original posterior are independent. Zero tags contribute zero and are never divided out. The remaining distribution of reference U,k is positive and arbitrary for the conditional bound below.

Choose a proper coloring of the coarse nearest-neighbor graph with q≤9 colors (maximum degree 8; greedy coloring); actual even coarse periods permit q=2. Loops are excluded by period≥2; parallel bonds are counted with multiplicity. Conditional on all g outside a color class I, the law of g_X for X∈I is a product, since every factor (1) touches at most one member. For each X, the sum of incident log terms is linear in the four real quaternion coordinates x of g_X and has form h_X·x, ||h_X||≤8βp. Each summand is the scalar part of a unit product times βp, including inverse orientations; multiplication/inversion are real orthogonal linear maps on quaternion coordinates when all other factors fixed. Thus g_X has exactly the sphere density proportional to exp(κ t) after a fixed group translation, where κ=||h_X||∈[0,8βp], t=real part of translated g. This statement does not require V near any flat reference.

## 3. Uniform polynomial adjoint variance of the one-site orbit law

For Haar probability on S³ tilted by exp(κ t), t∈[-1,1], symmetry under conjugation implies E Ad(g)=r I_3. The exact quaternion trace of Ad(g) is 4t²−1; thus r=(4 E t²−1)/3 ∈[-1/3,1], and
    1-r² ≥ (8/9) E(1−t²).                                (2)
A fixed translation in SU2 multiplies the adjoint mean by an orthogonal matrix; the same r and squared mean norm hold for Ad(g)^-1. For any complex spin-color v_X, the exact squared-norm variance is (1-r²)||v_X||².

We prove E_κ(1−t²)≥3/[4e²(1+κ)]. At κ≤1, normalized density ≥e^-2 and Haar E(1−t²)=3/4. At κ≥1 use the one-coordinate sphere integration by parts (or real Haar marginal t density proportional sqrt(1−t²)):
    κ E_κ(1−t²)=3 E_κ t.
The endpoint term from differentiating exp(κ t)(1−t²)^(3/2) vanishes at ±1. Also d/dκ E_κ t=Var_κ t≥0, and
    E_1 t = E_Haar[t sinh(t)]/E_Haar[e^t] ≥ E_Haar[t²]/e =1/(4e).
The scalar inequality t sinh t≥t² holds for |t|≤1 (indeed all real t), and E_Haar t²=1/4 by rotational symmetry. Hence for all κ≥0,
    1-r² ≥ c_0/(1+κ), c_0=2/(3e²).                    (3)
This is a normalized one-site compact conditional variance bound, not a Gaussian approximation.

## 4. Sum of site variances via conditional independence and positivity

Fix the reference U,k and test retained v. On one class I, hold all outside g fixed. Write z=R_g^-1 v, μ=E(z | outside). The Hermitian positive matrix H(U) is fixed, independent of g. Exactly
    E[z*H z | outside]=μ*H μ + E[(z−μ)*H(z−μ) | outside].
All centered cross-site terms in the latter vanish by conditional independence of the g_X in I, including complex spin-color entries; outside terms vanish identically. The first term is nonnegative. Use the diagonal bound d_L and (3) at each site:
    E[z*H z | outside] ≥ d_L c_0/(1+8βp) Σ_{X∈I} ||v_X||².
Integrating outside keeps exactly the same deterministic bound. This inequality holds separately for all q color classes and the same entire orbit expectation. Summing and dividing by q, then averaging over the positive reference U,k distribution in §2, yields
    Re⟨v,D_out(V,0)v⟩ ≥ [d_L c_0/(q(1+8βp))] ||v||².       (4)
Set g_orb(β)=d_L c_0/[q(1+8βp)] ≥ [d_L c_0/(q max(1,8p))]/(1+β). Arbitrary real compact V, volume-independent, no rough denominator loss or locality assumption. Nonnegative admitted m obeys same by replacing H by Re D(U,m) in §1.

For negative signed m in original |m|≤γ, pointwise resolvent identity with both inverse bounds ≤γ^-1 and compact ||Q||≤1 gives
    ||D(U,m)-D(U,0)||≤L |m| γ^-2.
Apply (4) to D(U,0) under the **mass-m** reference U,k distribution, where its orbit Gibbs law (1) is unchanged since the mass-m Pf is gauge invariant. Do not compare different physical posterior expectations. Consequently Re D_out(V,m)≥(g_orb(β)−L|m|/γ²)I for m≤0. At |m|≤γ² g_orb(β)/(2L) this gives g_orb/2. The actual next real compact normalized pin Q'(V)^TQ'(V) is positive, hence also has this lower gap; inverse bound ≤2/g_orb. This is quantitative but of order β, not the required fixed-stage next inverse constant. No claim that a particular changing mass calendar obeys this narrower condition or that actual generated interactions preserve the orbit structure.

## 5. Nearly matching power upper bound on the actual flat massless unpinned gap

For comparison, the known actual uniform fixed-flat RMS lemma actual_local_rms_bridge.md §7 at 49502aa352ee30e68de972511631095af066b8d6 gives, at V=I and fixed L,J,p, the actual local adjoint link defect moment σ²=O(logβ/β), uniformly in all compatible periods and no global-good event. It includes the exact Pf and all tagged conditional likelihoods via entropy and coarse translation invariance. Use its RMS inequalities (1),(2) on deterministic test vectors only. Denote D_out at m=0 by D_out, the identity reference by Q0,M0,D_W0, and set ℓ=2(L−1).

Choose a normalized coarse Fourier vector v, spatial momenta zero, temporal k0=π/n_t for antiperiodic spin (k0=0 for any periodic temporal convention). Place the seam on a cell boundary by the original signed change of basis as in quartic_fisher_obstruction §4. Let k=|exp(i k0)−1|, u0=Q0^T v. Then ||u0||=||v||=1 and Q0u0=v. At flat identity Q0^T extends the normalized v to cellwise constant fine values. Only temporal cell-crossing shifts contribute differences, with the exact matched sign on the seam; hence ||D_W0 u0||≤2k and (Σ_μ ||(T_μ0−1)u0||²)^{1/2}≤k. For actual sliced U set u=M_U^-1 Q_U^T v as in §1. The exact residual identity
    u−u0=M_U^-1[(Q_U^T−Q0^T)v − (M_U−M0)u0 − D_W0 u0]
gives, by the uniform bare gap and prior deterministic-vector RMS bounds,
    Z := (E||u−u0||²)^{1/2} ≤ γ^-1[(8+3ℓ)σ+2k].
The actual Q_U is contractive, so (E||v−Q_Uu||²)^{1/2}≤ℓσ+Z. In the direct-sum Hilbert space of the four unitary Wilson differences, decompose each (T_μ(U)−1)u into the flat deterministic difference on u0, the defect ΔT_μ applied to u0 (RMS≤σ), and (T_μ(U)−1)(u−u0) (RMS≤2Z by unitarity). Hence
    (E E(u))^{1/2}≤k+2σ+4Z.
Substituting the exact Schur energy of §1 gives the actual test-vector upper bound
    λ_min(Re D_out(I,0)) ≤ Re⟨v,D_out(I,0)v⟩
           ≤ L[(ℓσ+Z)²+(k+2σ+4Z)²/2]
           = O(logβ/β + n_t^-2).
The constants depend only on fixed L,J,p; period can grow arbitrarily, e.g. n_t≥sqrtβ with the original integer divisibilities and nonwrapping. This proves a genuine β-power match up to log between (4) and this unpinned upper, without relying on growing-volume global-good concentration. It also proves that β-independent coercivity of the generated *unpinned* quadratic cannot hold over even the flat massless family. This in no way refutes the uniform **next pinned** gap: the next raw identity pin does not annihilate this slowly varying Fourier mode, and the prior flat next-pin admission is fully compatible.

## 6. Scope and limitations

The result concerns exact actual bare-input generated degree two, uniformly on dense rough or clean V, without any assumed connected-chart source estimate or source small radius. It does not prove a β-independent D_out gap or a β-independent next pinned gap, nor local covariance words or all-grade complete source locality, nor interacting generated-body admission. In particular positivity alone is insufficient for the next gap calendar, and at flat massless background low thermal Fourier modes can make unpinned gaps tend to zero (quartic_fisher_obstruction §4); the next pin may remove these. It does not refute the existence of a stronger approximation at fixed V or on a chosen moving stage.

## 7. Verification

Lean `AllVOrbitQuadraticGap.lean` contains seven supporting scalar/finite summation declarations (Schur completion, diagonal floor, adjoint variance, radial polynomial rate, factorized centered cross term, color average, signed mass reserve), all compiled exit 0 with only standard propext, Classical.choice, Quot.sound. The written Haar integration by parts, physical group covariance and matrix estimates are not represented as formalized. Exact rational script `verify_all_v_orbit_quadratic_gap.py` passed 30 quaternion adjoint traces, 15 radial orbit variance identities, 225 independent PSD energy decompositions and 216 orbit log-factor separation identities, with a correlated-orbit negative control. The finite rotation sets are algebra checks, not simulations or discrete replacements of true continuous Haar.

Independent proof_audit reviewed the diagonal floor, exact mass-preserving same-tag orbit mixture, S³ integration by parts and adjoint variance, conditional independent PSD energy decomposition, and signed-mass correction; PASS, with independent Lean/Python replay (six initial lemmas plus exact controls). The same reviewer then separately checked §5's thermal seam, cellwise Fourier test, actual fixed-flat moment citation and deterministic RMS residual constants; PASS. The subsequently added seventh `radial_rate` scalar lemma was recompiled with exit 0 and the same standard axiom list. No external human review or milestone claim.
