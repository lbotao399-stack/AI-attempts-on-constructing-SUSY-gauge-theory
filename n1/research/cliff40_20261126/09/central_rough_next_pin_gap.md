# Actual uniform next-pin gap on the adjoint-gauge-trivial dense-rough domain

Issue #143 / PR #208; W5 (Issue #119), C15/C16 bare interface. Human operator Renko6626, OpenAI ChatGPT Dot. Actual W5 direct odd-ratio bare block: a901387556ac578738baa8c5e0c5360bcc865656, n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md (1),(7),(8),(10)–(13), and operator/open_covariance_supplier.md. Actual October archive yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464, YM/RG/{Patch,Block,History}.lean, YM/Branch/Covariant.lean. Previous source-pinned receipts: coarse_lift_reference.md and actual_local_rms_bridge.md at 49502aa352ee30e68de972511631095af066b8d6, dense_rough_scope.md §1, all_v_orbit_quadratic_gap.md. This is a direct uniform next gap on a genuinely dense rough output family; not a changed physical regulator, source radius, or a proof of every-C15/C16 admission.

**Result.** Fix the actual bare direct odd ratio L≥3, actual next odd ratio L'≥3, original Patch.Branches, compatible periods/cells and matched thermal signs. Let V be an arbitrary compact SU(2) coarse configuration whose adjoint links are gauge-trivial on the coarse periodic lattice: equivalently a periodic SU(2) coarse gauge transform sends every positive link to ±I. Its fundamental plaquettes need not be flat, sparse or small. For every β≥0 and all p in the physical positive pin domain, at m=0 the exact generated retained quadratic operator with the actual next physical Q'(V) pin obeys
    Re[D_out(V,0)+Q'(V)^T Q'(V)] ≥ g_cent I,
    g_cent = min(1,1/[3 C_L C']),
    C_L = max(40,10 L^4(8 ell+L))/L, ell=2(L−1),
    C' = L'^3(L'^2−1)/8.
All constants independent of β, volume and the chosen central sign pattern. Nonnegative admitted masses preserve this. A signed mass correction is given below. This is for bare incoming W=0 and zero other external sources, exact retention of degree two, not an arbitrary interacting body or local-word derivative price.

## 1. All-compact energy inequality with actual straight coarse transports

On each compact fine U let M=D_W(0)+Q_U^T Q_U and D(U,0)=L(I−Q_U M^-1Q_U^T), the physical L exactly as in W5 (7). Let v be any coarse spin-color vector and u=M^-1Q_U^T v. Define
    A=||v−Q_U u||,
    E=Σ_{positive fine bonds e=xy} ||u_x−T_e(U)u_y||².
Here T_e includes the actual thermal ± sign and adjoint transport, acting trivially on spin except that sign. Each is real unitary on the color-spin space, reverse is adjoint. Exact Schur completion, using (W5 (11)) and Re⟨u,M u⟩=Re⟨Q_Uu,v⟩, gives
    Re⟨v,D(U,0)v⟩=L(A²+E/2).                       (1)
At m≥0 W5 admitted mass, use M(m), u(m) and add L m||u||² to the RHS, so the same lower remains.

For each centered coarse cell X, root r_X, let E_X be the portion of E from all internal positive fine edges. The cells have disjoint internal edges, Σ_X E_X≤E. Each actual within-cell normalized raw Q row uses coefficient L^-2 per fine site and the positive average of all its shortest root-to-fine paths. Those paths remain in this cell, length≤ell=2(L−1). Telescoping along the actual signed unitary paths and Cauchy gives, for each fine endpoint y, ||T_path u_y−u_{r_X}||≤sqrt(ell E_X). Therefore
    b_X := ||(Q_Uu)_X−L²u_{r_X}|| ≤ L² sqrt(ell E_X),
    Σ_X b_X²≤L^4 ell E.                              (2)
There is no assumption Q_U coisometric at arbitrary U, and no replacement by a forest-only average.

For each positive coarse bond b=XY in one coordinate direction, let W_b(U) be the actual straight length-L fine root-to-root product. Write R_b for its adjoint including the same physical fine-product thermal sign. The straight positive root segments for all coarse bonds in one axis partition the fine edges of their corresponding coordinate root-lines; distinct transverse root lines are disjoint; different axes use different positive edges. Thus each positive fine edge is used at most once in the entire straight roster. Cauchy on each length-L path yields
    Σ_{b=XY} ||u_{r_X}−R_b u_{r_Y}||² ≤ L E.           (3)
This is true on periodic compatible lattices (including the wrap segment); assume the actual period margin, no repeated edges. The physical thermal seam is placed on the cell boundary with matching coarse sign by the exact field rephasing already used in coarse_lift_reference §1. If using a different representative for thermal signs, rephase fine/coarse and next Q' together. No physical seam is dropped.

For each bond, set a_X=||v_X−(Q_Uu)_X|| and c_b=||u_{r_X}−R_b u_{r_Y}||. Unit norm of R_b gives
    ||v_X−R_b v_Y|| ≤ a_X+a_Y+b_X+b_Y+L² c_b.
Square by five-term Cauchy and sum all positive oriented coarse bonds. In four dimensions each site appears as endpoint eight times, counting multiplicity. By (2),(3),
    Σ_b ||v_X−R_b v_Y||²
      ≤ 5[8 A²+8 L^4 ell E+L^5 E]
      ≤ C_L Re⟨v,D(U,0)v⟩.                         (4)
Here C_L=max(40,10 L^4(8 ell+L))/L, using (1). The same holds for m≥0. This compares to physical straight transports, not actual tagged predictors and not the prescribed V. It holds for every real compact U, no closeness of any holonomy assumed.

## 2. Actual fixed central background: full global color orbit removes arbitrary straight transports in the energy bound

Consider first any literally central V_b∈{I,−I}, with any sign roster and any plaquette signs. Let ν_{V,m} be the same actual normalized positive tagged fine conditional law with original Wilson action, Pfaffian and original tag likelihood and noise. At an arbitrary nonzero p the noise is fixed-target, not replaced by an adjoint penalty. For a constant fundamental g at all fine sites, V is exactly fixed under this same coarse global conjugation, even when its fundamental plaquettes are −I. The original StepData.covary proof in Covariant.lean (same-tag equality via frame_gauged and bond_gauge, and predictor equivariance through updateGauged) gives exact invariance of the original likelihood and pin noise under U→gUg^-1, with tag held fixed. Fine Haar, Wilson action and positive oriented Pf ratio are invariant (unitary/orthogonal similarity of the Wilson M and charge blocks). Thus ν_{V,m} is invariant under this global conjugation for every β and every sign pattern, regardless of branch smoothness.

At W=0 the actual normalized retained source polynomial is E_{ν_{V,m}} exp[-χ^T C_c D(U,m)χ/2]; its logarithm's degree-two coefficient is exactly D_out(V,m)=E D(U,m). No arbitrary approximation/reference is inserted. This exact extraction is invariant under root-fixed slice gauge (the slice gauge fixes the retained endpoints). For m≥0, average (4) under ν and insert independent global probability Haar g on SU2 using the just-proved actual invariance. The color rotation transforms each straight gauge transport by conjugation. If R is the real adjoint of the fundamental straight product (without the scalar spin seam), then
    E_g [Ad(g) R Ad(g)^-1] = r(R) I_3,   r(R) = tr(R)/3 ∈[-1/3,1].
Indeed the average commutes with every SO3 rotation, so is scalar, with trace unchanged; actual rotations have eigenvalues 1,e^{iθ},e^{-iθ}. This remains valid acting on arbitrary complex spin-color vectors. For each fixed U and bond let s_b∈{±1} be the unchanged thermal sign of this coarse straight product. Write x=v_X and y=s_b v_Y. Then
    E_g ||x−Ad(g) R Ad(g)^-1 y||²
       =||x||²+||y||²−2r Re⟨x,y⟩
       =[(1+r)/2]||x−y||² + [(1−r)/2]||x+y||²
       ≥ (1/3)||x−y||².                             (5)
The lower is independent of R; equality occurs for R a π rotation and y=−x. We do not assume pointwise U nearly central, nor any positive lower on each bond's original target likelihood. This is actual global conjugation averaging, not a change to scalar β noise or independent root rotations.

Sum (5) and average over U,k using (4) to get
    Re⟨v,D_out(V,m)v⟩ ≥ [1/(3 C_L)] W_free(v),   m≥0,  (6)
    W_free(v)=Σ_{positive coarse b=XY} ||v_X−s_b v_Y||².
This is a β-independent coarse **free signed gradient** lower, not a β-independent unpinned gap (the free low modes remain). The all-V orbit c/β gap of the preceding note is consistent. Central target V is essential for exact full color conjugation invariance; arbitrary fixed V does not admit it.

## 3. The actual next pin, signed mass, and a genuinely dense rough family

For central target V the actual next raw normalized odd-ratio L' all-shortest-path spin-color Q'(V) uses adjoint transports of V, hence the gauge transports are identity on every coarse bond, with unchanged thermal signs. It is literally the free signed Q'_0, not a redefined block norm. W5 (8) applied at the next ratio on this actual coarse lattice gives
    ||v||² ≤ ||Q'(V)v||² + C' W_free(v),
    C'=L'^3(L'^2−1)/8.
Combining with (6) gives the claim:
    Re⟨v,[D_out(V,m)+Q'(V)^TQ'(V)]v⟩
        ≥ g_cent ||v||², g_cent=min(1,1/[3 C_L C']), m≥0.  (7)
The required next bare pin (b=1 at its Gaussian normalization) is unchanged.

For actual signed bare |m|≤γ, γ=2/[L³(L²−1)], the pointwise compact resolvent gives
    ||D(U,m)−D(U,0)|| ≤ L|m|/γ².
For m<0, evaluate (1)–(6) with D(U,0) but with the SAME mass-m conditional ν_{V,m}; it is positive and invariant under the same global color orbit, so all proof steps still hold. Do not subtract two unrelated mass laws. Then
    Re[D_out(V,m)+Q'(V)^TQ'(V)]≥(g_cent−L|m|/γ²)I.
At |m|≤min(γ,γ²g_cent/(2L)) this is g_cent/2, which gives inverse norm ≤2/g_cent by accretivity. Uniform over β and volume, but no claim that a chosen signed mass trajectory or varying-ratio calendar has this reserve.

More generally suppose V^h is central under a periodic coarse lattice fundamental gauge h. Extend h constantly in each underlying fine cell. By original kernel covariance with transformed target V^h, positive body invariance, Q path covariance and the exact physical D source transformation, D_out(V^h,m)=R_h D_out(V,m)R_h^-1. Actual next Q' transforms by Q'(V^h)=R_{h,next} Q'(V)R_h^-1, where R_{h,next} acts at embedded next roots. Hence its Gram and the sum in (7) are unitarily conjugate; the same gap holds at V. The hypothesis is precisely periodic adjoint **gauge-triviality**, not merely vanishing adjoint plaquette curvature with arbitrary adjoint torus holonomies.

For a genuinely dense rough example on periodic even coarse side lengths, set V_1(X)=(-1)^{X_2}I, V_2=V_3=V_4=I. Every positive (1,2) fundamental plaquette is −I, all other orientations I, hence its chord is 2 at every site of this orientation. This is central without any gauge. In addition the earlier dense rough constant V_1=i,V_2=j,V_3=V_4=I example has every (1,2) plaquette −I and is gauge-equivalent to central on periods divisible by four, by the explicit periodic h_X=i^{X_1}j^{X_2} or its inverse with matching gauge convention (Ad i,Ad j commute and square to I). Thus (7) is a nonempty actual fixed-target all-temperature next gap even on a maximally dense deep fundamental curvature family excluded by the preceding weak/sparse likelihood transfer route. No marginal suppression or favorable rare-event estimate is used.

## 4. Actual next effective inverse: endpoint metric decay only

The uniform gap also supplies a β-independent endpoint-only inverse estimate on this domain. Use the original coarse nearest-neighbor periodic taxicab metric d (sum of the four circular coordinate distances), which is 1-Lipschitz under one coarse shift. Let α=log(1+γ/16). The known bare fine-cell Combes–Thomas estimate of actual_local_rms_bridge.md §5 on the stated pin follows directly by weighting fine sites by e^{α d(parent,X0)}: Q_U^TQ_U is wholly within each centered cell; the eight Wilson hopping operators each have norm≤1 and move at most one parent cell. Their sum changes under conjugation by at most 8(e^α−1)=γ/2 in norm (unchanged thermal sign is unitary). The original compact bare M inverse at |m|≤γ has norm≤1/γ, so the conjugated inverse has norm≤2/γ by the geometric resolvent series. Reading its cell blocks about any base gives
    ||(M_U^-1)_{XY}||_op ≤ (2/γ) exp(−α d(X,Y)).
The physical row Q_U is a contraction on its own cell; hence for X≠Y the generated physical coarse matrix (expectation over the SAME actual law) obeys
    ||D_out(V,m)_{XY}||_op ≤ (2L/γ) exp(−α d(X,Y)).        (8)
The diagonal identity term is untouched by conjugation. All bounds are for coarse spin/color block operator norms, and apply to every real compact V in the bare law; no coefficientwise local gauge-read assertion follows from them.

For the actual next raw normalized Q'(V), each next-root-to-coarse-site matrix block is L'^(-2) times a convex average of unitary signed transports. Its norm is ≤L'^(-2) and each coarse site belongs to exactly one next cell. Thus B=Q'(V)^TQ'(V) is supported within each next cell, each block norm ≤L'^(-4), and both absolute block row and column sums are ≤1. Its endpoint radius in d is R'=4(L'−1). These facts hold for all compact V; no need coisometry. In particular they hold on the central-gauge domain of the theorem.

Let A=D_out+B have accretivity gap g>0, take g=g_cent for nonnegative admitted masses and g=g_cent/2 in the negative signed mass reserve of §3. Fix a coarse base X0, weight W_θ(X)=exp(θ d(X,X0)). For every pair X,Y,
    |W_θ(X)/W_θ(Y)−1| ≤ exp(θ d(X,Y))−1.
For each fixed X on the finite torus choose for every Y its unique representative displacement in each integer coordinate of least absolute value (one fixed tie convention when the period is even). The map is injective into Z⁴ and d(X,Y)=|z|_1 for these displacements. The same construction works at fixed Y. Therefore (8), the block Schur norm bound using both rows and columns, and exp(x)−1≤x exp(x) give
    ||W_θ D_out W_θ^-1−D_out||
      ≤ θ (2L/γ) Σ_{z∈Z⁴} |z|_1 exp(−α |z|_1/2),   θ≤α/2.
The sum is finite, and equals 4[2q/(1−q)^2][(1+q)/(1−q)]^3 for q=exp(−α/2). For the next B the same block row/column argument gives
    ||W_θ B W_θ^-1−B|| ≤ exp(θR')−1 ≤ 2θR',  θR'≤1/2.
Set C_CT=(2L/γ)Σ_{z∈Z⁴}|z|_1 exp(−α |z|_1/2)+2R', and choose
    θ=min(α/2, 1/(2R'), g/(2 C_CT))>0.
Then ||W_θ A W_θ^-1−A||≤g/2. The original ||A^-1||≤1/g follows from accretivity; the inverse of the conjugated A is bounded by 2/g via its geometric resolvent series. Reading the XY block with X0=Y gives the actual inverse endpoint bound
    ||(D_out(V,m)+Q'(V)^TQ'(V))^-1_{XY}||_op ≤ (2/g) exp(−θ d(X,Y)).       (9)
It is uniform in β, volume and central sign pattern on the declared domain, with constants only fixed ratios and signed mass reserve. Multiplying by the original unitary charge matrix on the appropriate side gives the same bound for the associated Majorana covariance. This is endpoint spatial decay of the **actual** next effective quadratic inverse, not a proof that its coefficients are LocalOn functions of coarse link collars or have W5 ordered derivative/complex germ prices. In particular no inversion or endpoint estimate here transfers the entire generated connected interactions.

## 5. Scope

This proves actual bare generated degree-two next-pin admission on the declared dense rough central-gauge domain. It does not establish arbitrary noncentral rough V or adjoint-flat nontrivial holonomy, all-grade source/connected activities, uniform LocalOn, any later interacting output or signed mass/calendar beyond displayed restrictions. The main ingredient unavailable for generic fixed V is exact Haar global conjugation symmetry; one cannot arbitrarily average the target or change the compact physical noise. The actual next-pin gap is not inferred from unpinned covariance or source radius adjustments. Original chart equality and all remaining Issue #143/144/145/146 requirements remain open.

## 6. Verification and independent scope review

Lean `CentralRoughNextPinGap.lean` compiles in the isolated Lean 4.36/Mathlib 4.36 audit environment (exit 0, all seven printed axiom lists contain only propext, Classical.choice, Quot.sound). It verifies five-term Cauchy, conjugation scalar gradient identity and lower, energy coefficient price, next-pin Poincare combination, signed-mass reserve and the CT half-gap scalar inequality; it does not formalize the physical Haar disintegration, full matrix resolvent or original Lean 4.32 archive. Exact script `verify_central_rough_next_pin_gap.py` exit 0: 90 rational adjoint conjugation/edge-energy cases, 6 exact periodic straight-path incidence cases, 240 central sign/gauge cases, 400 scalar energy/gap cases, 14,844 periodic metric/conjugation and normalized next-block row controls, including sharp factor 1/3. Finite octahedral rotations are an exact algebra control of the conjugation formula, not a replacement of continuous physical Haar.

Independent proof_audit separately reviewed the physical W5 (7),(8),(10)–(13), literal same-tag fixed-V covariance, exact Schur-to-straight geometry, signed next pin, central dense rough examples, same-law mass correction and §4 block CT endpoint estimate with periodic minimal representatives. PASS. Independent final Lean/Python replay all seven and all exact counts PASS. No external human referee, official milestone claim, or criterion change.
