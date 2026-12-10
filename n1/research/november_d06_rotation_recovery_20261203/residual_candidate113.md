# R113: two true compact Haar residuals in the original stress, and separated Ward error

**Scope.** D06 / Issue #300 / PR #303 (`253b357b89ff41b7df4a652c2d87f695728e4300`), human operator Renko6626. Native Dot research lane; no Codex. Original Wilson–Majorana, on the intersection of the R95 and R111–112 hypotheses (strict inner negative subpole, common all-AP even torus, K_cal=1). Same unmodified E14 (19),(8),(30) common-cell stress, same actual full displacement (4)–(5),(23). No new stress improvement, no tilted transfer, no assertion of physical-scale stress conservation. All expectations unless marked original signed are the positive compressed actual μ_r of R78, not a mass mixture, positive transfer assertion or gauge-only replacement. Each bound is per admitted mass before any permitted common average.

**Delta.** Instead of applying R95's exterior Ward to one stress leg against the norm of an untouched spectator, extract its **actual compact Haar score as a smooth local random variable**. The residual has L²=O(β^-1/8+η). At separation >C(r+β^1/4), remove both scores by exact compact Haar integration, because the second score's vector field moves none of the first residual's complete read. Thus the full positive first-mark stress covariance has additive far floor O(β^-1/4+η), not O(β^-1/8), and the actual E–S and HV–S noncontact signed stress covariances inherit bounds below. This is an inverse-logarithmic gain at genuine growing separation. It remains far from the donor's physical a powers.

## 1. Inputs, actual full source, and support

* R78 `compressed_gibbs_heatbath.md` 69cec95f49d52927e6a12e564e7cd27e2de68d43 §§1–2: density w=Z_r^-1 exp(-β E+F_r) relative to finite product Haar, smooth and strictly positive; F_r polynomial trace splits into local densities of complete read radius O(r), r=ceil(Cβ²logβ). Fixed grouped real gauge-direction jets bounded polynomially in β, no winding for late N; native fixed compatible source jets restored through a superpolynomial signed-comparison error. In particular F_r'[J_x] for any fixed finite-support microscopic compatible local J_x has complete read radius O(r) about x (every differentiated trace word passes through one of the finite J_x matrix blocks; J_x itself has fixed local read). No bound on an unnormalized sum of arbitrarily many source labels used here.
* R95 `actual_quantitative_maxwell.md` 501831e0ab5fa1987532bb0e93731e3199a712a7 (3)–(8), R84 plaquette moments (same pins as R112): compact local Hodge vector field for a stored face/color, chosen in an embedded centered coordinate-tree chart of radius C L, L=floor(β^1/4). Its moved stored links lie in that chart. The deterministic Green kernels, their decomposition, and its actual L^s estimates are used below, not just the dual exterior bound (8).
* R111 `native_stress_candidate111.md` 4bdf72ddcc85b10cab6873270fa63bec573754a5 equations (1)–(3) and `stress_contact_thermal_candidate.md` a24c2d5642d9be4d0cf15662929cd505b505bdb7 §2 (native signed Hessian comparison) and §3 Eq.(2) (first marks). Unmodified common-cell S, and E its exact antisymmetric part. E has **only** the fermionic first mark (both original gauge and Haar are exactly symmetric in this representative). The fixed J matrices for S and E obey real Majorana and γ₅ compatibility and have fixed support; direct crossed loop bound Cβ²exp(-cd∞/β) for either pair follows from the same finite-rank Γ resolvent estimate. Each centered fermionic first mark has uniform L² ≤Cβ^-11/20 by the R111 local fixed-source constancy bound; Haar fluctuation L² ≤Cβ^-1. Finite shifts and combinations preserve these bounds. At separated anchors a fixed translated displacement contact vanishes in the **original signed** normalized Ward identity.
* R112 `stress_diagonal_soft_mass_candidate112.md` 35317fa759ead0ee93c1392dee6867fc0c37fd3f §1: complete common-cell gauge first mark g_x is β/4 times a fixed finite quadratic clover combination of scaled face colors F_p in one rooted chart around x (rail replacement included), uniform all fixed L^p moments. R112 gauge quadratic comparison and full first-mark covariance uniform O(1) at every separation also follow from these moments and the R111 first-mark bounds. Use R112 `ward_contact_clearing_candidate112.md` 66607de84cff9c49eacc43a35ce1d7aea2af2f3c for the true local contact subtraction at both BL/DC low bins if needed, not a replacement Ward law.

## 2. Exact single quadratic score extraction in the actual measure

Write F_u=scaled real face/color for a specific oriented stored face u in the R95 local rooted chart. For a test face/color unit u, R95(5) supplies deterministic compact h and t and remainder w_u with

    u=d_1h+d_2^*t+w_u,   ||h||_1+||t||_1<=C L.

For each of these finite forms use the same local rooted coordinates F(·). Write X=V_h for the real, smooth compact Haar vector field of R95(7): left multiply link e with color coefficient Ad(g_z^-1) h_e, where g_z is the fixed ordered rooted tree word. This is globally smooth on the compact link spaces; no singular gauge fixing or branch. For a face/color v in the fixed local stencil, set

    Score_(u,v) = -4 β^-1/2 div_{μ_r}(F_v X)
    div_{μ_r}(F_v X)= X F_v + F_v (div_Haar X - β XE + X F_r).

The symbol E in XE here is the Wilson gauge action energy, **not** antisymmetric stress. The positive smooth density justifies this ordinary integration-by-parts score; it is real with finite polynomial supremum. For every smooth B on the finite link configuration space,

    E_μ[Score_(u,v) B] = 4 β^-1/2 E_μ[F_v X B].                      (1)

In particular its mean is zero and the pairing is exactly zero when B's complete read avoids all moved links of X. This holds even if the coefficients of X themselves depend on links also read by B; no independence required. The identity extends to bounded B measurable on the fixed exterior by compact-coordinate Fubini. We use only smooth polynomial/compressed marks below.

There is a **pointwise** identity on the entire compact history,

    F_u F_v - 4 P_(v,u) = Score_(u,v) + R_(u,v),                       (2)
    R_(u,v) = F_v [F_u - 4 sqrt(β) XE]
          + 4[β^-1/2 X F_v - P_(v,u)]
          + 4β^-1/2 F_v[div_Haar X + X F_r].

This is exactly the signed product-rule expansion of the displayed density divergence, not a conditional residual guessed from expectation. P is the infinite-lattice exact Maxwell Hodge face projector of R95, evaluated at a fixed pair of stored chart faces; its coefficient is deterministic.

For every fixed s in (1,2), choose s' in (s,2) and p finite with 1/s=1/s'+1/p. By R95(4)–(7) and uniform fixed F_v moments,

    ||F_u - 4 sqrt(β) XE||_(s')
      <= ||F(w_u)||_(s') + ||F(d_2^*t)||_(s')
           + ||F(d_1h)-4 sqrt(β) XE||_(s')
      <= C_(s') [L^-1/2 + L^(3/2)/sqrt(β)],
    ||β^-1/2 X F_v - P_(v,u)||_s
      <= C_s [L sqrt((1+L)/β) + L^-4],
    β^-1/2 ||F_v (div_Haar X + X F_r)||_s <= C_s L/sqrt(β).

For the last line use the actual R95(7) L² drift bound, uniform F_v L^p for suitable p≥2s/(2-s), and Haar divergence supremum. Thus

    ||R_(u,v)||_s <= C_s δ,   δ=L^-1/2 + L^(3/2)/sqrt(β)+L^-4
                                <= C β^-1/8.                         (3)

Crucially (3) concerns an explicit smooth local random variable. It is stronger in structure than its one-sided consequence against an exterior B. Every term has all-field supremum bounded by C β^M for a fixed M independent of s,N,x, since F_v bounded by C√β, h and other finite tests have polynomial ℓ¹, tree factors are unitary and their link derivatives are sums weighted by the same finite paths of length O(L), and the R78 fixed gauge-direction derivative per link of F_r is polynomial (only its local trace words through that edge). Thus the elementary interpolation estimate ||R||₂²≤||R||_∞^(2-s)||R||_s^s yields, for every fixed η>0 by taking fixed s sufficiently close to 2,

    ||R_(u,v)||₂ <= C_η β^-1/8+η.                                    (4)

Indeed exponent is −s/16 + M(1−s/2), approaching −1/8. There is **no endpoint L² R95 bound** asserted; constants may depend on η and all the fixed stencils. Complete read of Score and R is contained in a box radius C(r+L) about x: X, F_v and βXE local in the moved chart and bounded halo, and the only additional read is X F_r, whose per-link trace terms depend only on the R78 O(r) neighborhood of each moved link. No volume factor enters this locality or polynomial sup.

## 3. Full source centered marks and exact removal of both score legs

For the unmodified gauge stress g_x choose the single symmetric common-cell component and use R112's finite local clover rail replacement, so g_x=q_x+b_x where q_x is a fixed real linear combination of rooted monomials F_u F_v and rail residual b_x has L^s ≤C_s L^1/2/√β for every s<2 (finite unitary products, fixed plaquette moments), all-field sup polyβ, and local read O(L). Hence its L²=O_η(β^-3/8+η) by the same interpolation. The notation q_x in this paragraph is only this finite quadratic stress combination, **not the scalar mass mark**. Apply (2) to all monomials with the same chart, add the finite rail residual, and center per μ_r. The constant deterministic projector terms drop out, while the scores already have exact zero mean. A finite real linear combination of these scores remains the divergence of a smooth local vector field; denote it S_x^sc. It moves links only within C L of x, complete read radius C(r+L), and satisfies (1) with the same exact zero whenever the spectator is exterior. Thus each complete centered original symmetric stress first mark t_x decomposes pointwise as

    t_x = S_x^sc + b̃_x,   E S_x^sc=E b̃_x=0,
    ||b̃_x||₂ <= C_η β^-1/8+η,                                       (5)

where b̃_x includes the centered sum of all quadratic residuals, the rail error, and the **actual** centered Haar and fermion first marks from R111 (L² O(β^-1) and O(β^-11/20)); b̃_x complete read radius C(r+L). Centering each remainder at its actual mean increases the norm by at most a factor two. This is a pre-Berezin-source-compatible decomposition of the compressed first **mark**, not an assertion that the microscopic Grassmann stress has this pointwise decomposition before integration.

At shortest torus distance d∞(x,y)>C_0(r+L) with C_0 fixed large enough for both moved and complete read sets (increase by O(1) for translated stencils), t_y does not read the links moved by S_x^sc's vector fields; b̃_x does not read the links moved by S_y^sc's fields. Hence two exact IBPs, the second against the actual first residual, yield

    E[t_x t_y] = E[b̃_x t_y] = E[b̃_x b̃_y].                         (6)

No assumption of statistical independence, mixing, or residual decorrelation. The second IBP is not against a conditional expectation depending on the whole exterior: b̃_x is the explicitly constructed finite-read remainder of (5), with the entire local polynomial drift footprint accounted for. Thus, allowing η>0 to be reduced at the preceding steps,

    |Cov_μ(t_ab(x),t_cd(y))| <= C_η β^-1/4+η                      (7)

uniformly over admitted masses and distant anchors as stated. For all closer anchors use only O(1) from original moments, or the previous R112 all-site bound. This proves a stronger original separated source estimate than applying a one-sided exterior L^t bound to the untouched stress at y.

For the antisymmetric stress E_{μν} let e_x be its centered compressed first mark. Its exact complete read radius O(r), and ||e_x||₂≤C β^-11/20 (fermionic only as in R111). One IBP against e_x removes the symmetric source score at y; hence

    |Cov_μ(e_x,t_y)| <= C_η β^(-11/20-1/8+η)
                    = C_η β^(-27/40+η)                              (8)

at the same distant separation. No replacement by an approximate spin-commutator or omission of curvature transport. All source covariance estimates above concern finite-component normalized original microscopic sources (not physically rescaled ones).

## 4. Transfer to the actual original noncontact Ward insertions

Use the finite-rank R111 compatible-source Hessian formula for each S–S and E–S pair (E is a finite real antisymmetric linear combination of the actual (30); compatibility and bounded fixed support were checked there). This gives original signed connected pair = positive compressed centered first-mark covariance + direct crossed loop + sp; the latter two are O(β²exp(-c d∞/β))+sp. At d∞>C_0(r+L) the crossed loop is smaller than every fixed inverse power of β (`r~β²logβ`; no claim of superpoly in N unless d∞ is sufficiently larger still). For any prescribed local seagull its support is fixed and disjoint here. Thus (7) and (8) also bound the original signed connected S–S and E–S at these remote anchors, with η arbitrarily fixed as above.

Use R111 original full Ward exactly, with HJ_ν=HV_ν−Σ_μ D_μ(S_μν+E_μν), and true local displacement contact. At the same remote separations the derivative contact is exactly zero against actual S_ab(y). Hence

    <HV_ν(x) S_ab(y)>_orig,c
       = Σ_μ D_μ^x <(S_μν+E_μν)(x) S_ab(y)>_orig,c,
    |<HV_ν(x) S_ab(y)>_orig,c| <= C_η β^-1/4+η.                    (9)

The bounds cover all derivatives with fixed stencil by finite shifts and triangle, with C_0 enlarged. They concern exactly the center-averaged full E14 breaking appearing in R111 (3), **not** the unaveraged V divided by h, nor a separate upper bound on a chosen schematic gauge-force term. Equation (9) avoids treating an original signed law as a positive measure. It is genuine noncontact in the full Ward, including all its force mismatch, Bianchi, product and fermion commutator terms. Nevertheless it is an inverse-logarithmic estimate, not the physical disappearance of Ward breaking. Fourier summation can still multiply these floors by the full volume; cannot use (9) to assert the physical low-bin DB/DC defect paid.

## 5. Improved actual hard diagonal soft-plane concentration

Let stationary G(u,p)≥0 be the full Fourier covariance symbol of a single actual centered compressed first mark t as in R112. Equal-clock spatial spectrum Ḡ(p)=N^-1 sum_u G; let its inverse G_space(z). From (7), G_space(z) bounded by C_η β^-1/4+η outside radius R=ceil(C_0(r+L)); within use O(1). Choose ℓ=ceil((1+R) β^1/4) so ℓ≪N and ℓW→0 on the physical W≈a fixed or admitted joint volume calendar (only such W is claimed). R112's exact normalized 3D Fejér product K_ℓ has nonnegative inverse coefficients a_z, Σa_z=1, max a_z≤ℓ^-3. It is bounded below by c>0 on |p|≤CW; thus

    V_s^-1 Σ_soft Ḡ(p) ≤ C Σ_z a_z G_space(z)
               ≤ C_η[(1+R)^3/ℓ³ + β^-1/4+η]
               ≤ C_η β^-1/4+η.                                     (10)

Here split by actual near radius; no product or independent-factor covariance estimate. The kernel may extend polynomially beyond both complete read supports; the original stationary covariance identity is exact there. β is logarithmic in N, so the enlarged polynomial ℓ fits and ℓW→0; ordinary arbitrary W→0 without ℓW→0 does NOT justify this. Follow R112 §3 with the shifted **original** two-arc transfer at the same fixed hard temporal nodes, F=H_orig+M≥0, M=polyβ paying the uniform direct short Fourier term: hard F(u_l,p)≤C Ḡ(p)+CM. The actual hard diagonal interpolation reference cost is therefore

    lattice L¹(K_W) |E_diag|, |G_diag,diag| 
              <= C_η W² β^-1/4+η + O(W⁵ polyβ).                    (11)

The original contact counterterms R112 add at most O(W⁵ polyβ) in this measure. Mixed off/diag improves by Cauchy–Schwarz with the existing odd-axis W² suppression and diagonal soft mass (10), but no physical unit-profile claim. In particular the W^-3 physical transverse price still leaves W^-1 times an inverse logarithm in (11)—unpaid. Do not infer D06 closure, source-renormalized continuum stress, H3 angular bound, G/grade change or overlap-route result. This gives a concrete separable residual for the next attempt: at physical separation the complete source correlator is exactly residual–residual (up to the already paid original crossed loop), so a stronger source-weighted decay or signed angular estimate must now address that explicit residual pair, rather than the original compact Haar scores.
