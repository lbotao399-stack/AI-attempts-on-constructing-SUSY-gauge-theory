Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 2f2ecb1. Distinct (non-Anthropic) analytic review requested.

# Toron lemmas (L1), (L2) of the fine-gap event F_a (C14 clause 3, route adjoint_overlap)

`C/` = `n1/research/overlap_adjoint_20261205/claude_c14_20261216/`, all citations `@2f2ecb1` (files cited from 3d46451 are byte-identical at 2f2ecb1, `git diff --stat`). Tags: [R] proved here or imported, [N] floating-point evaluation of an exact expression, [H] one-loop / Gaussian / order of magnitude.

## 0. Imported

- (I1) `C/fine_gap_event/fine_gap_event.md:18-20` (1.1) monotonicity of v on {w<0}, (1.2) Nσ_flat(θ)=N·min{sin(π/2N), v(p*)^{1/2}}, p*_0=Δ(θ_0)/N; `:26` R_a; `:36-46` ν(R_a^c); `:86` (4.5) λEΔlog(Nσ)=−(3/π²)log N+c; `:104-108` (L1), (L2), direct-route bound.
- (I2) `C/reference_law/reference_law.md:19` Δ(θ)=d(2θ,(2Z+1)π); `:111` top-law flat fermion factor constant (|ε|≤1e-8); `:130-139` ν; `:207-212` ν(Δ<π/3)=0.120528 (N=96); `:233-240` θ_P=θ_0+φ, Var φ=σ_N²=NG_3^{(N)}(0)/λ [H], σ_N²=1 at N≈9.3e5.
- (I3) `C/clause3_normalization.md:26-32` μ_c ∝ p_c dμ_β, p_c=(1−x_c)^{n_c/2}Pf(CL_c).
- (I4) `C/flat_distance/flat_distance.md:117-125` σ_min(A) follows the averaged holonomy θ_0+m (m=φ̄), not the base point; `:127-138` sd(φ̄_blk)=0.0044 (N-independent), sd(φ(x_b)−φ̄_blk)≈σ_N.
- (I5) `C/gaussian_domination_gauge.md:20` ‖AdV−1‖=2sin(angle V); `:41-45` Prop 1.3; `:93` G(0)=0.1549333902; `:104-114` Prop 3.3 (θ_cL²≈10); `:129-136` Prop 3.5 (μ_β Markov; p_0, p_c non-local); `:142-148` Thm 4.1; `:160-173` Cor 4.3 (β_0(L=4)=4.64e12); `:198-202` §5.3 (μ_β(R_c=0)≤e^{−pV/16}, R_c=#{p: chord≥1/480}, p=7·2^{−67}e^{−972/19−3β/25600}).
- (I6) `C/bernstein_locality/bernstein_locality.md:13` ‖D(U)−D(U')‖≤‖H(U)−H(U')‖/(2g); `:134` ‖D(U)−D(U')‖≤4√2ε, ε=max_ℓ‖AdU_ℓ−AdU'_ℓ‖.
- (I7) `C/peierls_zeta1/peierls_zeta1.md:52-64` (P1); `:59` chir D_m chir=D_m^*.

## 1. Reduction of (L2) to the temporal angle [R]

|p*_μ|≤π/N, N≥3 ⇒ w=Σ(1−cos p_μ)−1 ≤ 4(1−cos(π/N))−1 < 0 on the box [−π/N,π/N]⁴.
p=(p_0,0,0,0): w=−cos p_0, s²=sin²p_0, R=1 ⇒ v=(1+w/R)/2=sin²(p_0/2).
(I1)(1.1) along (p*_0,0,0,0)→p* inside the box ⇒ v(p*) ≥ sin²(Δ(θ_0)/2N); Δ≤π ⇒ sin(Δ/2N) ≤ sin(π/2N):

(1.1) Nσ_flat(θ) ≥ N sin(Δ(θ_0)/2N), equality iff θ_j∈πZ (j=1,2,3).

(1.2) R_a^c ⊂ {θ: Δ(θ_0) < Δ_a},  Δ_a := 2N arcsin(a/N) ∈ [2a, 2a(1−a²/N²)^{−1/2}].

(L1) at θ̄, and Δ(θ̄_0) ≥ Δ_{(1+η)a} ⇒ Nσ_min(D(U)) ≥ (1+η)a−ηa = a > 0 ⇒ ker D=0:

(1.3) Pr_{μ_c}{ker D=0, Nσ_min(D)≥a} ≥ 1 − η_1 − Pr_{μ_c}{Δ(θ̄_0) < Δ_{(1+η)a}}.

(1.4) Weakest sufficient form of (L2): (L2_min) ∃b>0: κ(b):=sup_N Pr_{μ_c}{Δ(θ̄_0)<b} < 1−η_1; then F_a with Δ_{(1+η)a}≤b, ε=1−η_1−κ(b).
(L2') Pr{θ̄∈A} ≤ C ν(A)^γ + η_2 (any γ>0, η_2<1−η_1) ⇒ (L2_min) (table: ν(Δ<b)→0, b→0).

[N] (`nu_temporal.out`, marginals of `reference_law`, check ν(Δ<π/3)=0.120528/0.120581 reproduced):

| a | Δ_a | ν(Δ(θ_0)<Δ_a) N=96 | N=2592 | ν(R_a^c) (I1) | uniform Δ_a/π |
|---|---|---|---|---|---|
| 0.10 | 0.2000 | 0.020581 | 0.020591 | 4.05e-6 | 0.063662 |
| 0.25 | 0.5000 | 0.053507 | 0.053532 | 1.580e-4 | 0.159155 |
| 0.50 | 1.0000 | 0.113276 | 0.113326 | 2.517e-3 | 0.318310 |
| 1.00 | 2.0000 | 0.280265 | 0.280359 | 0.042805 | 0.636620 |
| 1.20 | 2.4000 | 0.387659 | 0.387762 | 0.097854 | 0.763944 |
| 1.32 | 2.6400 | 0.483160 | 0.483258 | — | 0.840338 |

## 2. Which θ̄ [H]

fold(x):=arccos(cos x)=π/2−(4/π)Σ_{m odd}cos(mx)/m². (I2): θ_P(x⃗)=fold(θ_0+φ(x⃗)), φ~N(0,σ_N²):

(2.1) E θ_P = π/2 − (4/π)Σ_{m odd}cos(mθ_0)e^{−m²σ_N²/2}/m²,  |Eθ_P−π/2| ≤ (π/2)e^{−σ_N²/2},  E½TrP = cos θ_0·e^{−σ_N²/2}.

Local definitions θ̄^{loc}_μ:=N^{−3}Σ_{x⃗}θ_P^{(μ)}(x⃗), X_μ:=N^{−3}Σ½TrP^{(μ)}: self-averaging over x⃗ ⇒ θ̄^{loc}_μ→π/2 ∀μ, X_μ→0 as σ_N→∞.
θ=(π/2)⁴: p*=(0,π/N,π/N,π/N), (I1)(1.1) ⇒ v(p*)≥sin²(π/2N) ⇒ Nσ_flat=N sin(π/2N) (maximum) [R].
(I4): σ_min tracks θ_0+φ̄_blk, sd(φ̄_blk)=0.0044 ⇒ with θ̄^{loc}, (L1) fails on {θ_0+φ̄ ∈ R^c_{N sin(π/2N)−ηa}}, probability → ν(R^c_{1.57−ηa}) ≥ ν(R^c_{1.40})=0.218 (ηa≤0.17); temporal form (1.3) fails (Δ(θ̄_0^{loc})→0).
⇒ θ̄ must be the IR holonomy: Cartan k=0 mode in a background gauge about the nearest toron, or holonomies of the flowed field at flow time ≍N², or of the low-mode projection. All non-local; gauge invariance of the first needs uniqueness of the gauge near the toron (no global convexity, (I5) Prop 1.3).

## 3. (L2)

### 3.1 Averaging lemma [R]

T_φ (φ∈[0,π)) Haar-preserving bijections with θ̄_0∘T_φ=θ̄_0+φ (mod π), ρ:=dμ_c/dHaar, R_φ:=ρ∘T_φ/ρ:
Pr{θ̄_0∈A} = ∫1_A(θ̄_0(T_φV))ρ(T_φV)dV = ∫1_{A−φ}(θ̄_0)R_φ dμ_c ≤ e^K Pr{θ̄_0∈A−φ} + μ_c{ρ∘T_φ^{−1} < e^{−K}ρ};
(1/π)∫_0^π Pr{θ̄_0∈A−φ}dφ = |A|/π (Fubini):

(3.1) Pr_{μ_c}{θ̄_0∈A} ≤ e^K|A|/π + sup_φ μ_c{log(ρ∘T_φ^{−1}/ρ) < −K}.

A = {Δ(θ̄_0)<Δ_{(1+η)a}}, |A|=Δ_{(1+η)a} ⇒ (1.3): ε ≥ 1−η_1−e^KΔ_{(1+η)a}/π−sup_φ μ_c{…}.
E_{μ_c}log(ρ∘T_φ^{−1}/ρ) = −KL(μ_c‖(T_φ)_*μ_c). (3.1) is useful only if this log-RN is ≥ −K with probability ≥1−η_2 uniformly in N.

### 3.2 Seam twist, exact [R]

Seam links ℓ(x⃗)=((x⃗,N−1),0), endpoint y=(x⃗,0). h(·): slice→SU(2), measurable in the non-seam links. T_h: U_{ℓ(x⃗)}↦U_{ℓ(x⃗)}h(y), other links fixed. Haar-preserving bijection (inverse T_{h^{−1}}).
Changed plaquettes: (0,j) with base z=(x⃗,N−1), 3N³ of them, U_p=U_{z,0}U_{y,j}U_{z+ĵ,0}^{−1}U_{z,j}^{−1}:
U'_p=U_{z,0}h(y)U_{y,j}h(y+ĵ)^{−1}U_{z+ĵ,0}^{−1}U_{z,j}^{−1} ⇒ ‖U'_p−U_p‖=‖h(y)−U_{y,j}h(y+ĵ)U_{y,j}^{−1}‖.
h(y)=exp(iφ n(y)·σ), |n|=1, e^{iφm·σ}=cos φ+i sin φ m·σ, ‖v·σ‖=|v|:

(3.2) ‖U'_p−U_p‖ = sin φ·d_j(y),  d_j(y):=|n(y)−Ad(U_{y,j})n(y+ĵ)|  (covariant gradient of n on the slice t=0).

ε_p=2−TrU_p=‖1−U_p‖² ⇒ |ε'_p−ε_p| ≤ s_p(2‖1−U_p‖+s_p), s_p=sin φ·d_j(y); admissibility kept iff ‖1−U_p‖+s_p<1/120.
Cost ∝ λ sin²φ·E_slice(n), E_slice(n)=Σ_{y,j}d_j(y)² ≥ λ_1(−Δ^{adj}_{slice,U})·N³ (relaxation of |n|=1 to ‖n‖²=N³).
P_y:=U_{(x⃗,0),0}⋯U_{ℓ(x⃗)} ⇒ P'_y=P_yh(y); cos θ'_P=cos θ_P cos φ−sin θ_P sin φ(n_P·n): exact shift θ'_P=θ_P+φ iff n=n_P(y) (axis of P_y).
Axis-adapted twist (n=n_P, depends on U_ℓ): per line g=P_y ↦ g·exp(iφn_g·σ), (θ,n)↦(θ+φ,n) on {θ_P(x⃗)<π−φ ∀x⃗}; Weyl density sin²θ ⇒ Haar Jacobian ∏_{x⃗}sin²(θ_P(x⃗)+φ)/sin²θ_P(x⃗); at a flat abelian field d_j≡0, fermion factor unchanged ((I2):111), log RN = ±N³ log(sin²(θ_0+φ)/sin²θ_0).
Fermion factor of T_h, pointwise (I7) with S = seam: |log p_m(T_hU)−log p_m(U)| ≤ c_1 max(𝒢^1_S(U),𝒢^1_S(T_hU)), Σ_x e^{−2αφ_S(x)} ≤ |Σ_S|coth⁴α ≍ N³.

### 3.3 Gaussian charged model: exact cost of toron shifts [R/N]

One complex charged field ψ on the N⁴ torus, S_θ(ψ)=Σ_{x,μ}|e^{2iθ_μ/N}ψ(x+μ̂)−ψ(x)|² (λ=1), modes κ_n=2πn/N+2θ/N, E|c_n|²=1/κ̂²_n, Z_θ=∏π/κ̂²_n, g_θ:=V^{−1}Σ_n e^{iκ_{n,0}}/κ̂²_n.
Seam: S_{θ,seam φ}(ψ)=S_θ(ψ) with e^{2iφ} on the N³ bonds x_0=N−1→0; ψ̃(x)=e^{−2iφx_0/N}ψ(x) ⇒ S_{θ,seam φ}(ψ)=S_{θ+φê_0}(ψ̃) (gauge identity).
ΔS=S_{θ,seam φ}−S_θ=Re[zQ], z=−2(e^{2iφ}−1), Q=Σ_{seam}AB̄=Σ_{n⃗}(c^*b)(a^*c)|_{n⃗} (rank one per spatial momentum), A=e^{2iθ_0/N}ψ(x+0̂), B=ψ(x):

(3.3) EΔS = N³[4 sin²φ Re g_θ + 2 sin 2φ Im g_θ],  N³ Im g_θ = ¼∂_{θ_0}Σ_n log κ̂²_n,
Var ΔS = ½Σ_{n⃗}[Re(z²(a^*Cb)²)+|z|²(a^*Ca)(b^*Cb)],  a^*Cb=N^{−1}Σ_{n_0}e^{iκ_0}/κ̂², a^*Ca=b^*Cb=N^{−1}Σ_{n_0}1/κ̂²,
KL_seam = EΔS − Σ_n log(κ̂²_n(θ+φ)/κ̂²_n(θ)) = 4N³ sin²φ Re g_θ + O(1),  Re g_θ → G(e)=G(0)−1/8=0.0299334, 4G(e)=0.1197336.

Rigid shift (c_n fixed, θ_0→θ_0+φ; = uniform phase gradient): r_n:=κ̂²_n(θ+φ)/κ̂²_n(θ)−1, X_n=|c_n|²κ̂²_n~Exp(1):

(3.4) log RN = const − Σ r_nX_n,  sd = (Σr_n²)^{1/2},  KL_rigid = Σ(r_n−log(1+r_n)).

Transport (c_n ↦ c_nκ̂_n(θ)/κ̂_n(θ+φ)): pushes the θ-Gaussian exactly onto the (θ+φ)-Gaussian, RN = const·∏_nκ̂²_n(θ)/κ̂²_n(θ+φ), deterministic; kernel 1−(φ/N)sin κ_0/κ̂²+…, non-local (∝(φ/N)|x|^{−3}).
Check [N] (`mc.out`, `mc2.out`): N=6, 30000 samples: EΔS 0.33730±0.00438, 0.33213±0.00434 vs exact 0.33377; sd 0.75862, 0.75127 vs 0.75166.
[N] (`gt.out`), θ=(π/2−0.3,0,0,0):

| φ | N | KL_seam | KL_seam/(N³sin²φ) | sd(ΔS)/N^{3/2} | log Z_θ/Z_{θ+φ} | sd_rigid/(Nφ) | KL_rigid/(Nφ)² |
|---|---|---|---|---|---|---|---|
| 0.1 | 8 | 0.6352 | 0.124476 | 0.050120 | 0.05474 | 0.531993 | 0.140133 |
| 0.1 | 16 | 4.928 | 0.120706 | 0.049222 | 0.05386 | 0.500370 | 0.124833 |
| 0.1 | 32 | 39.17 | 0.119947 | 0.049024 | 0.05367 | 0.492134 | 0.121009 |
| 0.1 | 48 | 132.07 | 0.119824 | 0.048989 | 0.05363 | 0.490592 | 0.120300 |
| 0.5 | 48 | 3045.8 | 0.119823 | 0.246790 | 0.05363 | 0.490922 | 0.120279 |

θ=(π/4,0.3,0.2,0.1): KL_seam/(N³sin²φ)=0.120091, 0.120087 (N=48, φ=0.1, 0.5); KL_rigid/(Nφ)²=0.120592, 0.120557.

(3.5) KL_seam ≃ 4G(e)N³sin²φ, sd(ΔS) ≍ N^{3/2}; KL_rigid ≃ 4G(e)(Nφ)², sd ≃ 0.49Nφ; transport: KL=0.
Seam spread over M slices with φ/M each: M·4G(e)N³(φ/M)² ≥ 4G(e)N²φ² (M≤N) = rigid.
⇒ in (3.1): Pr{log RN ≥ −K} ≤ sd²/(KL−K−O(1))² → 0 for seam (≍N^{−3}) and rigid (≍N^{−2}) at fixed φ; bounded RN needs sin φ ≲ N^{−3/2} (seam), φ ≲ N^{−1} (rigid); averaging (3.1) over φ∈[0,φ_max] gives Pr{θ̄_0∈A} ≤ e^K|A|/φ_max ≍ |A|N^{3/2}.
Only maps acting on IR modes (transport) have N-uniform RN at Gaussian level.

### 3.4 Conditioning / Fubini over slices [R]

μ_β: temporal links ((x⃗,t),0), x⃗ even, fixed t: each (0,j)-plaquette contains two temporal links of slice t at x⃗, x⃗±ĵ (opposite parity) ⇒ conditionally independent given all other links. μ_c: false (p_c non-local, (I5) Prop 3.5(a)).
θ̄_0 with |∂θ̄_0/∂(geodesic coordinate of a temporal link)| ≤ N^{−3} (linear Cartan average); admissibility ⇒ each conditionally free link lies in a geodesic ball of radius 2arcsin(1/240)=0.008333 (one plaquette U_p=XU_ℓY, isometry).
Efron–Stein: Var(θ̄_0|rest) ≤ ½·(N³/2)·(2·0.008333·N^{−3})² ⇒ sd ≤ 0.008333N^{−3/2} ⇒ (Chebyshev) conditional density ≥ 1/(4√2 sd) ≥ 21.2N^{3/2} on some interval.
⇒ any density bound for θ̄_0 obtained by conditioning on the complement of conditionally independent links is ≥ 21.2N^{3/2}; the O(1) spread of θ̄_0 (toron mode) is invisible to local conditioning.

### 3.5 Exact open input for (L2)

(T) ∃K, η_2<1−η_1 ∀N: maps T_φ, φ∈[0,π), with θ̄_0∘T_φ=θ̄_0+φ, Jacobian J_φ, and sup_φ μ_c{log(J_φ·ρ∘T_φ^{−1}/ρ) < −K} ≤ η_2.
Gaussian level: (T) holds for the transport map (log RN = O(1) deterministic, (3.3)) and fails for seam and rigid maps ((3.5)).
Interacting: (T) needs the non-linear transport of the IR modes under μ_c with volume-uniform control of the change of the non-Gaussian action, of the gauge-fixing (Gribov) factor and of log p_c; [H] one loop: vertex change O(λ^{−1/2}), fermion factor at flat fields constant ((I2):111). No volume-uniform estimate of this type exists in `C/` (Thm 4.1 needs convexity on a truncation set of probability ≥½: §4.3 below).

## 4. (L1)

### 4.1 Weyl level [R]

σ_min gauge invariant; (I6):

(4.1) |Nσ_min(D(U)) − Nσ_flat(θ̄)| ≤ 4√2 N ε_∞,  ε_∞:=min_g max_ℓ‖Ad U^g_ℓ − Ad U^{flat}_ℓ(θ̄)‖.

Flat ⇒ Ad U^{flat}_p=1, telescoping over the 4 links: ‖Ad U_p−1‖ ≤ 4ε_∞; (I5):20, U_p=e^{iω n·σ}: ‖AdU_p−1‖=2sin ω=2‖1−U_p‖cos(ω/2); admissible ω<0.008334:

(4.2) ε_∞ ≥ 0.49999·max_p‖1−U_p‖ ⇒ Weyl form of (L1) requires max_p‖1−U_p‖ ≤ ηa/(2√2N)·1.00001.

[H] Gaussian equipartition (9 physical real directions per site, 6 plaquettes per site, −log W=(λ/2)ε): E‖1−U_p‖²=1.5/λ, rms chord 2.520e-3 (λ=2κ_w) > ηa/(2√2N) for N > 140.3ηa (ηa=0.12: N>16.8).
[R, μ_β only] {max_p‖1−U_p‖ < 1/480} ⊂ {R_c=0}, μ_β(R_c=0) ≤ e^{−pV/16} ((I5) §5.3); 1/480 > 0.0424/N for N≥96; non-trivial only for V ≳ 10^{43}.

### 4.2 Feshbach level [R]

Lemma F. K=K^*, P+Q=1, |QKQ| ≥ m on Ran Q, 0<s<m, σ_min(PKP) > s + ‖PKQ‖²/(m−s) ⇒ spec K ∩ (−s,s) = ∅.
Proof. |z|<s: ‖(Q(K−z)Q)^{−1}‖ ≤ (m−|z|)^{−1}; Schur S(z)=P(K−z)P−PKQ(Q(K−z)Q)^{−1}QKP, σ_min(S(z)) ≥ σ_min(PKP)−|z|−‖PKQ‖²/(m−|z|) > 0; K−z invertible ⇔ S(z) invertible. ∎
K:=γ_5D(U) (Hermitian, (I7):59; σ(K)=σ(D)), K_0:=γ_5D_flat(θ̄) in the gauge of ε_∞, ΔK=K−K_0, P = spectral projection of K_0 on |·|≤Λ/N (PK_0Q=0), m_Q^0 = min{|spec K_0|>Λ/N}, s=σ_flat(θ̄)−ηa/N:

(4.3) N‖PΔKP‖ + N‖PΔKQ‖²/(m_Q^0−‖QΔKQ‖−s) < ηa ⇒ Nσ_min(D(U)) ≥ Nσ_flat(θ̄)−ηa.

Sizes [H, one loop]: ‖ΔK‖ ≍ λ^{−1/2}(log V)^{1/2} (sup over links); ‖PΔK‖² ≍ c_vG(0)/λ (local mean square on smooth modes); ‖PΔKP‖ ≍ λ^{−1/2}/N (low Fourier coefficients, toron removed).
Q-block: m_Q^0−‖QΔKQ‖>0 needs Λ ≳ Nλ^{−1/2}(log V)^{1/2}: Λ≤O(1) only for N ≲ 10².
Second order by norms: c_vG(0)N²/(λ(Λ−a)) < ηa ⇒ N < (ηa(Λ−a)λ/(c_vG(0)))^{1/2} = 428(Λ−a)^{1/2}c_v^{−1/2} (ηa=0.12, λ=2κ_w).
True second-order shift is relative: λEΔlog(Nσ)=−(3/π²)log N+c ((I1)(4.5)); the O(G(0)/λ) norm terms cancel (gauge invariance, Ginsparg–Wilson: no additive mass) only in the signed self-energy PΔKQ(QKQ−z)^{−1}QΔKP, not in its norm.

### 4.3 Probability inputs over V=N⁴ sites

(P1) IR, L²: E_{μ_c}Σ_{0<|k|≤2Λ/N}|â(k)|² ≤ C_1Λ⁴·(one-loop size), â = Cartan-free gauge-fixed field about θ̄. Finitely many modes ⇒ Markov ⇒ volume-uniform given a 2-point bound. Status: no 2-point bound for gauge-fixed fields on the torus; Thm 4.1 ((I5):142-148) needs Hess ≥ Q on a convex truncation set G with ν(G)≥½; sup-truncations need θ_max ≤ θ_c(L)≈10/L² ((I5) Prop 3.3), typical plaquette angle 2.5e-3 ⇒ L ≲ 63; Cor 4.3 thresholds β_0 ≥ 4.64e12 vs λ=2.36e5.
(P2) Self-energy: (1/V)Σ_xO_x (O local, quadratic in the fluctuation), mean = signed one-loop value to O(σ_flat/(λN)) (Ward identity), fluctuation via Σ_x|Cov_{μ_c}(O_0,O_x)| < C uniformly: clustering of μ_c; not available (p_c non-local; no decay-of-correlation theorem for 4D SU(2) in `C/`).
(P3) Q-block coercivity, multiscale: for L=2^j and all (N/L)⁴ blocks, block-averaged field relative to 1/L ≤ δ. Union bound with Gaussian tails: (N/L)⁴e^{−cλδ²} ≪ 1 ⇔ 4log(N/L) ≪ cλδ²; on β_N=(3/π²)log N+… (λ=2κ_w+β_N) or β=4log N/K_0: λ grows slower than 4log N/(cδ²) ⇒ fails for log N ≳ cλ_0δ²/4 (λ_0=2κ_w): not ∀N. Excision of large-field blocks needs σ_min shifted multiplicatively by a large-field block (chiral protection); fails on near-zero-mode (instanton–anti-instanton) blocks, `C/peierls_zeta1/peierls_zeta1.md:126`.
All three under μ_c additionally need (F_B,p) ((I5):134) or a replacement, p_c being non-local.

## Replay

Directory `/private/tmp/claude-501/s/778581959142/scratchpad/c14/L12/`; every run `./guard.sh OUT script.py args` (copy of `c14/Fa/guard.sh`: `python3 -I -B -W ignore`, single thread, kill at 900 MB RSS / 115 s), one process at a time.

| command | output | time | max RSS |
|---|---|---|---|
| `./guard.sh mc gauss_twist.py mc` | `mc.out` | 1.2 s | 35 MB |
| `./guard.sh mc2 mc2.py` | `mc2.out` | 4.1 s | 37 MB |
| `./guard.sh gt gauss_twist.py scan` | `gt.out` | 0.3 s | 41 MB |
| `./guard.sh nut nu_temporal.py` | `nut.out` (reads `c14/nu/marg_N{96,2592}.npz`) | 0.1 s | 30 MB |
