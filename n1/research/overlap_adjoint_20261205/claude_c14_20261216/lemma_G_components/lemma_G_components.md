Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head bd57801. Distinct (non-Anthropic) analytic review requested.

# LB Lemma G on the components of Ω∩{ν=0}: reduction, the identity component, U(1)-reducible single-plane fields, first-order criterion, gradient-flow obstruction

Keys. `P` = `bd578011631cda661031d7726ad6bc56fe834a78` (PR #600 head, read-only clone). `OA` = `n1/research/overlap_adjoint_20261205/`, `CC` = `OA/claude_c14_20261216/`. `GW` = `OA/gauge_weight.md`, `TZ` = `OA/in_range_thermal_zero_modes.md`, `TIM` = `OA/thermal_inverse_moment.md`, `MC` = `OA/measure_and_chiral.md`, `LB` = `CC/low_band_zero_sectors.md`, `BL` = `CC/bernstein_locality/bernstein_locality.md`, `PZ` = `CC/peierls_zeta1/peierls_zeta1.md`, `GD` = `CC/gaussian_domination_gauge.md`, `AR` = `CC/annealed_reduction.md`.
[N] numerical, [H] heuristic, [J] imported; unmarked = proved here. Scripts/outputs in `c14/LG/`: `lg_path.py` (§2.3), `lg_flow.py` (§5), `run.sh`, `replay.sh`; outputs `*.out`, peak memory/time `*.time` (all runs `≤ 88 s`, `≤ 0.26 GB`, one thread, one process); five runs replayed byte-identical apart from `[t=…]` (`replay/`).

## 0. Imported (read at P)

- (I1) `GW@P:24-31,43-49`: `f(V)>0 ⇔ 240²(2−TrV)<1`, `w(U)=∫f(V)f(U^{−1}V)dV`, `W_β=e^{(β/2)TrU}w`, density `∏_pW_β(U_p)`. `GW@P:33`: `2−TrU=‖1−U‖²`. `GW@P:203-205`: `Ω:={‖1−U_p‖<1/100 ∀p}`, `H²>(2/5)1` on `Ω`.
- (I2) `LB@P:11` [J2]: `ν=Tr[chir(1−D)]∈4ℤ`, `n_±` even. `LB@P:85-88`: `Ω_1` := component of `Ω` containing `1`; Lemma G.
- (I3) `TIM@P:12`: all flat fields lie in one component of `{det H≠0}`; `TIM@P:14`: `p_0` real analytic there, `p_0(1)>0`, zero set of a non-identically-zero `p_0` on a connected component is Haar-null; `TIM@P:16`: the closed support outside that component contains no flat field, its minimal action `Δ_N>0` (N-dependent).
- (I4) `TZ@P:15`: the J5 field lies in the component of the positive collar containing `1`.
- (I5) `MC@P:197-199`: `Pf(C·overlap) ≥ 0`. `BL@P:14` (I5 there): `p_0=|det D|^{1/2}`.
- (I6) `BL@P:90-95` (Prop F), `BL@P:97-102,114` (Prop R: field, `k=2|n|`, `ν=0`), `BL@P:128-129` (one link lifts `≤1` quartet; `f_e≡0` on single-link fibres for `k≥2`).
- (I7) `PZ@P:84-85`: `𝒳_S` and its use of Lemma G. `AR@P:159`: Lemma G listed as missing for `ζ_h→0`.
- (I8) `GD@P:101,104-114`: `U_1=e^{iθx_0σ_3}` critical; Dirichlet-box threshold `θ_cL²≈10` [N].

Notation. `φ(U)∈[0,π]`: `spec U={e^{±iφ}}`; `‖1−U‖=2sin(φ/2)` (chord); `d(A,B):=φ(A^{−1}B)` (bi-invariant geodesic distance on `SU(2)≅S³`). `𝒢:={det H≠0}⊃Ω` (open); `𝒢_1` := component of `𝒢` containing `1`. Overlap `D=½(1+chir·sign H)`, `H=chir X`, `X` = Wilson kernel (`r=1`, mass `−1`), antiperiodic spin time.

---

## 1. Reduction

### 1.1 The support
`f(V)>0 ⇔ ‖1−V‖<1/240 ⇔ φ(V)<ρ`, `ρ:=2arcsin(1/480)`.
`w(U)>0 ⇔ ∃V: d(1,V)<ρ, d(V,U)<ρ ⇔ d(1,U)<2ρ` (⇒: triangle inequality; ⇐: geodesic midpoint `V`, `f` continuous ⇒ positive-measure set).
`O:={U: ∏_pW_β(U_p)>0}={φ(U_p)<4arcsin(1/480) ∀p}` (open), `supp μ_β = Ō`, chord on `O` `< 2sin(2arcsin(1/480)) = (1/120)(1−480^{−2})^{1/2}`.
`C` open, `C∩Ō≠∅ ⇒ C∩O≠∅`.

### 1.2 Index
`Tr chir=0`, `Tr[chir D]=½Tr chir+½Tr[sign H]` ⇒ `ν=−½Tr sign H`.
`sign H=H(H²)^{−1/2}` real analytic on `𝒢` (I3) ⇒ `ν` continuous, integer ⇒ locally constant on `𝒢`.
⇒ `Ω∩{ν=0}` is open and closed in `Ω`; its components = components `C` of `Ω` with `ν|_C=0`.

### 1.3 Equivalences
`p_0=Pf(CD)≥0` (I5), `p_0=|det D|^{1/2}` ⇒ `p_0(U)=0 ⇔ ker D(U)≠0`. `p_0` real analytic on `𝒢`.
For a component `C` of `Ω∩{ν=0}` with `C∩O≠∅`:
`∃U∈C: ker D(U)=0 ⇔ p_0≢0 on C ⇔ μ_β(C∩{ker D≠0})=0`
(⇒ middle-right: (I3) null zero set on the connected `C`; ⇐: `p_0≡0` on `C` ⇒ `μ_β(C∩O)>0` since the density is continuous and `>0` on the open `C∩O≠∅`).
Union over the countably many such `C` (open, disjoint, `Ω` second countable):
**Lemma G ⇔ `μ_β({ν=0}∩{ker D≠0})=0` ⇔ `p_0≢0` on every component of `Ω∩{ν=0}` meeting `O`.**  (1.1)

### 1.4 Enlargement to `𝒢`
`C⊂𝒢'` (component of `𝒢`), `p_0≢0` on `𝒢'` ⇒ `p_0≢0` on `C` (identity theorem: `p_0≡0` on the open `C` ⇒ `p_0≡0` on the connected `𝒢'`).
`p_0(1)>0` (I3) ⇒
**Lemma G holds on every component `C` of `Ω∩{ν=0}` with `C∩𝒢_1≠∅`.**  (1.2)
Sufficient: a continuous path in `𝒢` (Wilson gap only, no plaquette bound) from one point of `C` to a flat field. All paths below stay in `Ω`, in fact in `{max_p‖1−U_p‖ ≤` initial value`}`.

---

## 2. Fields in Ω_1

### 2.1 Flat fields (I3, I6)
`U_p=1 ∀p` ⇒ tree gauge, holonomies `h_μ=g e^{iθ_μσ_3}g^{−1}` (`BL@P:91`); path `θ_μ→tθ_μ`, `t:1→0`, flat throughout; site gauge group `SU(2)^V` connected; chords gauge invariant ⇒ `ℱ:={flat}` connected, `1∈ℱ⊂Ω_1`.
Spectrum (`BL@P:91-92`): colour lines `n̂, e_±`, twisted momenta
`Λ_{n̂}=∏_{i≤3}(2πℤ/L_i)×(2πℤ+π)/T`, `Λ_{e_±}=∏_μ(2πℤ±2θ_μ+πδ_{μ4})/L_μ`;
`X(p)=iΣγ_μs_μ+b−1`, `s_μ=sin p_μ`, `b=Σ(1−cos p_μ)`, `ω²:=|s|²+(b−1)²`;
eigenvalues of `D(p)`: `½(1+(b−1±i|s|)/ω)` ⇒ `|·|²=¼[(1+(b−1)/ω)²+|s|²/ω²]=½(1+(b−1)/ω)=:v(p)`;
**`σ_min(D(flat;θ)) = min_{c∈{n̂,e_±}} min_{p∈Λ_c} v(p)^{1/2}`**, `v(p)=|p|²/4+O(|p|⁴)` (`ω²=1+(|p|⁴−Σp_μ⁴)/4+O(p⁶)`);
`v(p)=0 ⇔ p∈(2πℤ)⁴` ⇒ `σ_min=0 ⇔ 2θ_i∈2πℤ (i≤3), 2θ_4∈π+2πℤ` (`BL@P:94`); otherwise `σ_min>0`, e.g. `θ=0`: `σ_min=v(0,0,0,π/T)^{1/2}≈π/(2T)`.

### 2.2 J5 family
`TZ@P:15` (I4): J5 fields `∈Ω_1`.

### 2.3 Theorem (U(1)-reducible single-plane fields)
Hypothesis. `U∈Ω`; site gauge transformation `G` with `(G·U)_l=e^{iθ_lσ_3}` for all links; `F_p∈(−π,π]` principal value of `(dθ)_p`; periods `m_{μν}:=(2π)^{−1}Σ_{p∈Π_{μν}(y)}F_p` (`Π_{μν}(y)` = coordinate 2-torus through `y`). At most one `m_{μν}≠0`.
Claim. A continuous path `t↦U(t)`, `U(0)=U`, `U(3)=1`, with `max_p‖1−U_p(t)‖ ≤ max_p‖1−U_p‖` for all `t`. Hence `U∈Ω_1`, `ν(U)=0`, `U∈O ⇒` path `⊂O`, and Lemma G holds on the component of `U`.

Step 0 (`t∈[0,1]`). `U(t)=G_t·U`, `G_t` a path from `1` to `G` in `SU(2)^V` (connected); chords invariant.

Step 1 (`t∈[1,2]`, U(1)). `φ(U_p)=|F_p|<2arcsin(1/200)<π/3`.
Cube `K`: `(dF)_K∈2πℤ` (`F=dθ̃−2πk`, `θ̃` real lift, `k` integer), `|(dF)_K|≤6max|F|<2π` ⇒ `dF=0`.
Periods: `Σ_{Π_{μν}(y)}F=−2πΣk∈2πℤ`, independent of `y` (`dF=0`).
`F^{[m]}_{μν}:=2πm_{μν}/(N_μN_ν)` (constant, closed) ⇒ `|F^{[m]}_{μν}| = |mean_{Π_{μν}}F| ≤ max|F|`.
`F−F^{[m]}` closed, zero periods ⇒ `F−F^{[m]}=da`, `a` real 1-cochain (cellular `H²(T⁴;ℝ)≅ℝ⁶`, dual to the six coordinate 2-tori).
Representative (plane `(1,2)`, `m:=m_{12}`; `BL@P:98` with `N_1≠N_2` allowed): `θ^{[m]}_1(x)=−2πmx_2/(N_1N_2)`, `θ^{[m]}_2(x)=(2πmx_1/N_1)1{x_2=N_2−1}`, `θ^{[m]}_{3,4}=0`;
`(dθ^{[m]})_{12}(x)=2πm/(N_1N_2)` exactly for `x_2<N_2−1` and `≡` mod `2π` for `x_2=N_2−1` (`−2πm(N_2−1)/(N_1N_2)+2πm/N_1`); other planes `0`.
`d(θ−θ^{[m]}−a)≡0` mod `2π` ⇒ `ψ:=θ−θ^{[m]}−a` flat U(1) field, `ψ≡dχ+Σ_μφ_μ1_{slice_μ}`; `ψ_t:=(2−t)(dχ+Σφ_μ1_{slice_μ})`.
`θ_t:=θ^{[m]}+(2−t)a+ψ_t` ⇒ `dθ_t≡(2−t)F+(t−1)F^{[m]}` ⇒ `φ(U_p(t))≤max|F|` ⇒ chord `≤` initial; `θ_2=θ^{[m]}` (the bernstein flux field with trivial holonomies; seam `iσ_3=e^{i(π/2)σ_3}` is part of `ψ`).

Step 2 (`t∈[2,3]`, SU(2) curve). Comb gauge in plane `(1,2)`, fields `x_3,x_4`-independent, `U_3=U_4=1`: `U_2(x)=1` (`x_2≤N_2−2`), `U_1(x_1,0)=1` (all `x_1`, `h_1=1`), `U_2(0,N_2−1)=1` (`h_2=1`). Recursion for plaquettes `P(x_1,x_2)`:
`U_1(x_1,x_2+1)=P(x_1,x_2)^{−1}U_1(x_1,x_2)`; `K(x_1):=P(x_1,0)P(x_1,1)⋯P(x_1,N_2−1)`; `U_2(x_1+1,N_2−1)=K(x_1)U_2(x_1,N_2−1)`;
consistency at `x_1=N_1−1→0` ⇔ `K(N_1−1)⋯K(0)=1`. The field is a polynomial (continuous) function of the plaquettes.
Ordering `k(x_1,x_2):=x_1N_2+N_2−x_2∈{1,…,N_1N_2}`: for a closed curve `γ_0=1,…,γ_{N_1N_2}=1` set `P(x_1,x_2):=γ_kγ_{k−1}^{−1}` ⇒ `K(N_1−1)⋯K(0)=γ_{N_1N_2}γ_0^{−1}=1`; `‖1−P‖=‖γ_{k−1}−γ_k‖` (unitary invariance).
Curves: `α:=2πm/(N_1N_2)`, `γ^{(r)}_k:=q_r(kα)`, `r∈[0,π/2]`,
`q_r(φ):=(cos²r+sin²r cosφ)1 + i sinr sinφ σ_3 + i sinr cosr(1−cosφ) σ_1`
(`=cos r·P_r+sin r(cosφE_1+sinφE_2)` in the quaternion basis `(1,iσ_3,iσ_1)`, `P_r=(cos r,0,sin r)`, `E_1=(sin r,0,−cos r)`, `E_2=(0,1,0)` orthonormal ⇒ `|q_r|=1`, `q_r(0)=1`, `q_r(2πm)=1`).
`q_{π/2}(φ)=e^{iφσ_3}` ⇒ `P=e^{iασ_3}` for all plaquettes ⇒ comb field `=θ^{[m]}` (`θ^{[m]}` is already in comb form with `h_1=h_2=1`; the comb field is unique given plaquettes and `h`) [N: link difference `≤2.1·10^{−15}`].
`‖γ^{(r)}_{k−1}−γ^{(r)}_k‖ = sin r|e^{i(k−1)α}−e^{ikα}| = 2sin r|sin(α/2)|` (`‖x_0+ix·σ‖_{op}=|(x_0,x)|_{ℝ⁴}`, real `x`) ⇒
**every `(1,2)`-plaquette has chord `2 sin r |sin(πm/(N_1N_2))|`, all other plaquettes `=1`**: nonincreasing as `r:π/2→0`, `≤` initial; `r=0`: `γ≡1` ⇒ `U=1`. ∎

Wilson action on Step 2 (`1−½TrU_p=½‖1−U_p‖²`, `V_{12}:=N_1N_2L_3T` plaquettes in plane `(1,2)`):
`S(r)=2V_{12}sin²(α/2)sin²r`, `S''(π/2)=−4V_{12}sin²(α/2)<0`.
`r=π/2` is a critical point (abelian, constant curvature, trivial holonomies) ⇒ `Hess S(γ',γ')=S''(π/2)<0` along the tangent `γ'=∂_rU^{(r)}|_{π/2}`; gauge tangents have `Hess=0` at critical points ⇒ `γ'` is not a gauge direction: lattice Nielsen–Olesen instability on the periodic torus, every `m≠0`, exact. (Contrast `GD@P:104-114`: Dirichlet box, threshold.)

Corollaries.
- (C1) BL Prop R family (`BL@P:98`, seam `iσ_3`, every admitted `n`): `∈Ω_1`; `k=2|n|` zero quartets at the field itself, `p_0≢0` on its component. Single-link fibres with `f_e≡0` (`BL@P:128-129`) are compatible: the lifting moves in Steps 1–2 change `N_1N_2L_3` seam links (Step 1) or `O(N_1N_2)` links (Step 2) simultaneously.
- (C2) `PZ@P:85`: `ext∉𝒳_S` whenever some low `ν=0` filling `U_0` has `(ext,U_0)∈𝒢_1` and `B:=B_S(U_0,β^{−1/2})⊂Ω` (`B` connected, `∋U_0` ⇒ `B⊂𝒢_1` ⇒ `Pf≢0` on `B`, identity theorem); in particular whenever `(ext,U_0)` is flat, J5, or U(1)-reducible single-plane.

[N] `lg_path.py` (`6²×2²`, `n=1,2`; chords `0.174, 0.347`, non-admitted analogues of `BL@P:107-109`):

| `n` | point | max chord | index | `dim ker D` | `σ_min(D)` |
|---|---|---|---|---|---|
| 1 | flux, seam `iσ_3` | 0.174311 | 0 | 8 | 0 |
| 1 | Step 1, seam `iσ_3e^{−iτσ_3}`, `τ=π/8,π/4,3π/8,π/2` | 0.174311 | 0 | 0 | 0.2322, 0.4436, 0.6217, 0.7071 |
| 1 | Step 2, `r=1.4,1.2,0.9,0.6,0.3,0` | 0.17178, 0.16247, 0.13654, 0.09842, 0.05151, 0 (= formula) | 0 | 0 | 0.7111, 0.7230, 0.7277, 0.7141, 0.7084, 0.7071 |
| 2 | flux, seam `iσ_3` | 0.347296 | 0 | 16 | 0 |
| 2 | Step 1, same `τ` | 0.347296 | 0 | 0 | 0.2807, 0.5114, 0.6833, 0.7071 |
| 2 | Step 2, same `r` | 0.34224, 0.32369, 0.27205, 0.19610, 0.10263, 0 (= formula) | 0 | 0 | 0.7167, 0.7395, 0.7440, 0.7234, 0.7095, 0.7071 |

`min|H| ≥ 0.628` on every tested point. Reading [N]: the zero-action holonomy rotation alone (Step 1, plaquettes unchanged) lifts all `8|n|` zero modes at every tested `τ∈(0,π/2]` (`e_±` temporal phase `e^{±2iτ}` ⇒ `p_4∉2πℤ/T`).

---

## 3. Not covered by §2

- U(1)-reducible fields with `m∧m=0` and `≥2` nonzero planes (e.g. `m_{12},m_{13}≠0`; `ν=0` by `ν∝m_{12}m_{34}−m_{13}m_{24}+m_{14}m_{23}` [H, continuum normalization]): Step 1 applies; Step 2 needs a 3D comb, where non-abelian plaquettes are constrained by cube (Bianchi) relations; no construction here.
- Non-reducible fields in components `C⊂𝒢∖𝒢_1`: existence unknown (connectivity of the admissible `ν=0` sector is not proved in the repo, `LB@P:88`); if `C` exists, `TIM@P:16`: action on `C∩Ō` `≥Δ_N>0`, `Δ_N` not N-uniform.

---

## 4. First-order criterion

### 4.1 Structure (from `D=½(1+V)`, `V:=chir·sign H` unitary on `𝒢`)
`D+D^†=2D^†D` (Ginsparg–Wilson), `D` normal, `chir D chir=D^†`, `ker D=ker D^†`, `chir·ker D=ker D` ⇒ `P:=P_{ker D}=P_++P_−` (chiral parts).
Derivative along a link direction `δ`: `D'=½chir·sign(H)'`, `sign(H)=(1/π)PV∫(H−it)^{−1}dt`, `sign(H)'=−(1/π)∫G_tH'G_tdt`, `G_t:=(H−it)^{−1}`, `H'=chir X'[δ]` (supported on the link of `δ`).
`P(D'+D'^†)P=2P(D'^†D+D^†D')P=0` ⇒ `PD'P` anti-hermitian; `P_±D'^†P_±=P_±chir D'chir P_±=P_±D'P_±` ⇒ `P_±D'P_±=0`;
`PD'P = B(δ)−B(δ)^†`, **`B(δ):=P_−D'[δ]P_+ = (1/2π)∫_ℝP_−G_t chir X'[δ] G_tP_+dt`**.

### 4.2 Proposition
`C` component of `Ω∩{ν=0}`, `p_0≡0` on `C` ⇒ `4h:=min_C dim ker D ≥4`, `C_h:={U∈C: dim ker D=4h}` open, nonempty (upper semicontinuity of `dim ker`), and **`B(δ)=0` for every `δ` at every `U∈C_h`**.
Proof. `U∈C_h`, `ρ` < smallest nonzero `|λ|`, `λ∈spec D(U)`. Near `U`: eigenvalues of `D(U')` in `|z|<ρ` have total multiplicity `4h`; `dim ker D(U')=4h`, `D(U')` normal ⇒ all are `0` ⇒ Riesz projection `(2πi)^{−1}∮(z−D)^{−1}dz = P(U')`, real analytic; `D(U')P(U')≡0` ⇒ `D'P+DP'=0` ⇒ `PD'P=−PDP'=0` (`PD=(D^†P)^†=0`). ∎
Contrapositive (sufficient condition for Lemma G):
**(L1) For every `U∈Ω` with `ν(U)=0`, `ker D(U)≠0`, the linear map `δ↦B(δ)` is not identically zero ⇒ Lemma G.**
(L1) restricted to any dense subset of each `C_h` suffices. Status: not proved in general. At BL Prop R fields single links in directions 3, 4 give `B≠0` on one quartet, direction 1 gives none (`BL@P:122-128`, [N]); §2.3 makes (L1) unnecessary there.

---

## 5. Gradient-flow route

### 5.1 Flow and plaquette equation
`S=Σ_p(1−½TrU_p)`, `Ω_l:=U_lΣ_l` (`Σ_l` = staple sum, `Re TrΩ_l=Σ_{p∋l}Re TrU_p`), `Z_l:=−½(Ω_l−Ω_l^†)`;
`dU_l/dt=Z_lU_l` ⇒ `dS/dt=−½Σ_l‖Z_l‖²_{HS}≤0`.
Plaquette `p=(x;μ,ν)`, `U_p=U_1U_2U_3^†U_4^†` (`l_1=(x,μ)`, `l_2=(x+μ̂,ν)`, `l_3=(x+ν̂,μ)`, `l_4=(x,ν)`):
`(dU_p/dt)U_p^{−1} = Z_1+Ad(U_1)Z_2−Ad(U_1U_2U_3^†)Z_3−Ad(U_p)Z_4`,  `d‖1−U_p‖²/dt=−Tr[(dU_p/dt)]`.  (5.1)
U(1), `U_l=e^{iθ_lσ_3}`: `θ̇=−d^*sinF`, `Ḟ=−dd^*sinF=−ΔsinF+d^*d(sinF−F)` (`dF=0`; `Δ` on 2-cochains of the hypercubic torus = componentwise scalar Laplacian): linear part satisfies the maximum principle; remainder `O(max|F|³)`.
SU(2): the `Ad(·)` factors in (5.1) add terms of order `max chord²` without sign. Maximum principle for `max_p‖1−U_p‖` along the lattice flow: **open** (no proof; no counterexample found [N, below]). Preservation of `Ω` by the flow: open.

### 5.2 Obstruction independent of 5.1: non-flat flow-stable critical points in `Ω∩{ν=0}`
[N] `lg_flow.py 4dflux`, `12²×2²`, `n=1` (chord `0.0436`, non-admitted), noise `10^{−3}`, RK3 `ε=0.05`, `t≤400`:
- seam `iσ_3`: `S` returns to `0.5482244 = Σ_p(1−cos(2π/144))` (flux value), max chord `→0.0436298` (flux value), stays to `t=400`;
- seam `−1` (same plaquettes; Step 1 endpoint up to the centre): `S: 0.5688→9.3·10^{−3} (t=120)→−3·10^{−10}`, max chord `→6·10^{−8}`, never increasing above `10^{−6}` (largest step change `−9.5·10^{−10}`).
[H] reading: at seam `iσ_3` the charged (`e_±`) gauge fluctuations are antiperiodic in `x_4` (`Ad(iσ_3)e_±=−e_±`), cost `≈4sin²(π/(2T))` per mode exceeds the Nielsen–Olesen gain `≈2α` at `T=2`; at seam `−1` the exact negative direction of §2.3 is available.
⇒ flow limits in `Ω∩{ν=0}` need not be flat; the exit from the flux critical manifold uses the zero-action direction of Step 1 (holonomy rotation), not the flow. A flow-based proof of Lemma G would have to classify critical manifolds of the Wilson action in `Ω` (abelian constant-curvature fields with arbitrary commuting holonomies are critical; non-abelian ones: unknown) and their flat directions.

### 5.3 Other flow numerics [N]
- 2D, `N=12`, `n=1,2` (chords `0.0436, 0.0930` incl. noise `10^{−3}`), `t≤3000`: flat by `t=200`; index `0` throughout; `dim ker D: 4→0`, `8→0`; `σ_min: 1.8·10^{−7}→0.1034`, `9.9·10^{−8}→0.0599`; max chord never increases while `>10^{−6}` (largest step change `−5.3·10^{−9}`, `−3.2·10^{−9}`).
- 2D, `N=28`, `n=1`, noise `2·10^{−5}` (start chord `0.008142<1/120`, admitted): max chord `0.008142→0.008014 (t=240)→1.5·10^{−13} (t=2400)`, largest step change `−9.7·10^{−13}`: flow path inside `O`.
- 4D `4⁴`, 12 random smooth fields (3 random momenta per direction, amplitude `0.05`, chords `0.24–0.61`), `ε=0.01`, `t≤2`: no step with an increase of max chord `>10^{−12}` (0/200 in each run).
