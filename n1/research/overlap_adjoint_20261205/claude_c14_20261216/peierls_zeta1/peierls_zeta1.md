Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head a304594. Distinct (non-Anthropic) analytic review requested.

# ζ_1^loc by a box replacement (Peierls, energy–entropy, local fermion comparison)

Keys. `P` = `a30459496aa7624cd572ffd47f854c5d65d0db8f` (PR #600 head). `Mn` = `f2759e34cc432ce4a0492dd0ae0aea8f9ba7b993` (main). `OA` = `n1/research/overlap_adjoint_20261205/`, `CC` = `OA/claude_c14_20261216/`.
`AR` = `CC/annealed_reduction.md`, `LB` = `CC/low_band_zero_sectors.md`, `BL` = `CC/bernstein_locality/bernstein_locality.md`, `LW` = `CC/local_wegner/local_wegner.md`, `FT` = `CC/fine_tags_one_variable.md`, `ZL` = `CC/zeta1_logmoment/zeta1_logmoment.md`, `ER` = `CC/errata_review_604.md`, `KR` = `CC/kappa_regime.md` (all `@P`); `LIC` = `OA/local_index_change_probability.md@Mn`, `CIA` = `OA/cubical_index_action.md@Mn`, `RWL` = `OA/rotated_wilson_locality_obstruction.md@Mn`, `GW` = `OA/gauge_weight.md@Mn`.
[H] heuristic, [N] numerical, unmarked = proved here or imported with citation. Scripts in `c14/P/`: `consts_P.py`, `ineq2d.py`, `iapair2d.py`, `iapair2d_R.py`; outputs `consts_P.out`, `ineq2d.out`, `iapair2d_R_N24.out`. Each run `≤ 41 s`, one thread; peak memory `≤ 0.83 GB` except `ineq2d.py 28` (`1.43 GB`, over the 1 GB budget; not repeated).

## 0. Imported (read at the stated commit)

- (I1) `FT@P:26-46`: `Pos`, `Lo`, `Hi`, `p_red=∏_{Pos}v_l`, `Y`, `A`, `ζ_h=V^{-h}Z_0^{-1}∫1_{h=h}p_red dμ_β`, `E_0` = law `p_0dμ_β/Z_0`, supported on `{h=0}`. `FT@P:11`: `Pf(C[D+m(1−D)])=∏_l[v_l+m²(1−v_l)]`. `FT@P:18` ([I4]): `≥3V/64` quartets with `v_l∈[1/256,255/256]`.
- (I2) `LB@P:103`: `W_β(U_p)=e^{(β/2)TrU_p}w(U_p)`, `∏_pW_β=e^{6Vβ}e^{−βE}∏_pw(U_p)`. `LB@P:108`: `A_S`, `ζ_1^{loc}(M)`. `LB@P:87-88`: Lemma G (missing).
- (I3) `LIC:5` (`R`, `E_R`, fillable at `η`), `LIC:17-23` ((2); measurability of the fillable exterior event; low fillings share the index for `2η<9π²/5`), `LIC:25-36` (ball `B_S(U_0,β^{−1/2})` admitted, `sup_ball β[E(U)−E(U_0)]≤C√(βMη)+CM`, affected bump weights `∈[c_w,w(1)]` on the ball, `|B|≥(cβ^{−3/2})^M`, numerator Haar volume `≤1`, `ν` constant on the ball), `LIC:50-52` (shapes `≤4N⁴C_0^M`). `CIA:7-17` (`E≥(9π²/5)|ν|/4`, local form).
- (I4) `GW:74-77`: positive gauge density ⇒ `‖1−U_p‖<1/120`. `BL@P:10` (from `GW`): admitted ⇒ `H²≥½`. `RWL:27`: admitted ⇒ `½≤H²≤49`, `H` range one, `signH=(H/7)Σ_kc_k(1−H²/49)^k`, truncation before order `l`: propagation `≤2l−1`, norm tail `≤98(97/98)^l`.
- (I5) `AR@P:57` (per link: hop blocks `½(1∓γ_μ)⊗AdU`, two per link), `AR@P:69` (singular values of `D`: `√v_l`, multiplicity 4; `p_0=|detD|^{1/2}`), `AR@P:74` (`|(1−m)d+m|²=v+m²(1−v)` per quartet), `AR@P:148` (`p_m(U)≥m²p_red(U)` on `h=1`; `V(Y+A)≥1`), `AR@P:16` ((A6) translation invariance of `μ_0`), `AR@P:20` ((A10) `B_T`, from `KR@P:42-44`).
- (I6) `BL@P:19,40-45` (Weyl split `s_{2r+j}(Y)≤s_j(Q'YQ')`), `BL@P:49-53` ((1.4): Combes–Thomas, `b=d(e^α−1)<g`, `J(b)=∫dt/(s_t−b)²`, `s_t=(g²+t²)^{1/2}`), `LW@P:58-63` (`E_0tr(|D|^{−1})(x,x)` and its bound), `FM@P:62-63` via `BL@P:13` (`chir|D|chir=|D|`, `Q_e`).
- (I7) `ZL@P:85-89` (`A_S≠∅ ⇒ M>4800(9π²/5−2η)`), `ZL@P:99-106` (needed: first moment), `ER@P:7` (`E_0Y³=∞` at fixed `N`).

Literature (exact forms). `|det(1+X)|≤∏_j(1+s_j(X))≤e^{‖X‖_1}`; `‖AXB‖_1≤‖A‖_2‖X‖‖B‖_2`; `tr(A^{1/2}BA^{1/2})≤‖B‖trA` (`A,B≥0`); Weyl/Ky Fan `s_{i+j−1}(X+Z)≤s_i(X)+s_j(Z)`.

Notation. `S` connected edge set, `|S|=M`, `Σ_S` = endpoints (`|Σ_S|≤M+1`), `P_S` = projection on `Σ_S` (12 components per site), `φ_S(x)` = periodic `ℓ¹` distance to `Σ_S`, `𝒫_S` = plaquettes containing an edge of `S` (`|𝒫_S|≤6M`), `ext` = `U|_{S^c}`, fill = `U|_S`, `W_S(U):=∏_{p∈𝒫_S}W_β(U_p)`, `W_{out}(ext)` = the other plaquette factors. `μ_β(dU)=Z_β^{−1}W_{out}(ext)W_S(U)d(ext)d(fill)` (product Haar, total mass 1 on fillings). `Z_0=∫p_0dμ_β`. `Δ_η:=9π²/5−2η`. `g:=2^{−1/2}`, `d=4`.

---

## 1. Step E (energy): exact content of [J4]

`ext∈ℱ_S` (fillable at `η` with `ν=0`), `U_0` any low filling (`E_R(U_0)≤η`, `ν(U_0)=0`), `B:=B_S(U_0,β^{−1/2})`, `U` admitted filling with `ν(U)≠0`, `U'∈B`.
(I3)(2), `|ν(U)−ν(U_0)|≥4` (`ν∈4ℤ`): `E_R(U)≥9π²/5−E_R(U_0)≥9π²/5−η` ⇒ `E(U)−E(U_0)=E_R(U)−E_R(U_0)≥Δ_η`.
(I3) ball: `β[E(U')−E(U_0)]≤C√(βMη)+CM` (`Σ_{p∈𝒫}chord_p(U_0)≤(12Mη)^{1/2}`, chord growth `≤4β^{−1/2}`).
(I2): `W_S(U)/W_S(U')=e^{−β[E(U)−E(U')]}∏_{𝒫}w(U_p)/w(U'_p)≤e^{−β[E(U)−E(U')]}(w(1)/c_w)^{6M}`.
⇒ **`W_S(U)/W_S(U')≤ε̂:=exp[−βΔ_η+C√(βMη)+CM]`** for all such `U`, `U'`.  (1.1)
Set on which (1.1) holds: `{ν(U)≠ν(U_0)}`; no `h`-condition, no fermion input.
Necessary size (I7): `A_S≠∅ ⇒ M≥⌈4800Δ_η⌉`; `4800·9π²/5=85273.38` (`consts_P.out`).

## 2. Step H (entropy): no map, no Jacobian

Numerator: Haar mass of fillings `≤1`. Denominator: `|B|≥(cβ^{−3/2})^M` (I3).
For `f≥0` on fillings: `∫_{A_S(ext)}f(U)d(fill)≤sup_{A_S(ext)}f`, `|B|^{−1}∫_Bg≤|B|^{−1}∫_{all fill}g≤(c^{−1}β^{3/2})^M∫g d(fill)`.
`(c^{−1}β^{3/2})^M` is `β`-dependent; removing it needs a Gaussian upper bound `∫_{A_S}e^{−β(E−E_min^{A})}≤C^Mβ^{−(3M−n_0)/2}` (Hessian coercivity on the high-index sector of the box with random boundary data): not in the repo. On `B_T` it is `(log N)^{3M/2+o(1)}=N^{o(1)}`.

## 3. Step F (fermion): pointwise local comparison

### 3.1 Exact resolvent form of `δ`
`U,U'` admitted, `U=U'` off `S`. `H=H(U)`, `H'=H(U')`, `Δ:=H−H'=P_SΔP_S`.
Per edge of `S`: two hop blocks of norm `≤‖AdU_e−AdU'_e‖≤2` (I5); each site carries `2d=8` edges; Schur ⇒ **`‖Δ‖≤16`**.
`H²,H'²≥½` (I4) ⇒ `‖(H−it)^{−1}‖,‖(H'−it)^{−1}‖≤s_t^{−1}`; `signH=(1/π)PV∫(H−it)^{−1}dt`;
`(H−it)^{−1}−(H'−it)^{−1}=−R_tΔR'_t`, `R_t:=(H−it)^{−1}`, `R'_t:=(H'−it)^{−1}`, integrand `O(t^{−2})`:
**`δ:=D(U)−D(U')=−(1/2π)chir∫R_tΔR'_tdt`**.  (3.1)
No smallness of `Δ`, no expansion; `D(U)` may be singular.

### 3.2 Lemma P1 (trace-norm form)
`m∈(0,1]`, `D_m=(1−m)D+m`, `D'_m=Ω_m|D'_m|` (polar; `D'_m` normal, `|D'_m|≥m`, `Ω_m` unitary commuting with `|D'_m|`), `p_m=|detD_m|^{1/2}` (I1, I5).
`Q_S(U):=(1/π)∫R_tP_SR_t^*dt≥0`, `trQ_S(U)=tr(P_S|H|^{−1})≤12(M+1)/g`.
`𝒢^1_{S,m}(U'):=Σ_xe^{−2αφ_S(x)}tr_{12}|D'_m|^{−1}(x,x)`, `𝒢^1_S:=𝒢^1_{S,0}` (if `D'` invertible).
**(i)** `log p_m(U)−log p_m(U')≤½‖Y_m‖_1≤((1−m)‖Δ‖/8)[tr(|D'_m|^{−1}Q_S(U))+tr(|D'_m|^{−1}Q_S(U'))]`;
**(ii)** `α>0`, `b=d(e^α−1)<g`: `Q_S(U)≤(J(b)/π)e^{−2αφ_S}` for every admitted `U` ⇒ `log p_m(U)−log p_m(U')≤c_1𝒢^1_{S,m}(U')≤c_1𝒢^1_S(U')`, **`c_1:=‖Δ‖J(b)/(4π)≤4J(b)/π`**.
Proof. `detD_m(U)=detD'_m·det(1+(1−m)D'^{−1}_mδ)`, `D'^{−1}_m=|D'_m|^{−1}Ω_m^*`; similarity by `|D'_m|^{1/2}`:
`Y_m:=(1−m)|D'_m|^{−1/2}Ω_m^*δ|D'_m|^{−1/2}=−((1−m)/2π)∫A_tΔB_tdt`, `A_t:=|D'_m|^{−1/2}Ω_m^*chirR_tP_S`, `B_t:=P_SR'_t|D'_m|^{−1/2}`.
`chirD_mchir=D_m^*` ⇒ `chir|D'_m|chir=|D'_m|`; `Ω_m|D'_m|^{−1}Ω_m^*=|D'_m|^{−1}` ⇒
`‖A_t‖_2²=tr(|D'_m|^{−1}R_tP_SR_t^*)`, `‖B_t‖_2²=tr(|D'_m|^{−1}R'^*_tP_SR'_t)`;
`‖Y_m‖_1≤((1−m)‖Δ‖/2π)∫½(‖A_t‖_2²+‖B_t‖_2²)dt=((1−m)‖Δ‖/4)[tr(|D'_m|^{−1}Q_S(U))+tr(|D'_m|^{−1}Q_S(U'))]` (`t→−t` in the `B` term);
`log(p_m(U)/p_m(U'))=½log|det(1+Y_m)|≤½‖Y_m‖_1`. (i).
(ii) `P_Se^{αφ_S}=P_S`, `‖e^{αφ}R_te^{−αφ}‖≤(s_t−b)^{−1}` (I6 (1.4)) ⇒ `‖e^{αφ}Q_Se^{αφ}‖≤J(b)/π` ⇒ `Q_S≤(J/π)e^{−2αφ}`;
`tr(|D'_m|^{−1}Q_S)≤(J/π)tr(e^{−αφ}|D'_m|^{−1}e^{−αφ})=(J/π)𝒢^1_{S,m}`; `|D'_m|^{−1}≤|D'|^{−1}` (common eigenbasis, (I5) per quartet). ∎
Constants (`consts_P.out`): `b=g/2`: `α=0.084698`, `J=11.006`, `4J/π=14.013`, `coth⁴α=19618`; `b=g/4`: `α=0.043245`, `4J/π=8.195`, `coth⁴α=2.866·10⁵`.
`Σ_xe^{−2αφ_S(x)}≤(M+1)coth⁴α`. Comparison with `AR@P:62-73` (Lemma 3.1): first power of `|D'|^{−1}` instead of `(D'^*D')^{−1}`; coefficient `M`-independent (`c_F(M)=½+690M` there); weight mass `O(M)` (`‖ρ_S‖_1≤1.53·10^{16}M²` there).

### 3.3 Lemma P2 (saturated form)
`E'_σ` spectral projections of `|D'|` (= of `|D'_m|`, eigenvalue `σ_m=(σ²+m²(1−σ²))^{1/2}`), `n_σ:=tr(E'_σe^{−2αφ_S})`, `Λ_S:=log(1+2c_1𝒢^1_{S,m})`:
**`log p_m(U)−log p_m(U')≤Σ_σmin{dimE'_σ·Λ_S, c_1n_σ/σ_m}`**.  (3.2)
Proof. `T` set of eigenvalues, `Π_T`, `Q'=1−Π_T` (functions of `|D'_m|`, commute with `Ω_m`, `chir`), `r=rankΠ_T`. (I6) Weyl split: `½Σ_jlog(1+s_j(Y_m))≤r log(1+‖Y_m‖)+½‖Q'Y_mQ'‖_1`;
`‖Y_m‖≤‖Y_m‖_1≤2c_1𝒢^1_{S,m}`; P1 with `|D'_m|^{−1}Q'` in place of `|D'_m|^{−1}`: `½‖Q'Y_mQ'‖_1≤c_1Σ_{σ∉T}n_σ/σ_m`; `T:={σ: c_1n_σ/σ_m>dimE'_σΛ_S}`. ∎
Deterministic count: `Σ_σn_σ≤12(M+1)coth⁴α` ⇒ `#{σ: n_σ≥w}≤12(M+1)coth⁴α/w`. No bound on `σ` of these modes.

### 3.4 Lemma P3 (normalization `p_red` vs `p_0`)
`U` admitted, `h(U)=1`; `U'` admitted, `h(U')=0`, `U=U'` off `S`; `Φ_S(U'):=exp Σ_σmin{dimE'_σΛ_S, c_1n_σ/σ}` (`m=0` quantities; `Φ_S≤e^{c_1𝒢^1_S}`):
**`V^{−1}p_red(U)≤e(Y+A)(U')·p_0(U')·Φ_S(U')`**.  (3.3)
Proof. `p_red(U)≤m^{−2}p_m(U)` (I5); (3.2), `Λ_S`, `n_σ/σ_m` decreasing in `m` ⇒ `p_m(U)≤p_m(U')Φ_S(U')`; `h(U')=0`: `p_m(U')=p_0(U')∏_l(1+m²w_l)≤p_0(U')e^{m²V(Y+A)(U')}`; `m²=[V(Y+A)(U')]^{−1}≤1` (I5). ∎
Right side depends on `U'` only: uniform in `U`.

## 4. Assembly (Fubini; exact)

### 4.1 Exceptional exteriors
`Pf(CD(·))` real analytic on the admitted set (`D=½(1+chir signH)`, `signH=(1/π)PV∫(H−it)^{−1}dt`, `H²≥½`); `B` connected (product of geodesic balls) ⇒ `{h≥1}∩B={Pf(CD)=0}∩B` is `B` or Haar-null.
`𝒳_S:={ext∈ℱ_S: Pf(CD)≡0 on B_S(U_0,β^{−1/2}) for every low ν=0 filling U_0}`. Lemma G (I2) ⇒ `𝒳_S=∅` (`B` open in a component of `Ω∩{ν=0}` meeting the support; `Pf≢0` on that component ⇒ `≢0` on `B`).

### 4.2 Theorem
For `ext∈ℱ_S∖𝒳_S` choose `U_0` with `Pf(CD)≢0` on `B`. For every `U∈A_S(ext)` and a.e. `U'∈B`: (1.1)×(3.3):
`V^{−1}p_red(U)W_S(U)≤ε̂·e(Y+A)(U')p_0(U')Φ_S(U')W_S(U')`.
Average over `U'∈B`, integrate `U` over `A_S(ext)` (§2):
`V^{−1}∫1_{A_S}p_redW_Sd(fill)≤ε̂e(c^{−1}β^{3/2})^M∫(Y+A)p_0Φ_SW_Sd(fill)`;
right side independent of `U_0` (no measurable selection). Multiply by `Z_β^{−1}W_{out}`, integrate `ext`:
**`V^{−1}E_β[p_red1_{A_S}1_{ext∉𝒳_S}]≤e(c^{−1}β^{3/2})^Me^{−βΔ_η+C√(βMη)+CM}·Z_0·E_0[(Y+A)Φ_S]`**.  (4.1)
Image law of `U'`: `μ_0` itself (the box integral is extended to all fillings with a nonnegative integrand; no map).
Union over `≤4N⁴C_0^M` shapes (I3), `K^F_M:=max_{|S|≤M}E_0[(Y+A)Φ_S]`, `ζ_1^{loc,𝒳}(M):=Σ_SV^{−1}Z_0^{−1}E_β[p_red1_{A_S}1_{𝒳_S}]` (`=0` under Lemma G):
**`ζ_1^{loc}(M)≤4eC_0^M(c^{−1}β^{3/2})^Me^{CM+C√(βMη)}e^{−βΔ_η}·N⁴·K^F_M+ζ_1^{loc,𝒳}(M)`**.  (4.2)
`V^{−1}` of `ζ_1` is cancelled by `m^{−2}=V(Y+A)`; position entropy `N⁴` stays.

### 4.3 Trajectory `B_T`
`β=(3/π²)logN+(1/π²)loglogN+β_*+o(1)` (I5 (A10)):
`e^{−(9π²/5)β}=e^{−(9π²/5)β_*}N^{−27/5}(logN)^{−9/5}(1+o(1))` (`(9π²/5)(3/π²)=27/5`, `(9π²/5)(1/π²)=9/5`);
`e^{2ηβ}=e^{2ηβ_*}N^{6η/π²}(logN)^{2η/π²}(1+o(1))`; `β^{3M/2}=(3/π²)^{3M/2}(logN)^{3M/2}(1+o(1))`.
**`ζ_1^{loc}(M)≤C_{M,η,β_*}N^{−7/5+6η/π²}(logN)^{3M/2−9/5+2η/π²}e^{C(3Mη/π²)^{1/2}(logN)^{1/2}(1+o(1))}K^F_M+ζ_1^{loc,𝒳}(M)`**,
`C_{M,η,β_*}=4eC_0^Mc^{−M}(3/π²)^{3M/2}e^{CM}e^{−Δ_ηβ_*}` (`N`-independent; `M≥85274`).
⇒ `ζ_1^{loc}(M)→0` along `B_T` ⇐ Lemma G and `K^F_M≤N^{7/5−6η/π²−ε}` for some `ε>0`.
Same with `η=η_N=(loglogN)^{−1/2}` (`LIC:7`): `C√(βMη_N)=o(logN)`, `6η_N/π²→0`.

## 5. Step F in mean: the failing step

Every step except `K^F_M` is exact with `N`-independent constants (up to `β^{3M/2}=N^{o(1)}`). `K^F_M` is the first moment required in `ZL@P:106`, now with an explicit local `Φ_S`.

### 5.1 Exponential form
`Φ_S≤e^{c_1𝒢^1_S}`; first moment (I5)(A6), `LW@P:59-63`: `E_0tr_{12}|D|^{−1}(x,x)=V^{−1}E_0tr|D|^{−1}≤4[3+E_0(Y+A)]`, every `x` ⇒
`E_0𝒢^1_S≤4(M+1)coth⁴α[3+(R_1−L_1)+E_0Y]` (under (W2)+[I5]+[I3]: `≤4(M+1)coth⁴α[3+α_N+Cq²+2C_1/β]`).
`E_0e^{c_1𝒢^1_S}`: exponential moment, `c_1≥8.19`. [H] infinite at each large fixed `N`: tube `Pr_0(2Nσ_min<s)≥c_Ns⁶` (`ER@P:7`) gives a polynomial tail of `1/σ_min`; `𝒢^1_S≥n_{σ_min}/σ_min` with `n_{σ_min}>0` on the tube (weight of the tube mode at `Σ_S` not proved positive).

### 5.2 Saturated form
(3.2): per quartet `min{4Λ_S, c_1n_σ/σ}`. A quartet with `c_1n_σ/σ≥4Λ_S` contributes `(1+2c_1𝒢^1_S)^4≍(n_σ/σ)^4`; the true single-mode factor is `≍(n_σ/σ)^2` [H] (the Weyl split costs rank `2r`, `BL@P:40`). Required input: `E_0[(Y+A)∏_{T}(1+2c_1𝒢^1_S)^{4}·e^{c_1Σ_{σ∉T}n_σ/σ}]≤N^{7/5−6η/π²−ε}`, i.e. local level repulsion + transversality + invisible local Wegner (`LW@P:124-131` with `S` in place of `e`). Not implied by (W2), (DL), [I5], [I3] (`AR@P:98-102`, `LW@P:133-136`).

### 5.3 The choice of `U'` on `S` cannot make `Φ_S` bounded
(a) Support. `U|_S` is arbitrary on `A_S`; `Δ≠0` on edges of `S` adjacent to `ext`; `n_σ` charges modes of `D(U')` at `Σ_S∋` sites adjacent to the random `ext`.
(b) No local gap on flat regions. `U'` flat on a cube `Q` of side `L` (gauge `U'=1` on `Q`), `f` smooth, `suppf⊂` central half of `Q`, `‖f‖_2=1`, `χ∈ℂ^{12}`, `ψ=fχ`, `l=⌊L/8⌋`:
`D(U')ψ=D_l(U')ψ+O(98(97/98)^l)` (I4), `D_l(U')ψ=D_l^{free}ψ` (propagation `≤2l−1<L/4`), `D^{free}(p=0)=½(1+chir·sign(−chir))=0`, `|D^{free}(p)|≤C|p|` ⇒
**`‖D(U')ψ‖≤C‖∇f‖_2+98(97/98)^{⌊L/8⌋}≤C'/L+98(97/98)^{⌊L/8⌋}`**: no `L`-independent local gap; Combes–Thomas has no gap to use on flat or near-identity regions (massless overlap).
(c) Even with a local gap `g_Q` in a core of `S` (non-flat background), Combes–Thomas lowers `n_σ` of an exterior mode by a factor `≥e^{−c g_Q w}` independent of `σ`; `n_σ/σ→∞` as `σ→0`. Admitted fields: `g_Q≲‖F‖^{1/2}`, `‖1−U_p‖<1/120` [H]; a core with `g_Qw≫1` costs action `≳(g_Qw)⁴`, comparable to `Δ_η` [H].
(d) Nonlocal near-zero modes (the replacement destroys `p_0` elsewhere) [H]. `ext` with an instanton `I_ext` far from `S` and an anti-instanton `A_ext` adjacent to `S`; `U` = `ext`+instanton `I_box` in `S` (`ν=4`, `h=1`); `U'` = `ext`+any `ν=0` filling. In `U`: exact zero quartet ≈ `I_ext`-mode, `A_ext`–`I_box` split by `t_near=O(1)`. In `U'`: `I_ext`–`A_ext` split by `t_far(R)→0` (power law in the separation `R≤N/2`). `p_red(U)/p_0(U')≍(t_near/t_far)²` for every filling `U'`: unbounded pointwise, uniformly over box replacements. Under `μ_0` the weight `p_0(U')∝t_far²` cancels it: contribution to `K^F_M` `≍V·M·∫^NR³dR·e^{−2βS_I}` [H], `→0` on `B_T` (`S_I≥9π²/5` ⇒ `N^{8−54/5}`). Hence only an in-mean statement can hold; it is a dilute-gas (cluster) estimate for the `p_0`-weighted measure.
[N] 2D U(1) toy (`iapair2d_R.py`, `N=24`, box `8×8`, `M=112`): `logX=log p_red(U)−log p_0(U')`: vacuum ext `1.217`; pair, `R=4..12`: `1.34–1.41`; two different box fillings `U'` agree to `≤0.008`. Weak in 2D (U(1) 2D zero modes `|ψ|∝1/r`, not normalizable: `t_far/t_near` only logarithmic); the 4D power law is not tested.
(e) Truncation is circular. `Φ_S≤λ` on a good set; the complement contributes `E_β[p_red1_{A_S}1_{Φ_S>λ}]`, a `ζ_1`-type integral (`ZL@P:105`), not `μ_0(Φ_S>λ)`.

### 5.4 Exact failing step
(4.1)–(4.2) reduce `ζ_1^{loc}(M)→0` on `B_T` to: Lemma G (`𝒳_S=∅`) and
**`max_{|S|≤M}E_0[(Y+A)Φ_S]≤N^{7/5−6η/π²−ε}`**, `Φ_S` of (3.3) (or any pointwise majorant of `sup_{U∈A_S(ext)}V^{−1}p_red(U)/p_0(U')`).
Pointwise (`sup` over `ext`) the ratio is unbounded for every choice of `U'` [H, 5.3(d)]; the available majorants are exponentials of the local Green function `𝒢^1_S(U')`, whose first moment alone is controlled (5.1). The bound fails at the passage from the pointwise local comparison (P1–P3, proved) to its `μ_0`-first moment.

## 6. Numerics

`ineq2d.py` (2D U(1) overlap, Wilson `r=1`, mass `−1`, antiperiodic direction 2, `d=2` in `b`, `‖Δ‖` measured, box `6×6`, `M=60`): chain of P1 checked on `vac` and `pair_near`, `N=12,16,20` (all `m`), `N=24,28` (`m=0.01`), `m∈{0.01,0.1,0.5}`, `U` with one exact zero mode:

| N | ext | m | `log p_m(U)−log p_m(U')` | `½Σlog(1+s_j(Y_m))` | `½‖Y_m‖_1` | P1(i) | P1(ii) |
|---|---|---|---|---|---|---|---|
| 12 | vac | 0.01 | −1.241 | 3.745 | 4.627 | 52.22 | 412.7 |
| 16 | vac | 0.01 | −1.179 | 3.760 | 4.657 | 52.60 | 493.8 |
| 20 | vac | 0.01 | −1.137 | 3.769 | 4.675 | 52.82 | 535.8 |
| 20 | pair | 0.01 | −1.054 | 3.846 | 4.803 | 56.26 | 575.6 |
| 24 | vac | 0.01 | −1.105 | 3.775 | 4.687 | 52.96 | 557.0 |
| 28 | vac | 0.01 | −1.080 | 3.779 | 4.695 | 53.07 | 567.7 |
| 28 | pair | 0.01 | −0.745 | 3.843 | 4.838 | 54.74 | 588.7 |
| 20 | pair | 0.50 | −0.022 | 1.716 | 1.880 | 21.42 | 235.0 |

All 22 rows: inequalities hold in order (`ok=True`). P1(i) `N`-stable (52.2→53.1); P1(ii) (vac) 412.7, 493.8, 535.8, 557.0, 567.7 at `N=12..28`: saturating (torus sum of `e^{−2αφ_S}` filling up).
