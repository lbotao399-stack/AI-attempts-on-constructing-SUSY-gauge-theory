Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head b0c7c30. Distinct (non-Anthropic) analytic review requested.

# Higher moments: mass derivatives of log Z_m, local resolvent moments, (F̄_B,p) chain

Keys. `P` = `b0c7c30` (PR #600 head, read-only clone). `Mn` = `90391b4e5a51ed61ef6d216ff67112d6cfe70da7` (main, fetched). `OA` = `n1/research/overlap_adjoint_20261205/`, `CC` = `OA/claude_c14_20261216/`.
`FT` = `CC/fine_tags_one_variable.md`, `AR` = `CC/annealed_reduction.md`, `ER` = `CC/errata_review_604.md`, `LB` = `CC/low_band_zero_sectors.md`, `LW` = `CC/local_wegner/local_wegner.md`, `ZL` = `CC/zeta1_logmoment/zeta1_logmoment.md`, `BFW` = `CC/box_fermion_weight/box_fermion_weight.md`, `BL` = `CC/bernstein_locality/bernstein_locality.md`, `GD` = `CC/gaussian_domination_gauge.md` (all `@P`); `FS` = `OA/overlap_fine_susceptibility_dec14.md@Mn`.
[N] numerical, [H] heuristic, unmarked = proved here or imported with citation. Files in `c14/HM/`: `hm2d.py`, `guard.sh` (copy of `c14/Fa/guard.sh`), outputs `mass_L4.out`, `mass_L4w.out`, `mass_L6.out`, `mass_L6w.out`, `mom_W.out`.

## 0. Imported (read at the stated commit)

- (I0) `FS@Mn:45-49`: `Pf(C[D+m(1−D)]) = ∏_l[v_l+m²(1−v_l)] = Σ_jp_{2j}m^{2j}`; `FS@Mn:52-55`: `P_{2j}=∫p_{2j}dμ_β`, `Z_0=P_0`, `R_j=P_{2j}/(V^jZ_0)`.
- (I1) `FS@Mn:76-82` ([I5], Codex proof): `R_j−L_j = α_N^j/j!+O_j(q²)`; `FT@P:18` ([I3]): `0<c≤α_N≤C`.
- (I2) `FT@P:54-57` (2.1), `:62-65` (2.2), `:77` (2.4) `L_1=E_0Y+ζ_1`, `:87` (3.1) `V^{−n}e_n(w_Hi) ≥ 1/(n!8160^n)`, `:98-104` (on `E`: `A≤C_A`, `V^{−n}e_n(w_Hi)≤A^n/n!`), `:121` `R_j−L_j = E_0[V^{−j}e_j(w_Hi)]`, `:165` (8.1).
- (I3) `LB@P:17` ([J7]): on `E`, `u_0≤t≤t_0`: `|rankΠ_t/(Vt⁴)−6/π²| ≤ C_7[u_0/t+t²+1/(Nt)]`, `rankΠ_t = 4#{σ≤t}`; `LB@P:18` ([J8]): `μ_0(E^c) ≤ e^{−Vσ}`, also in every coefficient law; `LB@P:20` ([J10]): `|log P_0(T_ε,2Nσ_min<s)+9VlogN−(9/2)Vlog(1+β)−6log s| ≤ C_εV`; `LB@P:94-99` (§2.4): `e^{−Vσ}R_j → 0`; `LB@P:147-152` (§3.2): `#{v≤u_0²} ≤ c_1Vu_0⁴` on `E`, `c_1=(6/π²+3C_7)/4`.
- (I4) `AR@P:29-30` ((W2), `k=1` vacuum = **(W_1)**: `n(ε) := V^{−1}E_0#{0<v≤ε} ≤ C_1ε²`, `0<ε≤1/β`) — hypothesis ([H-B1], `ZL@P:65`); `AR@P:14` (A4): admitted `½ ≤ H² ≤ 49`; `AR@P:16` (A6): `μ_0` translation invariant; `AR@P:78-80` (Lemma 3.2).
- (I5) `ER@P:7`: `E_0Y³=∞` at fixed `N`.
- (I6) `LW@P:44-47` (Lemma L'), `:57-64` (Cor 2.3), `:72-74` (§2.5), `:119-131` ((6.1), Theorem 6.2); `BL@P:25-32` (Lemma L, proof), `:35-39` ((1.4)).
- (I7) `BFW@P:11` (`e^{β/4800} = N^{6.33·10^{−5}+o(1)}` on `B_T`), `:93-95` (4.1), `:116-122` (§6.1), `:124-131` (§6.2: `t=(p−1)a_1^{(M)}`, box Lemma L'); `GD@P:131-133` (Prop 3.5(b)).

Notation. `w=(1−v)/v`, `e_j` elementary symmetric, `p_k(w)=Σ_lw_l^k`, `Lo={0<v≤1/β}`, `Hi={v>1/β}`, `ε_k=V^{−k}e_k(w_Lo)`, `Y=ε_1`, `A=V^{−1}Σ_{Hi}w`. `σ_l=√v_l` (multiplicity 4). Site weight `0≤f≤1`, `F:=f⊗1_{12}`, `‖f‖_1:=Σ_yf(y)`, `𝒢_f:=tr(|D|^{−1}F)`; `Q_B:=(1/π)∫(H−it)^{−1}P_B(H+it)^{−1}dt`, `𝒢'_B:=tr(|D|^{−1}Q_B)`, `|B|:=#sites(B)`. `x:=m²`.

---

## 1. Mass derivatives of log Z_m at m=0

### 1.1 Product form (check)
`v+m²(1−v) = v(1+m²w)`, `v>0` ⇒ on `{h=0}`: **`p_m = p_0∏_l(1+m²w_l)`**, `p_{2j}=p_0e_j(w)` (= `FT@P:54-57`). On `{h≥1}`: `p_m = m^{2h}p_{red}∏_{Pos}(1+m²w_l)`.

### 1.2 Exact Taylor identities
`Z_m := ∫p_mdμ_β = Σ_jP_{2j}x^j` (polynomial, degree `3V`):
**`(1/j!)∂_x^j(Z_m/Z_0)|_{x=0} = V^jR_j = E_0[e_j(w)] + Σ_{h=1}^{j}V^hζ_hE_{*,h}[e_{j−h}(w_{Pos})]`**  (1.1)
(`FT@P:62-65` integrated). `Z_m/Z_0 = E_0∏(1+xw_l) + Σ_{h≥1}V^hζ_hx^hE_{*,h}∏_{Pos}(1+xw_l)`: multilinear in each `w_l` ⇒ Taylor coefficients contain only square-free monomials `w_{l_1}…w_{l_j}`, `l_i` distinct.
Cumulants `κ_j := ∂_x^jlog(Z_m/Z_0)|_0`: `κ_1 = VR_1`, `κ_2 = V²(2R_2−R_1²)`; (I1): `V^{−2}κ_2 = 2L_2−2α_NL_1−L_1²+O(q²)(1+L_1)`.
Vacuum part of `κ_2`: `2E_0e_2−(E_0e_1)² = Var_0(p_1)−E_0p_2` (`2e_2=p_1²−p_2`): only the difference is a mass derivative; `E_0p_2` separately is not.
Pointwise: `∂_x^klog p_m|_0 = (−1)^{k−1}(k−1)!p_k(w)` — power sums appear in `log p_m`, not in `Z_m`.

### 1.3 Fixed N
`p_{2j} = Σ_{|S|=j}∏_S(1−v)∏_{S^c}v ≤ C(3V,j)` ⇒ **`E_0e_j(w) ≤ C(3V,j)/Z_0 < ∞`, `0≤j≤3V`** (incl. `e_{3V}=∏w`).
Mechanism: `p_0w_{l_1}…w_{l_j} = ∏_S(1−v)∏_{S^c}v ≤ 1` (distinct labels); `p_0w_l^k = (1−v_l)^kv_l^{1−k}∏_{l'≠l}v_{l'}` unbounded for `k≥2`.
(I3) [J10]: `μ_0(σ_min<s/2N) ≥ c_{N,β}s⁶` ⇒ `μ_0(w_max>t) ≥ μ_0(v_min<(1+t)^{−1}) ≥ c'_{N,β}(1+t)^{−3}` ⇒
**`E_0w_max^k = ∞` (k≥3)**, `E_0p_k(w)=∞` (k≥3), `E_0σ_min^{−6}=∞`, `E_0(V^{−1}tr|D|^{−1})^6=∞`.
`E_0Y³=∞`: `Y³ ≥ V^{−3}w_max³` on `{v_min≤1/β}`; `Y³ = V^{−3}[p_3+3(p_1p_2−p_3)+6e_3](w_Lo)` and `p_3` is a non-square-free (single-quartet) monomial, outside (1.1). `E_0e_3(w)<∞` at the same time.
`E_0p_2(w) < ∞` at fixed `N`: needs `μ_β(v_l<ε) ≤ Cε^{1+δ}`; [H] (tube: `μ_β`-exponent `4` in `σ` ⇒ `μ_0(w>t) ≍ t^{−3}`).

### 1.4 Uniform bounds along B_T
`e_j(w_{Lo}∪w_{Hi}) = Σ_ke_k(w_Lo)e_{j−k}(w_Hi)`, `h=0` `μ_0`-a.s.:
`E_0[V^{−j}e_j(w)] = (R_j−L_j) + Σ_{k=1}^{j}E_0[ε_kV^{−(j−k)}e_{j−k}(w_Hi)]`  (exact).
Upper (on `E`: (I2) `:98-104`; off `E`: `E_0[V^{−j}e_j(w)1_{E^c}] ≤ V^{−j}Z_0^{−1}∫_{E^c}p_{2j}dμ_β ≤ e^{−Vσ}R_j`):
`E_0[V^{−j}e_j(w)] ≤ α_N^j/j! + O_j(q²) + Σ_{k=1}^{j}C_A^{j−k}/(j−k)!·E_0ε_k + e^{−Vσ}R_j`, last term `→0` (I3 §2.4).
Lower ((I2) (3.1), `β>256`, `V≥64j`): `E_0[V^{−j}e_j(w)] ≥ α_N^j/j! − C_jq² + Σ_{k=1}^{j}E_0ε_k/((j−k)!8160^{j−k})`.
**`sup_NE_0[V^{−j}e_j(w)] < ∞ ⇔ sup_NE_0ε_k < ∞ ∀1≤k≤j`**; `ζ_h` does not enter.
**`E_0[V^{−j}e_j(w_Hi)] = α_N^j/j!+O_j(q²)`, every fixed `j`**: proved ([I5]+[I3]), no hypothesis.
`(W_k)_{k≤j}` (`LB@P:42`: `E_0ε_k ≤ 2^kC_kβ^{−k}/k!`) ⇒ `E_0[V^{−j}e_j(w)] = α_N^j/j! + O_j(q²)`.
`(W_1)` only ⇒ `j=1`: `E_0[V^{−1}e_1(w)] = E_0(Y+A) = α_N+O(q²)+O(1/β)`. `j≥2` needs `(W_2)` (two-point count `n_2`).

### 1.5 Power moments of Y (global)
Shells `S_k := {l: v_l∈(a_k/4,a_k]}`, `a_k := 4^{−k}/β`, `k≥0` (`∪_kS_k = Lo`), `w ≤ 4/a_k` on `S_k`, `V^{−1}#S_k ≤ 3`, `E_0V^{−1}#S_k ≤ n(a_k) ≤ C_1a_k²` (W_1). Minkowski, `‖X‖_s ≤ (sup X)^{1−1/s}(EX)^{1/s}`:
`‖Y‖_{L^s(μ_0)} ≤ Σ_{k≥0}(4/a_k)3^{1−1/s}C_1^{1/s}a_k^{2/s} = 4·3^{1−1/s}C_1^{1/s}β^{1−2/s}Σ_k4^{k(1−2/s)} = 4·3^{1−1/s}C_1^{1/s}β^{1−2/s}/(1−4^{1−2/s})`
⇒ **`(W_1)` ⇒ `E_0Y^s = O(β^{s−2}) → 0`, `1≤s<2`**. `s=2`: the shell sum is `Σ_k1` (log-divergent): `(W_1)` gives no `E_0Y²`. Fixed-`N` window `s<3` (1.3) exceeds what `(W_1)` (exponent `ε²`) controls; `s∈[2,3)` needs `n(ε) ≤ Cε^{2+δ}` for `ε ≲ N^{−2}` ([H-B1] IR form `n ≲ 64N²ε³`, `LB@P:52`).

---

## 2. Local moments

### 2.1 Theorem M (Hölder between local sup and translation-averaged count)
Inputs: (I3) [J7], [J8], §3.2 (proved/imported), (I4) (A4), (A6), and `(W_1)` (hypothesis). `t_0` (J7 range, `≤1`), `κ_s := 1−4/s`.
Spectral shells `I_k = (b_k/2,b_k]` (ratio `≤2`, `t_0` and `β^{−1/2}` shell endpoints, last shell above `β^{−1/2}` truncated): `b_k = t_02^{−k}` while `t_02^{−k} > β^{−1/2}`, then `b = β^{−1/2}2^{−j}`, `j≥0`. `E^{(k)} := 1_{I_k}(|D|)`, `W_k := tr(E^{(k)}F)`, `n_k := V^{−1}E_0#{l: σ_l∈I_k}`.
(a) `𝒢_f = tr(|D|^{−1}F) ≤ t_0^{−1}trF + Σ_k(2/b_k)W_k`, `trF = 12‖f‖_1` (`|D|^{−1}E^{(k)} ≤ (2/b_k)E^{(k)}`, `F≥0`).
(b) `0 ≤ W_k ≤ trF = 12‖f‖_1` (`0≤E^{(k)}≤1`).
(c) `Σ_xF_{·+x} = ‖f‖_1·1`, (A6) (`tr(E^{(k)}F_{·+x})` gauge invariant, seam by site-diagonal sign): `E_0W_k = V^{−1}‖f‖_1E_0rankE^{(k)} = 4‖f‖_1n_k`.
(d) (b),(c): `‖W_k‖_{L^s(μ_0)} ≤ (12‖f‖_1)^{1−1/s}(4‖f‖_1n_k)^{1/s} = 12·3^{−1/s}‖f‖_1n_k^{1/s}`.
(e) counts: `b_k∈[u_0,t_0]`: `n_k ≤ c_2b_k⁴+3e^{−Vσ}`, `c_2 := ¼(6/π²+3C_7)` (J7 on `E`, `u_0/t≤1`, `Nt≥Nu_0≥1`, `t≤t_0≤1`; J8 off `E`);
`b_k∈(β^{−1/2},u_0)`: `n_k ≤ c_1u_0⁴+3e^{−Vσ}` (§3.2); `b_k≤β^{−1/2}`: `n_k ≤ n(b_k²) ≤ C_1b_k⁴` (W_1).
(f) Minkowski over shells, `(a+b)^{1/s}≤a^{1/s}+b^{1/s}`:
`‖𝒢_f‖_s/‖f‖_1 ≤ 12/t_0 + 24·3^{−1/s}[c_2^{1/s}t_0^{−κ_s}/(1−2^{κ_s}) + (log_2(u_0√β)+2)√β(c_1u_0⁴)^{1/s} + (log_2(t_0√β)+2)√β(3e^{−Vσ})^{1/s} + C_1^{1/s}β^{κ_s/2}/(1−2^{κ_s})]`.
On `B_T`: `√β·u_0^{4/s} = β^{1/2−2/s}(log β)^{2/s}` → 0, `√βlogβ·e^{−Vσ/s}` → 0, `β^{κ_s/2}` → 0 for `s<4`.
**Theorem M. `1≤s<4`: `limsup_N‖𝒢_f‖_{L^s(μ_0)} ≤ ‖f‖_1·K_s`, `K_s := 12/t_0 + 24·3^{−1/s}c_2^{1/s}t_0^{4/s−1}/(1−2^{1−4/s})`.**
For `𝒢'_B`: `F → Q_B`, `Q_B ≤ |H|^{−1} ≤ √2` (A4), `trQ_B = tr(P_B|H|^{−1}) ≤ 12√2|B|`, `Σ_xQ_{B+x} = |B||H|^{−1}`: same with `12 → 12√2`, `4 → 4√2`:
**`limsup_N‖𝒢'_B‖_{L^s(μ_0)} ≤ √2|B|K_s`, `1≤s<4`**, i.e. `δ<3`. Exponential weight `f = e^{−2αφ_B}`: `‖f‖_1 ≤ C(α)|B|`.
|B|-dependence linear and sharp: `𝒢'_B ≥ trQ_B = tr(P_B|H|^{−1}) ≥ 12|B|/7` pointwise (`|D|≤1`, `‖H‖≤7`).
Split: `𝒢'_B = 𝒢'^{Hi}_B + 𝒢'^{Lo}_B` (`σ ≷ β^{−1/2}`). **`𝒢'^{Hi}_B`: `s<4` uniform from [J7],[J8] alone** (no `(W_1)`); `𝒢'^{Lo}_B`: `‖·‖_s = O(β^{(1/2)(1−4/s)}) → 0` under `(W_1)`.
Low band from `E_0Y` only (shells `b_j = β^{−1/2}2^{−j}`; `w ≥ 1/b_j²−1 ≥ 1/(2b_j²)` on `I_j` ⇒ `n_j ≤ 2b_j²y_j`, `y_j := E_0V^{−1}Σ_{σ_l∈I_j}w_l`, `Σy_j ≤ E_0Y`; Hölder in `j`, `s' = s/(s−1)`):
`‖𝒢'^{Lo}_B‖_s ≤ 24√2·3^{−1/s}2^{1/s}|B|Σ_jb_j^{2/s−1}y_j^{1/s} ≤ 24√2·3^{−1/s}2^{1/s}|B|β^{(1/2)(1−2/s)}(Σ_j2^{j(1−2/s)s'})^{1/s'}(E_0Y)^{1/s}`, `s<2`
⇒ `s<2` uniform ⇐ `E_0Y ≤ Cβ^{(2−s)/2}`; `E_0Y ≤ L_1` (2.4), `L_1` bounded ⇔ degree-4 fine-tag error bounded (`FT@P:165`).
Local `(D*D)^{−1}`: `g_f := tr((D*D)^{−1}F)`, shell weights `4/b_k²`: `Σ_kb_k^{4/s−2}` ⇒ uniform `s<2` under `(W_1)` (same as global Y, 1.5).
Polynomial tail of the visible count (Markov): `#𝒮_B := #{σ: r^B_σ≥ρ} ≤ 𝒢'_B/ρ` ⇒ **`μ_0(#𝒮_B ≥ n) ≤ (√2K_s|B|/(ρn))^s`, `s<4`** (asymptotically); `N^*_B = #𝒮_B` when every `σ∈𝒮_B` has `m_σ=4` (`N^*_B ≥ #𝒮_B` always).

### 2.2 Exponent windows
| object | proved uniform (`(W_1)`) | fixed `N` |
|---|---|---|
| `E_0[V^{−j}e_j(w_Hi)]` | all `j` (no `(W)`) | finite |
| `E_0[V^{−j}e_j(w)]` | `j=1`; all `j` under `(W2)` | finite, all `j≤3V` |
| `E_0Y^s` | `s<2` (→0) | `=∞` for `s≥3` |
| `E_0(𝒢'_B)^s` | `s<4`, `≤(√2K_s|B|)^s` | `=∞` for `s≥6` if the tube mode has `⟨ψ,Q_Bψ⟩≥c_N` [H] |
| `E_0g_f^s` | `s<2` | `=∞` for `s≥3` (same mode) [H] |
Threshold `4` = exponent of the count `#{σ≤t} ≲ Vt⁴` in both bulk ([J7]) and `(W_1)`: without (DL) only `sup_xW_k ≤ trF` is used. `s∈[4,6)`: needs (DL)-type local information or `n(ε) ≤ Cε^{2+δ}` and a bulk bound with local weights `O(|B|/V)`.

### 2.3 Localized mass
`D_M := D + ½{M,1−D}`, `M = m(·)⊗1` site-diagonal real; `M=m1` ⇒ `D_M = D+m(1−D)`.
Antisymmetry: `C^T=−C`, `(CD)^T=−CD` ⇒ `D^TC=CD`; `(CM)^T = −CM` (`[M,C]=0`); `(CMD)^T = D^TMC^T = −D^TCM = −CDM` ⇒ `(C·½(MD+DM))^T = −C·½(MD+DM)` ⇒
**`CD_M = CD + CM − ½C(MD+DM)` antisymmetric**: `Pf(CD_M)` defined, polynomial in `{m(x)}`, `Pf² = det C·det D_M`.
Product formula: requires `[M,D]=0`; fails for `M ≠ m1`.
Reality (2D toy): `T := (σ_1⊗1_3⊗1_V)K`: `Tγ_μT^{−1}=γ_μ`, `Tσ_3T^{−1}=−σ_3`, `R` real ⇒ `TXT^{−1}=X`, `THT^{−1}=−H`, `TDT^{−1}=D`, `TMT^{−1}=M` ⇒ spectrum of `D_M` closed under conjugation, `det D_M∈ℝ`. Sign of `det D_M`: not proved; [N] `>0`.
Derivatives at `M=0` (`D^{−1}=1+iK`, `K` Hermitian, `D` normal on the GW circle: `Re(1/d)=1`, `κ²=|1−d|²/|d|²=w`), `M = mP`, `X:=½{P,1−D}`:
`∂_mlog det D_{mP}|_0 = tr(D^{−1}X) = tr(P(D^{−1}−1)) = i·tr(PK)` (purely imaginary);
`∂_m²log|det D_{mP}||_0 = c_2 := −Re tr((D^{−1}X)²) = Σ_{a,b}|⟨ψ_a,Pψ_b⟩|²h(κ_a,κ_b)`,
`h(a,b) = ½ab + ¼(1+ab)[a²/(1+a²)+b²/(1+b²)]` (`K` eigenpairs `(κ_a,ψ_a)`; from `D^{−1}X = ½i[(1+iK)PK(1+iK)^{−1}+KP]`).
`P=1`: `h(κ,κ)=κ²` ⇒ `c_2 = trK² = Σ_{eig}w = 4Σ_lw_l` (= `∂_m²` of `2log p_m`). `h(κ,−κ) = −κ⁴/(1+κ²) < 0`: `c_2` not termwise positive.
Near-zero pair `κ_± = ±κ`, `ψ_− = chirψ_+`: `c_2 ≈ 2κ²(⟨ψ_+,Pψ_+⟩² − |⟨ψ_+,Pchirψ_+⟩|²) ≥ 0` (Cauchy–Schwarz, `[P,chir]=0`); quadratic in the local weight: `≍ σ^{−2}(|B|/V)²` per delocalized mode vs `𝒢'_B ≍ σ^{−1}|B|/V`, `tr(P(D*D)^{−1}) ≍ σ^{−2}|B|/V`.
Consequence: `Z_{mP}/Z_0` Taylor coefficients give exact `E_0` of signed, weight-quadratic local quantities (`c_2`; mixed `∂_{m_1}∂_{m_2}`: `−Re tr(D^{−1}X_1D^{−1}X_2)`); no multilinear positive structure ⇒ no bound on `E_0(𝒢'_B)^{1+δ}` from this route. Route of 2.1 used instead.

---

## 3. (F̄_B,p): chain

### 3.1 Chain (box Lemma L' at the field point; `BFW@P:124-130`, `LW@P:119-122` with box constants)
`𝒮 := {σ: r^B_σ(U) ≥ ρ}`, `r^B_σ := tr(E_σQ_B)/σ`, `N^* := ¼Σ_𝒮m_σ`, `r^* := max_σr^B_σ ≤ 𝒢'_B`, `R^* := Σ_{σ∉𝒮}r^B_σ ≤ 𝒢'_B`, `c''_B := (r^B_Δ/4+½)c'_B`:
`B_B ≤ 4N^*[log(1+N^*)+log(1+4N^*)+log(1+½c'_Br^*)] + c''_BR^*`.
(1.2)+(4.1) of BFW, `{s^w_B ≤ S̄}`, `t := (p−1)a_1^{(M)}(S̄)`, Hölder `(a_1,a_2,a_3)`, `Σ1/a_i=1`:
`E_0[ρ_B^{p−1}] ≤ e^{(p−1)Mβ/4800}(8S̄)^{p−1}·[E_0(1+4N^*)^{8a_1tN^*}]^{1/a_1}·[E_0(1+½c'_Br^*)^{4a_2tN^*}]^{1/a_2}·[E_0e^{a_3c''_BtR^*}]^{1/a_3}` (+ the event `{s^w_B>S̄}`).
Middle factor, `n_s := ⌈s/(4a_2t)⌉`, Hölder on `{N^*=n}`, Theorem M:
`E_0(1+½c'_Br^*)^{4a_2tN^*} ≤ Σ_{n<n_s}(1+½c'_B√2K_s|B|)^{4a_2tn}μ_0(N^*=n)^{1−4a_2tn/s} + E_0[(1+½c'_B𝒢'_B)^{4a_2tN^*}1_{N^*≥n_s}]`.
**Proved part: the `{N^*_B ≤ n}` part of the middle factor is uniformly bounded if `4a_2tn < s < 4`, i.e. `p−1 < 1/(a_2·n·a_1^{(M)}(S̄))`** (`a_2=3`: `p−1 < 1/(3na_1^{(M)})`; `n=1`, single-link value `a_1(1)=7.786`: `p < 1.0428`). Replaces the toy exponent `a≈3.4` of `BFW@P:126` by the proved `s<4` (under `(W_1)`); the toy condition `12t<a` becomes `12t<4`.

Scope (`g0_transfer/g0_transfer.md` §2.2): `a_1(1) = 7.786` is the single-link (`κ_0 = 6`) constant, valid for `|B| = 1`. `M`-link form (`κ_0 < 2.54`): `a_1^{(M)} > 8.407 + (log 48M + 5.556·10^{−4}M)/0.932`, `a_1^{(1)} > 12.56` ⇒ `p < 1.0265` (`a_2 = 3`), `p < 1.080` (any `a_2`).

### 3.2 Remaining
(R1) `(LR)` for `N^*_B` at the field point: superexponential tail (first factor; `n≥n_s` part of the middle factor). Proved: only `μ_0(#𝒮_B≥n) ≤ (√2K_s|B|/(ρn))^s`, `s<4` (2.1).
(R2) `(LW_λ)`, `λ = a_3c''_Bt`: `E_0e^{λR^*} < ∞`. `R^* ≤ 12√2|B|/σ_1 + Σ_{σ<σ_1, r_σ<ρ}r_σ`: the deterministic part is free; the low invisible part needs local (DL)-type input: Theorem M gives only `s<4` moments of `R^*`, and a cap by counts reintroduces the global count `#{σ<σ_1} ≍ Vσ_1⁴`.
(R3) `μ_0(s^w_B>S̄)` and moments of `log s^w_B`: open (`ZL@P:73-76` single link).
(R4) `e^{(p−1)Mβ/4800} = N^{(p−1)M·6.33·10^{−5}+o(1)}` on `B_T` (`BFW@P:11`): not uniform for fixed `p>1`. Uniform iff `p_N−1 ≤ θ/β`; then `t = θa_1^{(M)}/β → 0`, the proved range covers `N^* ≤ cβ/(a_2θa_1^{(M)})`, `λ = O(1/β)` in (R2), and in `GD@P:131-133` `q = p/(p−1) ≈ β/θ` ⇒ `qσ_G²⟨s,Gs⟩/(2β) ≈ σ_G²⟨s,Gs⟩/(2θ)`: the `1/β` variance gain is lost.
(R5) `(W_1)` itself (hypothesis, `ZL@P:65`); without it only `𝒢'^{Hi}_B` (2.1) is unconditional.

---

## 4. Numerics (2D SU(2) adjoint overlap toy; model of `LW@P:142`)

### 4.1 Localized mass (`hm2d.py mass`; `L=4,6`; generic seam holonomy, and window `(0,π/2)+[−0.05,0.05]²` (near zero modes, `σ_min ≈ 6–11·10^{−3}`); `B` = one site, `2×2` sites, all sites; `m ∈ {10^{−3},0.1,0.3,1}`; 3 random `M≥0` per field)
- `|arg det D_M|/π ≤ 8.7·10^{−16}`, conjugation pairing of `spec D_M` `≤ 2.7·10^{−14}`, `det D_M>0`, `log|det D_M|−log|det D| > 0` (min `3.8·10^{−7}` at `m=10^{−3}`): all fields, all `M` tested.
- `Re tr(D^{−1}X) ≤ 4·10^{−11}` (relative); `c_2` = finite difference = `h`-formula (7 digits); `P=1`: `c_2 = trK² = Σ_{eig}w`.
- 30 site/box rows: `c_2 > 0`; `c_2/trPKPK ∈ [1.0003, 101.5]`; `c_2/tr(PK²) ≤ 0.36`; window: `trPKPK/tr(PK²) ≈ 1/V` (site), i.e. `c_2 ≍ σ^{−2}P_{aa}²`.

### 4.2 Moments of `𝒢'` (`hm2d.py mom` on the `LW` samples `c14/W/lw2d_*.npy`, SHA-256 equal to `c14/W/npy_sha256.txt`; link `e`, `μ_0` = `p_0`-reweighting)
| run | `V` | `E_0𝒢'^s`, `s=1..5` |
|---|---|---|
| generic `L=4` | 16 | 11.66, 136.4, 1602, 1.92e4, 3.37e5 |
| generic `L=6` | 36 | 12.03, 144.9, 1748, 2.11e4, 2.56e5 |
| generic `L=8` | 64 | 12.20, 148.9, 1818, 2.22e4, 2.72e5 |
| window `L=6` | 36 | 41.3, 1837, 9.66e4, 9.88e6, 5.10e9 |
| window `L=8` | 64 | 34.5, 1262, 5.23e4, 3.05e6, 4.02e8 |
Generic: `V`-independent through `s=5` (within sampling). Window: weighted Hill exponent of `𝒢'` `≈ 4.0–5.3` (`μ_0`), `≈ 1.9–2.4` (quenched), `k = 20,50,200` (importance-weighted; indicative only); consistent with `LW@P:157` (`r_max`: 3.3–3.7 `μ_0`, 1.5–1.8 quenched). 2D exponents differ from 4D (`J10`: 6 in `σ`).

### 4.3 Runs (`guard.sh`: `python3 -I -B`, one thread, kill at 900 MB RSS / 115 s; one process at a time)
| command | output | time | peak RSS |
|---|---|---|---|
| `hm2d.py mass 4 3 1 1e-3 0` | `mass_L4.out` | 0.2 s | 36 MB |
| `hm2d.py mass 4 4 2 1e-3 0.05` | `mass_L4w.out` | 0.3 s | 37 MB |
| `hm2d.py mass 6 4 3 1e-3 0` | `mass_L6.out` | 1.4 s | 50 MB |
| `hm2d.py mass 6 4 4 1e-3 0.05` | `mass_L6w.out` | 1.4 s | 51 MB |
| `hm2d.py mom ../W/lw2d_*.npy` (5 files) | `mom_W.out` | 0.05 s | < 40 MB |
