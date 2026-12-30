Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head bb04d18. Distinct (non-Anthropic) analytic review requested.

# (W_1), vacuum sector: exact reformulations, proved parts, weakest forms used, exact gap

Keys. `P` = `bb04d185c43646139fb0186108527fb213f66bcd` (PR #600 head). `Mn` = `90391b4e5a51ed61ef6d216ff67112d6cfe70da7` (main). `OA` = `n1/research/overlap_adjoint_20261205/`, `CC` = `OA/claude_c14_20261216/`.
`AR` = `CC/annealed_reduction.md`, `LB` = `CC/low_band_zero_sectors.md`, `FT` = `CC/fine_tags_one_variable.md`, `HM` = `CC/higher_moments/higher_moments.md`, `ZL` = `CC/zeta1_logmoment/zeta1_logmoment.md`, `LW` = `CC/local_wegner/local_wegner.md`, `LMC` = `CC/low_mode_coercivity.md`, `CO` = `CC/coarse_overlap_comparison.md`, `WH` = `CC/weighted_holonomy.md`, `ER` = `CC/errata_review_604.md`, `C3` = `CC/clause3_normalization.md`, `FG` = `CC/fine_gap_event/fine_gap_event.md` (all `@P`); `CQ` = `OA/overlap_chiral_quartet_mark_dec16.md@Mn`.
[N] numerical, [H] heuristic, unmarked = proved here or imported with citation. Files in `c14/W1/`: `guard.sh` (copy of `c14/Fa/guard.sh`), `free_pi.py`, `free_pi.out`.

## 0. Statement and inputs (read at the stated commit)

- `LB:24`: `n(ε) = V^{−1}E_0#{l: 0<v_l≤ε}`, `v_l` = squared singular value, once per quartet, `3V` quartets, `V = N⁴`.
- **(W_1)** (`AR:29-30` at `k=1`, vacuum; `HM:15`): `∃C_1 = C_1(β_*)`: `n(ε) ≤ C_1ε²`, `0<ε≤1/β`, along `B_T`. Equivalently `E_0k(t) ≤ 4C_1Vt⁴`, `0<t≤β^{−1/2}`, `k(t) = rankΠ_t = 4#{√v≤t}` (`LB:17`, `AR:135`).
- Status: hypothesis (`HM:130` (R5); `ZL:65`); heuristic [H-B1] `LB:50-55` (bulk `n = (3/2π²)ε²`, IR `n ≲ 64N²ε³`, `C_1(ℓ) ≳ ℓ^{12}`); "Wegner exponent 2" (`LB:50`) is part of the hypothesis, not proved.
- Consumers: `LB:42` (1.1) `E_0Y ≤ 2C_1/β`; `HM:73,77` Theorem M (shells `b_k ≤ β^{−1/2}`); `LW:57-64`, `ZL:44-47` (`E_0B_e ≤ 13.585[3+(R_1−L_1)+E_0Y]`); `AR:41-50`, `ER:17-19` (fine tags, `k=1` term).
- Imported identities: `FT:77` `L_1 = E_0Y+ζ_1`; `FT:121` `R_1−L_1 = E_0A` (`A = V^{−1}Σ_{Hi}w`); `FT:19` [I5] `R_1−L_1 = α_N+O(q²)`, `FT:18` `0<c≤α_N≤C`; `HM:31` (1.1) `R_1 = E_0[V^{−1}e_1(w)]+ζ_1`; `AR:79-80` Lemma 3.2 `V^{−1}E_0tr(D*D)^{−1} = 4[3+(R_1−L_1)+E_0Y]`; `FT:14` [I1] event `E`, failure `≤ e^{−Vσ}` also under the coefficient law `p_2dμ_β/P_2`; `LB:147-152` §3.2 `#{v≤u_0²} ≤ c_1Vu_0⁴` on `E`.

Notation. `Y_ε := V^{−1}Σ_{0<v_l≤ε}w_l`, `w = (1−v)/v`, `Y = Y_{1/β}`. Marked law: `t_l := (1−v_l)∏_{l'≠l}v_{l'}`, `Σ_lt_l = p_2`; `P^{(1)}(dU,l) := t_l(U)dμ_β(U)/P_2` (U-marginal = coefficient law of [I1]); `π(ε) := P^{(1)}(0<v_mark≤ε)`.

---

## 1. Exact reformulations

### 1.1 Pfaffian power (one factor `v` per quartet in `p_0`)
`w ≥ (1−ε)/ε` on `{v≤ε}` ⇒
`n(ε) ≤ ε(1−ε)^{−1}E_0Y_ε`.  (1.1)
Stieltjes (`LB:32-42` with `a=ε`): `E_0Y_ε ≤ n(ε)/ε + ∫_0^εn(v)v^{−2}dv`.  (1.2)
⇒ **(W_1) ⇔ (W_1′)**: `E_0Y_ε ≤ C'ε`, `0<ε≤1/β`; `C' = 2C_1`, resp. `C_1 = 2C'` (`ε≤1/2`).

### 1.2 Marked quartet
`h=0`: `t_l = p_0w_l`; `h≥1`: `t_l ≠ 0` only for `l` in the zero set (`FT:60`), `v_mark = 0`. Hence
`E_0Y_ε = V^{−1}Z_0^{−1}∫Σ_{0<v_l≤ε}t_ldμ_β = R_1π(ε)`  (1.3)
(`ε=1/β`: `S_N` of `FT:80`). With `R_1 = E_0A+E_0Y+ζ_1`:
`E_0Y(1−π(1/β)) = π(1/β)(E_0A+ζ_1)`,  `R_1 = (E_0A+ζ_1)/(1−π(1/β))`.  (1.4)
`E_0A ∈ [c/2, C_A]` (N large, [I5]) ⇒
- (W_1) ⇒ `π(ε) = E_0Y_ε/R_1 ≤ 2C_1ε/E_0A ≤ (4C_1/c)ε`;
- `π(ε) ≤ C_πε` (`0<ε≤1/β`, `β ≥ 4C_π`) and `sup_Nζ_1 < ∞` ⇒ by (1.1),(1.3),(1.4): `n(ε) ≤ ε(1−ε)^{−1}R_1C_πε ≤ 2C_π(C_A+supζ_1)·ε²/(1−C_π/β)`, i.e. (W_1).
**(W_1) ⇔ (W^{(1)}) modulo `sup_Nζ_1<∞`**: `(W^{(1)})`: `P^{(1)}(0<v_mark≤ε) ≤ C_πε`, `0<ε≤1/β`, uniformly along `B_T`.
(W^{(1)}) contains no partition-function ratio: one law, the marked quartet stripped of its own Pfaffian factor `v`; exponent `1` in `v` = 4D phase space `ρ(σ)dσ ∝ σ³dσ ∝ v dv` times `w ≍ 1/v` [free values §5].

### 1.3 Circularity with R_1
- [I5] bounds `R_1−L_1 = E_0A` only. `R_1 = E_0A+E_0Y+ζ_1`: `sup R_1 < ∞ ⇔ sup(E_0Y+ζ_1) < ∞`. "R_1 bounded by [I5]": false; any bound on `R_1` is a bound on `E_0Y+ζ_1`.
- (1.4) is satisfied by every `π∈[0,1)`: no self-consistent fixed point constrains `π`.
- Lemma 3.2 + Markov: `#{v≤ε} ≤ εΣ_{v≤ε}v^{−1} = εΣ_{v≤ε}(1+w)` ⇒ `n(ε) ≤ ε(n(ε)+E_0Y_ε)` = (1.1). The identity yields exactly the Pfaffian power, with `E_0Y_ε` as input.
- Mass route. `Z_x/Z_0 = Σ_jV^jR_jx^j`, `R_j ≥ 0` ⇒ `VR_1x ≤ Z_x/Z_0−1 ≤ e^{CV(x+√x/β+s)}−1` (`LB:19` [J9], `LB:145`). `Vs → ∞`: void. Without `s`: `V√x/β ≤ 1` forces `x ≤ β²/V²` ⇒ `R_1 ≤ (e^C−1)V/β²`. Derivative at `x=0` from bounds at `x>0` needs convexity of `log Z_x`; independent-quartet model `log Z = Σlog E(v+x(1−v))` is concave ⇒ no.
- Implications: (W_1) ⇒ `E_0Y ≤ 2C_1/β` ⇒ `R_1−ζ_1 ≤ C_A+2C_1/β`. Converse: `sup E_0Y<∞` ⇒ via (1.1) only `n(ε) ≤ 2εE_0Y` (exponent 1). (W_1) is strictly stronger than any `R_1` bound and independent of [I5].

---

## 2. Proved toward (W_1)

### 2.1 Count to u_0 (`LB:147-152`)
`n(ε) ≤ c_1u_0⁴ + 3e^{−Vσ}`, `0<ε≤u_0²` ⇒ (W_1) at the single point `ε = 1/β` with `C_1 = c_1(log β)² + o(1)`; no decay in `ε`. Combined with (1.1): `n(ε) ≤ min{c_1u_0⁴+3e^{−Vσ}, 2εR_1π(ε)}`.

### 2.2 Coercivity alone caps at `Vu_0²` (proved here)
Prop D (`LMC:101-103`), on `E_RM`, `t ≤ t_1`, `a ≥ a_* ≍ u_0`: `TrΠ_t(−Δ_U)Π_t ≤ λk + A_0`, `λ = 4t²+(4−2√2)a`, `A_0 = (4−2√2)24C_WCVσ/(aβ)`.
Ky Fan: `Σ_{i≤k}μ_i(−Δ_U) ≤ TrΠ_t(−Δ_U)Π_t` ⇒ `#{i≤k: μ_i>2λ} < k/2 + A_0/(2λ)` ⇒
`k(t) ≤ 2N_{−Δ_U}(2λ) + A_0/λ`.  (2.1)
Diamagnetic (`e^{s(T+T*)}` = path sum, `‖product of links‖ ≤ 1`, seam sign): `‖e^{sΔ_U}(x,y)‖ ≤ e^{sΔ_0}(x,y)` ⇒ `N_{−Δ_U}(μ) ≤ e·Tr e^{Δ_U/μ} ≤ 12e·Tr e^{Δ_0/μ} ≍ 12eVμ²/(16π²)` (`μ ≫ N^{−2}`).
(2.1) ⇒ `k(t) ≲ CV(t²+a)² ≥ CVa_*² ≍ CVu_0²` > proved `c_1Vu_0⁴`. Second-order defect (`LMC:158` (f2), open) would give `≍ Vu_0⁴` = §2.1. Coercivity enters (W_1) only through `S_1` in Theorem 1 (§2.3).

### 2.3 Theorem 1 chain in mean
`CO:116-117` Theorem 1 (every field) + `E_0`; `S_1 ≤ 8ℓ²TrΠ(−Δ_U)Π + 2Σhρ` (`LMC:165`), Prop D in mean (failure `12V·e^{−Vσ}`), `WH:132-133` (S-b)(M):
for `max(t_a,t_b') ≤ t ≤ min(β^{−1/2}, √(εδ)/(16ℓ))`, `ℓ ≤ ℓ_max` (`WH:148-150`):
`(1−ε/2)E_0k(t) ≤ E_0rankΠ_{τ_1}(D(Ū)) + (ε/2)Vt⁴ + E_0‖Z^♭Π_t‖²_HS/((1−δ)η²ℓ²t²) + O(Ve^{−Vσ})`, `τ_1 = ℓt[(1−δ)^{−1/2}+η]`.  (2.2)
Hence (W_1) on `[t_*², 1/β]`, `t_* = max(t_a,t_b')`, with `C_1 = (1−ε/2)^{−1}[C̄((1−δ)^{−1/2}+η)⁴ + ε/2 + C_Z/(1−δ)] + o(1)`, ⇐
- (Z_mean) `E_0‖Z^♭Π_t‖²_HS ≤ C_Zη²ℓ²t²·Vt⁴` (in-mean Lemma Z, `CO:172-174`);
- (H̄_mean) `E_0rankΠ_τ(D(Ū)) ≤ C̄(V/ℓ⁴)τ⁴`, `τ ≤ τ_1(β^{−1/2})`.
(H̄_mean) = (W_1) for `D(Ū)` on `(N/ℓ)⁴`, `β̄ = β/ℓ²`, `τ² ≲ 1/β̄`, under the image of `μ_0` (`p_0(U) ≠ p_0(Ū)`): same statement one scale up. Base cases:
- coarse [J7] (`CO:186-193`) needs `τ ≥ ū`; area-type `ū = ℓu_0` (`CO:196`) ⇒ `t ≥ u_0`;
- trivial `rankΠ_τ(D(Ū)) ≤ 12V/ℓ⁴ ≤ C̄(V/ℓ⁴)τ⁴` needs `τ ≳ 1`; `ℓt ≤ √(εδ)/16`, `ℓ ≤ ℓ_max ≍ (εδ)^{1/2}(β/log β)^{1/4}` (`LMC:170`) ⇒ `t ≳ (log β/β)^{1/4}` (> `u_0`);
- perimeter [H] `ū ≍ ℓ^{1/2}u_0` (`CO:199`): `t ≳ ℓ_*^{−1/2}u_0`, `ℓ_* ≍ β^{1/2640}(log β)^{1/3}` (`WH:157`).
No base case in `(0, β^{−1/2}]`.
Floor: `t_a = (16K)^{1/4}(εδ)^{−1/2}ℓβ^{−1/2−1/1760}` (`WH:148`; `K`: `LMC:171`): `t_a < β^{−1/2}` iff `β^{1/1760} > (16K)^{1/4}(εδ)^{−1/2}ℓ`; band reached `⊂ [cβ^{−1−1/880}, 1/β]`. Origin: additive `Vσ/β` (rectangle tails on `E_RM`, `LMC:16`) in `A_0` and in (S-b)(M) `288CK_mℓ⁴Vσ/β`. Below `t_a`: needs `E_0Σ_xW1_{W>a}ρ(x) = o(E_0k+Vt⁴)` ((DL_h)-type, `AR:32-35`) or in-mean Peierls (`AR:118-132`, open).

---

## 3. Weakest forms used by the consumers

### 3.1 Theorem M at exponent `s` (`HM:66-77`)
Split at `b_* := ω_Nu_0^{4/s}`, `ω_N → ∞`, `b_* → 0`. Shells `[b_*, u_0)`: `n_k ≤ c_1u_0⁴+3e^{−Vσ}` (§2.1), `Σ_k2/b_k ≤ 4/b_*`:
`contribution ≤ 48·3^{−1/s}‖f‖_1(c_1u_0⁴+3e^{−Vσ})^{1/s}/b_* ≤ 48·3^{−1/s}‖f‖_1c_1^{1/s}/ω_N + o(1) → 0`.
Shells `b_j = b_*2^{−j}`: `n_j ≤ C_1b_j⁴` ⇒ `≤ 24·3^{−1/s}‖f‖_1C_1^{1/s}b_*^{4/s−1}/(1−2^{1−4/s}) → 0`, `s<4`.
**Theorem M at `s∈[1,4)` needs (W_1) only on `0<ε≤ε_s := min{1/β, ω_N²(log β/β)^{4/s}}`.** Boundedness (not `→0`): `n(ε) ≤ Cε^γε_s^{s/2−γ}` on `(0,ε_s]`, any `γ>s/2` (sum `≤ 24·3^{−1/s}‖f‖_1C^{1/s}/(1−2^{1−2γ/s})`).
`s∈[1,2)`: `sup_Nβ^{s/2−1}E_0Y < ∞` suffices (`HM:82-84`) ⇔ (1.3) `sup_Nβ^{s/2−1}R_1π(1/β) < ∞`; exponent 1 of (1.1) is enough, `γ = 1 > s/2`.
`s∈[2,4)`: `γ > s/2 ≥ 1`; by (1.1),(1.3) sufficient `R_1π(ε) ≤ Cε^{γ−1}ε_s^{s/2−γ}` on `(0,ε_s]`, `γ−1>0`: a positive-power Wegner bound for the marked law; not reducible to `R_1`.

### 3.2 `E_0B_e` (`LW:57-64`, `ZL:44-52`)
First moment, `s=1`: `E_0B_e ≤ 24√2c'[3+E_0A+V^{−1}E_0Σ_{Lo}v^{−1/2}]`; sufficient: `E_0Y = O(u_0^{−4})` (`ZL:49-51`), or (W_1) on `(0, ω_N²u_0^8]` (3.1), or `sup E_0Y<∞`.

### 3.3 `(F̄_B,p)` chain (`HM:121-123,129`)
Uniformity (R4) forces `p_N−1 ≤ θ/β`, `t = θa_1^{(M)}/β`; middle factor needs `4a_2tn < s`: with any fixed `s∈(1,2)`, range `N^* ≤ n < sβ/(4a_2θa_1^{(M)})` (factor `s/4` of the `s→4` range). Sufficient: `sup_NE_0Y < ∞` (3.1). (W_1) with exponent 2 is used only to double the `N^*`-range (`s→4`).

### 3.4 Fine tags (`AR:39-50`, `ER:17-19`)
Degree-4 vacuum term: `E_0Y → 0`. (1.4), `E_0A ≍ 1`: **`E_0Y → 0 ⇔ π(1/β)(1+ζ_1) → 0`**. Rate `β^{−1}` needs (W_1′) at `ε=1/β`. Degrees `4j`, `j≥2`: `E_0ε_k → 0` needs `(W_k)` (`HM:54`), not (W_1).

---

## 4. Exact gap

(W_1) = (W^{(1)}) (+`supζ_1<∞`) splits by scale (`ε = t²`):

**(G-meso)** `a_0/N < t ≤ t_s := ε_s^{1/2}`: Weyl-law upper bound below the roughness scale, `E_0k(t) ≤ 4C_1Vt⁴`. [J7] (`LB:17`) has relative error `C·u_0/t`: window `t ≥ u_0` only. Reduction proved: (2.2) ⇒ (Z_mean) + (H̄_mean) on `[t_*, β^{−1/2}]`; (H̄_mean) is the coarse (W_1) for the image law, i.e. (H̄0)–(H̄2) (`CO:189-192`) at `ū ≪ ℓt` with `ℓt < ℓu_0`, in mean; (Z_mean) is Lemma Z (`CO:172-173`) in mean; both open, same ℓ-loop smallness (`CO:200`). Below `t_*` (`≥ cβ^{−1/2−1/1760}`): no route; missing input = in-mean decorrelation of low-mode density from rough plaquettes (removing the `Vσ/β` floor).

**(G-IR)** `t ≤ a_0/N`: microscopic quartet count `E_0#{0<v_l<a²/N²} ≤ C_1a⁴`, `0<a≤a_0` (`V=N⁴`). [H] Single-link spectral averaging moves a delocalized level by `O(|ψ(e)|²) = O(1/V)` (`LW:38`: env-measurable data carry no fibre information); the only global monotone directions are the mass (absent at `m=0`) and the flat toron angle `θ̄` (`FG:105-106`, shift `≤ 1/N`).
Relation to clause 3:
- `CQ:88-95` (7): `Pr_c{ker D≠0} + E_c#{0<v_l<a²/N²} ≤ 1−ε` at one fixed `a` ⇒ G1. (W_1)_IR is the `μ_0` analogue of the second list with power decay in `a`; the first list is `μ_0`-null (`h=0` a.s.).
- Transfer (proved): `C3:84-86` `p_c/p_0 = det(1+x_c²Y_c²)^{1/4} ≥ 1` on `det D≠0`, `p_0 = 0` on `det D = 0` ⇒ `p_0 ≤ p_c` ⇒ `μ_0(A) ≤ (Z_c/Z_0)μ_c(A)`. Hence **G0 (`sup Z_c/Z_0<∞`) ∧ `E_c#{0<v<a²/N²} ≤ Ca⁴` (`a≤a_0`) ⇒ (W_1)_IR, `C_1 = C·sup_NZ_c/Z_0`.** Converse unavailable (`dμ_c/dμ_0 = (p_c/p_0)Z_0/Z_c` unbounded on low modes; `μ_c(det D=0) > 0` allowed).
- (L1) (`FG:105`): `Pr_c{Nσ_min ≥ Nσ_min(D_flat(θ̄)) − ηa} ≥ 1−η_1`; with (L2) (`FG:106`): `Pr_c{Nσ_min<a} ≤ η_1 + C_νν(R^c_{(1+η)a}) + η_2` — additive floors `η_1, η_2`, no `a⁴` decay: (L1)+(L2) ⇏ (W_1)_IR; (W_1)_IR (under `μ_0`) ⇏ (L1) (under `μ_c`, comparison to the flat value). Common missing core: microscopic quartet Wegner count at scale `1/N` (power decay in `a` for (W_1); one `a` for clause 3).

---

## 5. Numerics

`free_pi.py` (free thermal half overlap, `v(p)` as `LB:181`, three quartets per momentum, `μ_0` = point mass; `guard.sh`, single thread, 4.4 s, peak RSS 224 MB):

| N | β | `sup n/ε²` | `sup E_0Y_ε/ε` | `sup π/ε` | `βπ(1/β)` | `3/(π²R_1)` | `N²v_min` |
|---|---|---|---|---|---|---|---|
| 48 | 20 | 0.9862 | 0.9852 | 2.5199 | 0.7740 | 0.7775 | 2.4665 |
| 64 | 20 | 0.9859 | 0.9853 | 2.5206 | 0.7600 | 0.7776 | 2.4669 |
| 64 | 40 | 0.9859 | 0.9853 | 2.5206 | 0.7819 | 0.7776 | 2.4669 |
| 96 | 40 | 0.9857 | 0.9854 | 2.5212 | 0.7500 | 0.7777 | 2.4672 |

`R_1 = α+Y = 0.391`. (1.1) holds with ratio `≤ 1.0000`; (1.2): `sup E_0Y_ε/ε ≤ 2 sup n/ε²`. Free `C_π = 2.52` (IR, first thermal mode `v_min = π²/(4N²)`), bulk `βπ(1/β) → 3/(π²R_1)`; consistent with `C_π ≤ 2C_1/R_1 = 5.04`.
