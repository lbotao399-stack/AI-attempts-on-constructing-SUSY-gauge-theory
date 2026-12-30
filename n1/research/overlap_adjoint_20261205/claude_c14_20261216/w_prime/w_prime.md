Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 4425ff2. Distinct (non-Anthropic) analytic review requested.

# (W'_ℓ): exact second-difference form; unblocked second-order route; flat fields proved; exact obstruction for curved fields

Keys. `P` = `4425ff2` (PR #600 head, branch `work/305-claude-c14-regime-finetags`, read-only clone). `CC` = `n1/research/overlap_adjoint_20261205/claude_c14_20261216/`.
`WE` = `CC/w_ell/w_ell.md`, `RR` = `CC/residual_R1p/residual_R1p.md`, `SO` = `CC/second_order/second_order.md`, `DW` = `CC/defect_weyl/defect_weyl.md`, `LMC` = `CC/low_mode_coercivity.md` (all `@P`).
[N] numerical, [D] arithmetic, [C] conditional on a stated input; unmarked = proved here or imported. Files `c14/WP/`: `wp.py` (lines 2–64 = `CC/w_ell/wl.py@P:2-64` verbatim), `run.sh`, `ana.py`, `wpcls.py` (fixed point verbatim from `CC/w_ell/wcls.py@P:5-11`), `guard_v2.sh`; outputs `w_*.out`, `ana.out`, `wpcls.out`.

## 0. Imported

- (I1) `WE@P:17`: `P^∓_μ = ½(1∓γ_μ)`, `B_μ = P^-_μT_μ + P^+_μT_μ^*`, `inc_μ = 1 − B_μ`, `𝒟² = TrΠ(−Δ)Π`, `M = Π^*DΠ`, `‖M‖ ≤ t`. `WE@P:26-28`: `B_μ` unitary, `D_W = Σ_μ(1−B_μ)`, `D_W^{(ℓ)} = Σ_μ(1−B_μ^ℓ)`, `inc_μ^*inc_μ = 2 − T_μ − T_μ^* = 2lap_μ`, `Σ_μ‖inc_μΠ‖² = 𝒟²`. `WE@P:32-35` (1.2): `S² − 1 = Σ_{μ≠ν}inc_μ^*inc_ν`, `‖(S−1)Π‖_HS ≤ ‖(S²−1)Π‖_HS`.
- (I2) `WE@P:12` `‖Q‖ = 1`. `WE@P:41-46` Theorem D, `E_5 = Q(D_W^{(ℓ)} − ℓD_W)Π`; `WE@P:103-104` (W_ℓ) ⟺ (W'_ℓ); `WE@P:107-109` (§4.2); `WE@P:122` free `sup‖E_5‖²/(kτ⁴) = 1.476`.
- (I3) `RR@P:118-121` classes (H1), (H0), (Λ), (C); `RR@P:122` sufficient form; `RR@P:119` `C^{H0}_max = 1.8·10^{18}, 1.2·10^{21}, 7.0·10^{24}`.
- (I4) `SO@P:29-30` (1.1): `−Δ − 4D^*D = V(S−1) + (S−1)V^*`, `V = χsgnH = 2D − 1` unitary. `LMC@P:24` (F1): `[Π,D] = [Π,D^*] = [Π,χ] = 0`, `D` normal. `DW@P:25` `H_0 = VS`.
- (I5) `LMC@P:21`: `−Δ = Σ_μ(1−T_μ)^*(1−T_μ)`. `LMC@P:83-86` (Prop C): `S² = 1 + P + R`, `P = Σ_{i<j}(1−T_i)^*lap_j(1−T_i) ≥ 0`. `LMC@P:89`: `B_ij := [1−T_i, lap_j] = ½([T_i,T_j] + [T_i,T_j^*])`, `[T_i,T_j^{(*)}] = (1−Ω)T_iT_j^{(*)}`.
- (I6) `LMC@P:71-79` (Prop B): fields of (J10) (`LMC@P:19`), `c = 2sin(2π/N²)`, unit `ψ ∈ ker D` ⇒ `⟨ψ,−Δψ⟩ ≥ c(1−√(2c))`; `dim ker D ≥ 8`.

Notation. `∇_μ := 1 − T_μ` (scalar), `Π = Π_t`, `k = rankΠ`, `τ = ℓt`, `ρ(y) = trΠ(y,y)`. `C_ℓ := ℓ(ℓ−1)/2`. `f_ℓ(z) := 1 − z^ℓ − ℓ(1−z)`, `K_μ := Σ_{i=0}^{ℓ−2}(ℓ−1−i)B_μ^i`.
`Λ_2 := Σ_μ‖2lap_μΠ‖²_HS`, `σ := ‖(S−1)Π‖_HS`, `B_{μν} := [∇_μ, lap_ν]`, `X_B := 2Σ_{μ≠ν}|Tr(∇_μΠ)^*B_{μν}Π|`.
`c_p := ‖1 − R(U_p)‖`, `wf_{μν}(y) := Σ_{p∋y, p∥(μν)}c_p²`, `wf := Σ_{μ<ν}wf_{μν}` (= `wf` of `CC/w_ell/wl.py@P:82` in `d = 2`).

---

## 1. Exact second-difference form

### 1.1 Algebra
`1 − z^ℓ = (1−z)Σ_{j=0}^{ℓ−1}z^j` ⇒ `f_ℓ(z) = (1−z)Σ_{j=0}^{ℓ−1}(z^j − 1)`, `z^j − 1 = −(1−z)Σ_{i=0}^{j−1}z^i` ⇒
`f_ℓ(z) = −(1−z)²Σ_{j=1}^{ℓ−1}Σ_{i=0}^{j−1}z^i = −(1−z)²Σ_{i=0}^{ℓ−2}(ℓ−1−i)z^i`,  `Σ_{i=0}^{ℓ−2}(ℓ−1−i) = C_ℓ`.
**`D_W^{(ℓ)} − ℓD_W = Σ_μf_ℓ(B_μ) = −Σ_μK_μinc_μ²`,  `E_5 = −Σ_μQK_μinc_μ²Π`.**   (1.1)
`|z| = 1` ⇒ **`|f_ℓ(z)| ≤ C_ℓ|1−z|²`**.

### 1.2 Lemma N (normality)
`B_μ` unitary ⇒ `inc_μ` normal ⇒ `(inc_μ^*)²inc_μ² = (inc_μ^*inc_μ)² = (2lap_μ)²` (I1) ⇒
**`‖inc_μ²ψ‖ = ‖2lap_μψ‖`**, `2lap_μ = ∇_μ^*∇_μ` spin-scalar.
Functional calculus of `B_μ`: `|f_ℓ|²(B_μ) ≤ C_ℓ²|1−·|⁴(B_μ) = C_ℓ²(2lap_μ)²` ⇒ **`‖f_ℓ(B_μ)ψ‖ ≤ C_ℓ‖2lap_μψ‖`**.

### 1.3 Theorem U (unblocked bound; every field, every `ℓ`, `t`)
`‖Q‖ = 1`, Cauchy–Schwarz over `μ`:
**`‖E_5‖²_HS ≤ ‖(D_W^{(ℓ)} − ℓD_W)Π‖²_HS ≤ dC_ℓ²Λ_2`.**   (1.2)
[N] (179 rows) `‖E_5‖²/(dC_ℓ²Λ_2) ∈ [1.3·10^{-4}, 0.687]`, `‖(D_W^{(ℓ)}−ℓD_W)Π‖²/(dC_ℓ²Λ_2) ≤ 0.716`; residual of (1.1) `≤ 4.2·10^{-16}`, of Lemma N `≤ 1.6·10^{-15}`.

---

## 2. `Λ_2` through the eigen-equation (every field)

### 2.1 Lemma Δ
(I4): `−ΔΠ = 4D^*DΠ + V(S−1)Π + (S−1)V^*Π`;
`D^*DΠ = ΠM^*M` ⇒ `‖4D^*DΠ‖_HS ≤ 4t²√k`; `‖V(S−1)Π‖_HS = σ`; `V^*Π = Π(2M^*−1)`, `2M^*−1` unitary on `ranΠ` (`2D−1` unitary, `[Π,D] = 0`) ⇒ `‖(S−1)V^*Π‖_HS ≤ σ` ⇒
**`‖ΔΠ‖_HS ≤ 4t²√k + 2σ`**,  `σ = ‖V(S−1)Π‖_HS = ‖(D_W − 2D)Π‖_HS` (`D_W − 2D = VS − V`, I4).   (2.1)

### 2.2 Lemma Bo (lattice Bochner identity, covariant, exact)
`2lap_μ = ∇_μ^*∇_μ`; `μ ≠ ν`:
`Tr Π(2lap_μ)(2lap_ν)Π = Tr(∇_μΠ)^*∇_μ(2lap_ν)Π = Tr(∇_μΠ)^*(2lap_ν)∇_μΠ + Tr(∇_μΠ)^*[∇_μ,2lap_ν]Π = ‖∇_ν∇_μΠ‖²_HS + 2Tr(∇_μΠ)^*B_{μν}Π` ⇒
**`‖ΔΠ‖²_HS = Λ_2 + Σ_{μ≠ν}‖∇_ν∇_μΠ‖²_HS + 2ReΣ_{μ≠ν}Tr(∇_μΠ)^*B_{μν}Π`.**   (2.2)
[N] residual `≤ 1.2·10^{-14}`.

### 2.3 Lemma Bc (curvature term)
(I5): `(B_{μν}ψ)(x) = ½(1−Ω_+(x))(T_μT_νψ)(x) + ½(1−Ω_−(x))(T_μT_ν^*ψ)(x)`, `‖1−Ω_+(x)‖ = c_{p(x)}`, `p(x)` = plaquette `(x; μ,ν)`, `‖1−Ω_−(x)‖ = c_{p(x−ν̂)}`;
`|(T_μT_νψ)(x)| = |ψ(x+μ̂+ν̂)|`, `|(T_μT_ν^*ψ)(x)| = |ψ(x+μ̂−ν̂)|`; `(a+b)²/4 ≤ (a²+b²)/2`; pairs (plaquette, corner) distinct (`x+μ̂+ν̂` = corner `+μ̂+ν̂` of `p(x)`, `x+μ̂−ν̂` = corner `+μ̂` of `p(x−ν̂)`) ⇒
**`‖B_{μν}Π‖²_HS ≤ ½Σ_ywf_{μν}(y)ρ(y)`**;
Cauchy–Schwarz, `Σ_{μ≠ν}‖∇_μΠ‖² = (d−1)𝒟²`, `Σ_{μ≠ν}½wf_{μν} = wf` ⇒
**`X_B ≤ 2(d−1)^{1/2}𝒟(Σ_ywfρ)^{1/2}`.**   (2.3)
[N] `‖B_{μν}Π‖²/(½Σwfρ) ≤ 0.379`, `X_B/`(2.3) `≤ 0.587`.

### 2.4 Proposition Λ
(2.1)–(2.3), `Σ_{μ≠ν}‖∇_ν∇_μΠ‖² ≥ 0`, every `θ > 0`:
**`Λ_2 ≤ (4t²√k + 2σ)² + X_B ≤ 16(1+θ)t⁴k + 4(1+θ^{-1})σ² + 2(d−1)^{1/2}𝒟(Σwfρ)^{1/2}`.**   (2.4)
(1.2), (2.4):
**`‖E_5‖²_HS ≤ 4d(1+θ)(1−ℓ^{-1})²τ⁴k + dC_ℓ²[4(1+θ^{-1})σ² + 2(d−1)^{1/2}𝒟(Σwfρ)^{1/2}]`.**   (2.5)
[N] `Λ_2/[(4t²√k+2σ)²+X_B] ≤ 0.579`, `‖ΔΠ‖²/(4t²√k+2σ)² ≤ 0.608`; residual of (I4) on `Π` `≤ 1.4·10^{-14}`.

---

## 3. Theorem F (flat fields: (W'_ℓ) proved)

`U` flat (`R(U_p) = 1` all `p`; scalar seam flat) ⇒ `[T_μ,T_ν] = [T_μ,T_ν^*] = 0` ⇒ `lap_μ`, `diff_μ` commuting, spin-scalar.
`H_0 = a + G`, `a := −1 + Σlap_μ`, `G := Σγ_μdiff_μ`, `G^* = −G`, `[a,G] = 0`, `G² = Σ_μdiff_μ²` ({γ_μ,γ_ν} = 2δ, diffs commute) ⇒
`S² = X² = a² − Σ_μdiff_μ²` spin-scalar, `H_0` normal; `lap_μ² − 2lap_μ − diff_μ² = 0` ⇒ `S² − 1 = Σ_{μ≠ν}lap_μlap_ν ≥ 0` ⇒ `S ≥ 1`, `[S,χ] = 0`, `V = H_0S^{-1}`, `[S,V] = [S,V^*] = 0`.
(I4) ⇒ **`−Δ = 4D^*D − 2(S−1)(1−2D^*D)`**, all terms commuting; `Π = 1_{D^*D≤t²}`, `t² ≤ ½` ⇒ `0 ≤ Π(−Δ)Π ≤ 4D^*DΠ ≤ 4t²Π`, `[Π,Δ] = 0` ⇒ `ΠΔ²Π ≤ 16t⁴Π`.
`2lap_μ ≥ 0` commuting ⇒ `Σ_μ(2lap_μ)² ≤ (Σ_μ2lap_μ)² = Δ²` ⇒ `Λ_2 ≤ 16t⁴k`; (1.2) ⇒
**`‖Q(D_W^{(ℓ)} − ℓD_W)Π_t‖²_HS ≤ 4d(1−ℓ^{-1})²τ⁴k`** (`t ≤ 2^{-1/2}`, every `ℓ`, every flat field incl. pure gauge and torons): **(W'_ℓ) with `C'_0 = 4d(1−ℓ^{-1})² (= 16(1−ℓ^{-1})²`, `d = 4)`, no weights.**
[N] free rows (`N = 21, 30, 35`, `ℓ = 3,5,7`): `Λ_2/(16t⁴k) ≤ 0.579`, `‖E_5‖²/(4d(1−ℓ^{-1})²τ⁴k) ≤ 0.280`.
[D] (`wpcls.out`) `k`-term margin `(τ²/16)/(C'_0τ⁴) = 6.7·10^5, 1.2·10^7, 1.4·10^8` at `log β = 69.50, 79.00, 90.25`.

---

## 4. The hinted absorption does not close

### 4.1 First-order factorisation
(I1): `σ ≤ ‖(S²−1)Π‖ ≤ Σ_{μ≠ν}‖inc_μ^*inc_νΠ‖`. Free plane wave `p`: `inc_ν(p)^*inc_ν(p) = q_ν²`, `q_ν := 2sin(p_ν/2)` ⇒ `‖inc_μ^*inc_νψ‖ = |q_μ||q_ν|`, `‖Δψ‖ = Σq_μ²`;
`q_μ ≡ q` ⇒ `Σ_{μ≠ν}‖inc_μ^*inc_νψ‖ = (d−1)‖Δψ‖` ⇒ in (2.1) `‖ΔΠ‖ ≤ 4t²√k + 2(d−1)‖ΔΠ‖`: coefficient `2(d−1) ≥ 2 > 1`, vacuous.
[N] `Σ_{μ≠ν}‖inc_μ^*inc_νΠ‖/‖ΔΠ‖ ≤ 0.826` (free), `≤ 4.15` (curved).

### 4.2 Cancelled form
(I5) `S² − 1 = P + R`: free `‖(S²−1)Π‖/‖ΔΠ‖ ≤ 1.3·10^{-2}` [N] (`P` fourth order). Bounded-operator estimates of `P`:
`‖P_{ij}ψ‖ ≤ ‖∇_i^*‖‖lap_j∇_iψ‖ ≤ 2‖∇_ilap_jψ‖ + 2‖B_{ij}ψ‖ ≤ 2‖2lap_jψ‖ + 2‖B_{ij}ψ‖`, or `P_{ij}² ≤ ‖P_{ij}‖P_{ij}`, `⟨ψ,P_{ij}ψ⟩ = ½‖∇_j∇_iψ‖²` ⇒ `‖P_{ij}ψ‖ ≤ 2‖∇_j∇_iψ‖`;
both second order with coefficient `≥ 2` per pair; inserted in (2.1), (2.2): `‖ΔΠ‖ ≤ 4t²√k + 4‖ΔΠ‖ + …`: vacuous. `P ∼ p⁴` against `‖P‖ = O(1)`: two orders lost in every such step.
⇒ remaining analytic input (fourth-order statement on the overlap low modes):
**(Σ4) `σ² = ‖(D_W − 2D)Π_t‖²_HS ≤ c_4t⁴k + Σ_yc_σ(y)ρ(y)`.**
[N] free `σ²/(t⁴k) ≤ 2.4·10^{-4}`; curved rows `σ² ≤ 0.091Σwfρ` (no `t⁴` term needed); `‖RΠ‖²/σ² ≤ 17.6`.
Exact equivalent: low modes are Wilson eigenvectors to second order, `D_WΠ = 2ΠM + O_{HS}(t²√k) +` weights.

---

## 5. Weight classes of the unblocked route

### 5.1 [C] (W'_ℓ) from (Σ4)
(2.5), (Σ4), `c_σ = b_σwf`:
**`‖E_5‖² ≤ 4d(1−ℓ^{-1})²[(1+θ) + (1+θ^{-1})c_4/4]τ⁴k + dC_ℓ²[4(1+θ^{-1})b_σΣwfρ + 2(d−1)^{1/2}𝒟(Σwfρ)^{1/2}]`.**
`k`-term: admissible (§3 margins). Weight terms:
- `dC_ℓ²b_σΣwfρ`: class (H0) with coefficient `∝ ℓ⁴`; [D] (`wpcls.out`, `d = 4`, `b = 0.348` [N]-proxy) margin `C^{H0}_max/(dC_ℓ²b) = 6.7·10^{-26}, 8.2·10^{-29}, 1.1·10^{-32}`: **not admissible**. Same weight with an extra `t²` (class (H1), coefficient `dC_ℓ²b/ℓ²`): margin `1.0·10^5, 1.7·10^6, 1.8·10^7`.
- `dC_ℓ²𝒟(Σwfρ)^{1/2}`: first order in the chord (`𝒟 ≍ t√k`, (F2) `WE@P:76`): `≍ ℓ²τ·ℓ·`chord per mode; no class of `RR@P:118-121` contains it.

### 5.2 Lower bound: the `ℓ⁴`·chord² weight is forced in `Λ_2`
`‖2lap_μψ‖ ≥ ⟨ψ,2lap_μψ⟩` (unit `ψ`) ⇒ `Λ_2 ≥ Σ_iΣ_μ⟨ψ_i,2lap_μψ_i⟩² ≥ d^{-1}Σ_i⟨ψ_i,−Δψ_i⟩²` (`{ψ_i}` orthonormal basis of `ranΠ`);
(I6), `0 < t <` smallest nonzero singular value of `D` (`Π_t = 1_{ker D}`):
**`Λ_2 ≥ d^{-1}c²(1−√(2c))²·dim ker D`**, independent of `t` ⇒ any `Λ_2 ≤ Ct⁴k + Σc(y)ρ(y)` needs `t`-free chord² weights; via (1.2) coefficient `dC_ℓ² ∝ ℓ⁴`.
[N] 2D U(1) flux, zero modes (`k = 2`): `Λ_2/(kc²) = 1.499`, `‖ΔΠ‖²/(kc²) = 0.998` (`N = 30, 35`).
Coherent flux: coarse plaquette chord `W̄ = 2sin(ℓ²·2π/N²) = ℓ²c(1 + O(ℓ⁴c²))` ⇒ `C_ℓ²c² ≤ ¼W̄²(1+O(ℓ⁴c²))`: class (C). Incoherent curvature: no such identification.

### 5.3 [N] loss of the unblocked route (`ana.out`; `a_5 = 1.476` free sup of `‖E_5‖²/(kτ⁴)`)

| field | `ℓ` | `Λ_2 ≤ 9.27t⁴k + bΣwfρ`: `b` | `σ²/Σwfρ` | `2C_ℓ²bΣwf/(ℓΣwfρ+ΣW̄²ρ̄)` | `‖E_5‖²/(a_5τ⁴k+ℓΣwfρ+ΣW̄²ρ̄)` | `dC_ℓ²Λ_2/‖E_5‖²` |
|---|---|---|---|---|---|---|
| perim `0.2` | 3 / 5 / 7 | `0.125 / 0.123 / 0.126` | `≤ 0.029` | `0.57 / 3.4 / 14.1` | `0.19 / 0.26 / 0.04` | `76 / 421 / 1192` |
| intra_rand `1.0` | 3 / 5 / 7 | `0.261 / 0.263 / 0.263` | `≤ 0.091` | `1.6 / 10.5 / 33.1` | `0.025 / 0.026 / 0.016` | `381 / 2313 / 7547` |
| area `0.3` | 3 / 5 / 7 | `0.138 / 0.145 / 0.145` | `≤ 0.038` | `0.40 / 2.6 / 9.3` | `0.08 / 0.08 / 0.08` | `18 / 66 / 182` |
| smooth `0.3` | 3 / 5 / 7 | `0.258 / 0.348 / 0.239` | `≤ 0.062` | `0.14 / 0.46 / 0.29` | `0.22 / 0.34 / 0.31` | `2.6 / 4.3 / 4.6` |
| flux `2` | 3 / 5 / 7 | `0 / 0.221 / 0.300` | `≤ 0.062` | `0 / 0.30 / 0.48` | `0.30 / 0.47 / 0.33` | `2.0 / 3.0 / 3.1` |

Loss exponent `ℓ = 3 → 7` of `dC_ℓ²Λ_2/‖E_5‖²`: perim `3.24`, intra_rand `3.52`, area `2.71`; smooth `0.67`, flux `0.53`.
⇒ `Λ_2` (second-order smoothness) holds with `t⁴k` + `O(1)`·chord² weights ([N], `b ≤ 0.35`, `ℓ`-independent); (W'_ℓ) holds with (H0)-`ℓ` + (C) weights ([N], last-but-one column `≤ 0.47`); the step (1.2) (`‖Q‖ ≤ 1`) loses `≈ ℓ^{3.2–3.5}` on incoherent curvature, `O(1)` on coherent curvature.

### 5.4 Exact remaining obstruction
(W'_ℓ) for curved fields needs, beyond (Σ4), the block average acting on the curvature part of `inc_μ²Π`: in (1.1) `E_5 = −Σ_μQK_μinc_μ²Π`, `K_μ` = triangular `ℓ`-run average of total weight `C_ℓ`; required: `‖QK_μ(inc_μ²Π)_{curv}‖² ≲ ℓΣwfρ + ΣW̄²ρ̄` against the unblocked `C_ℓ²‖(inc_μ²Π)_{curv}‖² ≍ ℓ⁴Σwfρ`. Same structure as `WE@P:109` (`Π = Π_s + Π_B`), now localised in the second difference.

---

## 6. Window

(W'_ℓ) proved for flat fields only (§3); curved fields: [C] on (Σ4) and the unblocked weights inadmissible (§5.1) ⇒ `RR@P:131-134` / `WE@P:151` window unchanged and conditional; no constant of `ab_r1p.py` (`t_λ`, `t_def`, `t_{S1}`, `DEFC`) changes: not rerun.

---

## 7. Runs (`guard_v2.sh`: `python3 -I -B`, one thread, kill at 700 MB RSS / 115 s wall; one process at a time)

| command | output | wall | peak RSS |
|---|---|---|---|
| `run.sh`: `wp.py 30 3,5 seed {free 0, perim .06/.2, area .3, smooth .3, flux 2, intra_rand 1.0 (period 3, 5)} 1 0.3,…,0.7`; `wp.py 35 5,7 {free, perim .2, area .3, smooth .3, flux 2, intra_rand 1.0 (period 5, 7)} 1 0.3,…,0.7`; `wp.py 21 3,7 {free, perim .2, area .3, intra_rand 1.0 (period 7)} 1 0.5,…,0.8` | `w_*.out` (179 rows) | ≤ 10 s each | ≤ 531 MB |
| `ana.py`, `wpcls.py` | `ana.out`, `wpcls.out` | ≤ 1 s | — |

Fields: `CC/w_ell/wl.py@P:17-42` generator (seeds as `CC/w_ell/run1.sh@P`), 2D U(1), half overlap, Wilson `ρ = 1`, antiperiodic time. Largest array `2450²` complex (96 MB).
