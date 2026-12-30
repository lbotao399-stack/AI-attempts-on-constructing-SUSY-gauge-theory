Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 3c9d6fc. Distinct (non-Anthropic) analytic review requested.

# One-link fibre ratio Φ_e: Wilson reduction, holomorphy, first-order path bound, fibre zero sets, numerics

Keys. `P` = `3c9d6fc` (PR #600 head). `OA` = `n1/research/overlap_adjoint_20261205/`, `CC` = `OA/claude_c14_20261216/`. `AR` = `CC/annealed_reduction.md`, `LB` = `CC/low_band_zero_sectors.md`, `GW` = `OA/gauge_weight.md`, `RWL` = `OA/rotated_wilson_locality_obstruction.md`, `TZ` = `OA/in_range_thermal_zero_modes.md`. All at `P`.
[H] = heuristic. [N] = numerical. Unmarked = proved here or imported with citation. Scripts and outputs in `c14/F/`: `consts_F.py/.out`, `fibre4d.py`, `line_ax0_L23.out`, `line_3334_ax0.out`, `grid_2224.out`, `grid_2224_noise.out`, `grid_m2.out`, `model_k.py/.out`.

## 0. Imported (read at `P`)

- (I1) `GW@P:22-31,43-45,63-77`: bump `f`, `w(U)=∫f(V)f(U^{-1}V)dV`, `W_β(U)=e^{(β/2)TrU}w(U)`; nonzero gauge density ⇒ `‖1−U_p‖<1/120` ∀p; `2−TrU=‖1−U‖²`.
- (I2) `GW@P:88-96`: on the closed support `H²≥½`, `‖H‖≤13`; `RWL@P:27`: `½≤H²≤49`. Only `H²≥½` is used: `g:=2^{-1/2}`, `|H|≥g`.
- (I3) `AR@P:13` (A3): `D=(1+chir·sign H)/2`, `H=chir·D_W(−1)`; `AR@P:69` (Lemma 3.1(i)): singular values of `D` are `√v_l`, multiplicity 4, `p_0=∏_lv_l=|det D|^{1/2}`; `AR@P:74`: `|(1−m)d+m|²=v+m²(1−v)≥v`.
- (I4) `AR@P:89-96` (§4.1): `π_e(dU_e)∝∏_{p∋e}W_β(U_p)dU_e`, support `F_e=∩_iB(S_i^{-1},1/120)` (geodesically convex); `Φ_e:=sup_{F_e}f_e/E_{π_e}f_e`, `f_e(U_e):=p_0(U_e,env)`; `(Φ_p) E_0Φ_e^p≤K_p ⇒ μ_0(A)≤K_p^{1/p}(E_0π_e(A))^{1−1/p}`; `p=∞` ⇒ Lemma F_mean; (4.2) `Φ_e≤exp(c_FE_{π_e}𝒢_e)`, `c_F(1)=690.04`, `𝒢_e=Σ_xρ_e(x)tr(D*D)^{-1}(x,x)`, `‖ρ_e‖_1≤1.53·10^{16}` (`AR@P:62-65`).
- (I5) `AR@P:98-102` (§4.2): (EM_p) expected false [H]; heuristic `|x|≲β^{-1/2}`.
- (I6) `LB@P:11` ([J2]): `ν∈4ℤ`, `n_±` even, accidental kernels not excluded; `LB@P:15` ([J5]), `TZ@P:5,11`: field `J5(α)`: direction-one links `exp(i(−1)^nασ_3)`, temporal links at `n=T−1` equal `iσ_1`, others `1`; the four constant spinors in the adjoint colour line of `σ_3` are exact zero modes of `D` (each covariant shift fixes them; seam: adjoint `−1` × spin `−1`). `LB@P:83`: on `3³×4`, `h=2` at `α=0,10^{-3},0.05,0.2`; `max‖1−U_p‖=2·10^{-3}` at `α=10^{-3}`.
- (I7) `LB@P:106-117` (§2.6, Lemma F, (2.1)); `AR@P:146-157` (Lemma 6.1, §6.2, `K_M`).
- (I8) `CC/check_low_band_zero_sectors.py@P:40-101`: 4D adjoint overlap kernel (Wilson `r=1`, mass `−1`, antiperiodic spin time), reused verbatim in `fibre4d.py`.

Notation. Fibre coordinates `U_e=exp(iz·σ)U_*`, `z∈ℝ³`; `‖1−exp(iz·σ)‖=2sin(|z|/2)`, `Ad(exp(iz·σ))` = rotation by `2|z|`, `‖Ad(e^{iz·σ})−1‖=2sin|z|`. `ε(U,U'):=‖Ad U−Ad U'‖`. `P_e` = orthogonal projection onto the `24` components at the two endpoints of `e`. `π^w_e(dU_e)∝∏_{p∋e}w(U_p)dU_e`, `Φ^w_e:=sup_{F_e}f_e/E_{π^w_e}f_e`. `R_F:=max_{U,U'∈F_e}d(U,U')` in `|z|`.

---

## 1. Wilson factor (Theorem 1, proved)

`p∋e`: six plaquettes (d=4). `U_p∈` admitted ⇒ `(β/2)TrU_p = β−(β/2)‖1−U_p‖² ∈ (β−β/28800, β]` (I1).
`Ω_e(U_e):=∏_{p∋e}e^{(β/2)TrU_p}` ⇒ `sup_{F_e}Ω_e/inf_{F_e}Ω_e ≤ e^{6β/28800}=e^{β/4800}`.
`E_{π_e}f=∫fΩ_e∏w/∫Ω_e∏w ∈ [e^{−β/4800},e^{β/4800}]·E_{π^w_e}f` ⇒

**`e^{−β/4800}Φ^w_e ≤ Φ_e ≤ e^{β/4800}Φ^w_e`**,  `Φ^w_e` independent of `β`.  (1.1)

`M` links: `≤6M` plaquettes ⇒ factor `e^{Mβ/4800}`.
On `B_T` (`AR@P:20`): `e^{β/4800}=N^{3/(4800π²)+o(1)}=N^{6.33·10^{−5}+o(1)}` (`consts_F.out`).
Consequence: `π_e` and `π^w_e` are equivalent within `e^{β/4800}`; the concentration scale `|z|≲β^{-1/2}` of (I5) is below the fibre radius only for `β≳4800`; for `β≤4800`, `π_e` = bump law up to a factor `e`. `β`-dependence of `Φ_e` is at most `e^{β/4800}` for every environment.
[N] `grid_2224.out`, `grid_2224_noise.out`, `grid_m2.out`: `|logΦ_e−logΦ^w_e| ≤ β/4800` for `β∈{8,…,10^6}`; observed span of `Σ_{p∋e}½TrU_p` over `F_e`: `≤2.01·10^{−4} < 6/28800=2.08·10^{−4}`.

---

## 2. Lipschitz, trace-norm and holomorphy (Proposition 2, proved)

Resolvent form of the sign: `|H|≥g` ⇒ `sign H=(1/π)PV∫_ℝ(H−it)^{-1}dt`, `‖(H−it)^{-1}‖≤(g²+t²)^{-1/2}`.
`ΔH:=H(U_e)−H(U'_e)` (one link): two blocks `−½(1−γ_μ)⊗ΔR`, `−½(1+γ_μ)⊗ΔR^T` at `(x,x+μ)`, `(x+μ,x)`, `x≠x+μ` (extents `≥2`); `ΔR=Ad U_e−Ad U'_e`:
`‖ΔH‖=ε`, `‖ΔR‖_1=2ε` (rank 2, `Ad U_eAd U'^{-1}_e` rotation), `‖½(1∓γ_μ)‖_1=2` ⇒ `‖ΔH‖_1=8ε`.
`sign H−sign H'=(1/π)∫(H−it)^{-1}(H'−H)(H'−it)^{-1}dt`, `∫dt/(g²+t²)=π/g`:

(a) `‖D(U)−D(U')‖ ≤ ε/(2g) = ε/√2`;  `‖D(U)−D(U')‖_1 ≤ ‖ΔH‖_1/(2g) = 4√2ε`.

Complex links `Z=exp(iζ·σ)U_e`, `U_e∈F_e`, `ζ∈ℂ³`; `Ad(Z)=e^{ad(iζ·σ)}Ad U_e`, `‖ad(iζ·σ)‖≤2|ζ|` ⇒ `ε_c:=‖Ad Z−Ad U_e‖≤e^{2|ζ|}−1`; `H(Z)` uses `Ad(Z)`, `Ad(Z)^T=Ad(Z)^{-1}` (holomorphic, `SO(3,ℂ)`), `‖H(Z)−H(U_e)‖=ε_c`.
`ε_c<g` ⇒ `‖(H(Z)−it)^{-1}‖≤((g²+t²)^{1/2}−ε_c)^{-1}` (Neumann; `H(U_e)` normal) ⇒ `sign H(Z):=(1/π)PV∫(H(Z)−it)^{-1}dt` holomorphic in `Z`, equal to the Hermitian sign at real points.

(b) `D(Z)`, `det D(Z)`, `Pf(CD(Z))` are holomorphic on `𝒯_e:={exp(iζ·σ)U_e: U_e∈F_e, |ζ|<ζ_0}`, **`ζ_0=½log(1+2^{-1/2})=0.2674`**; `CD(Z)` antisymmetric on `𝒯_e` (identity theorem: `F_e` totally real of full dimension in `𝒯_e`).
`R_F ≤ 2arcsin(1/120)=0.016667` (`U,U'∈F_e` ⇒ `‖U−U'‖<1/60`) ⇒ **`ζ_0/R_F ≥ 16.0`**.
Sign-series route (I2, `RWL@P:27`): `‖1−H(Z)²/49‖≤97/98+(28ε_c+4ε_c²)/49<1` ⇔ `ε_c<ε_*=0.017812` ⇒ radius `½log(1+ε_*)=0.008828` only (`consts_F.out`); the resolvent route supersedes it.
(c) `ε_c≤g/2`: `‖D(Z)−D(U_e)‖_1 ≤ (‖ΔH_Z‖_1/2π)∫dt/[(g²+t²)^{1/2}((g²+t²)^{1/2}−ε_c)] ≤ 12√2ε_c` for `ε_c≤g/2` (`‖ΔR_Z‖_1≤3ε_c`).

Global Bernstein index is not N-independent by this route: `log|Pf(CD(Z))|−log f(U_e)=½log|det(1+D(U_e)^{-1}δ_Z)| ≤ Σ_j log(1+s_j(δ_Z)/σ_{(j)}(U_e))` (`s_{2j−1},s_{2j}(AB)≤s_j(A)s_j(B)`; `|det(1+X)|≤∏(1+|λ_a(X)|)≤∏(1+s_a(X))`, Weyl majorant, as `AR@P:75`), `Σ_js_j(δ_Z)≤12√2ε_c`, `σ_{(j)}` = j-th smallest singular value of `D(U_e)`; with low-mode density `σ_{(j)}≍j^{1/4}/N` [H] the worst-case pairing gives `≍N^{4/5}`. Not used below.

---

## 3. First-order path bound (Theorem 3, proved)

Definition (first-order local Green function at `e`), `D(U)` invertible:
`𝒢_1(U):=(1/π)∫_ℝ‖P_e(H+it)^{-1}|D|^{-1}(H−it)^{-1}P_e‖dt`.
(a) `𝒢_1 ≤ tr(|D|^{-1}Q_e)`, `Q_e:=(1/π)∫(H−it)^{-1}P_e(H+it)^{-1}dt ≥ 0`, `trQ_e=tr(P_e|H|^{-1}) ≤ 24√2`; `𝒢_1 ≤ √2‖|D|^{-1}‖`.
(b) Geodesic `U_τ=exp(iτy·σ)U`, `τ∈[0,1]`, `D(U_τ)` invertible: **`|d log f_e(U_τ)/dτ| ≤ 4|y|𝒢_1(U_τ)`**.
(c) `U,U'∈F_e`, `U'=exp(iy·σ)U`: **`log f_e(U')−log f_e(U) ≤ 4∫_{[U,U']}𝒢_1 ds`**, `ds=|y|dτ` (value `+∞` allowed).
Proof. (a) `‖·‖≤tr`, cyclicity, `(1/π)∫(H²+t²)^{-1}dt=|H|^{-1}`, `|H|^{-1}≤√2`.
(b) `log f=½log|det D|` ⇒ `d log f=½Re tr(D^{-1}Ḋ)`; `Ḋ=½chir·Ṡ`, `Ṡ=−(1/π)∫(H−it)^{-1}Ḣ(H−it)^{-1}dt`;
`tr(D^{-1}Ḋ)=−(1/2π)∫tr[Ḣ·K_t]dt`, `K_t:=(H−it)^{-1}D^{-1}chir(H−it)^{-1}`, `Ḣ=P_eḢP_e` ⇒ `|tr(ḢK_t)|≤‖Ḣ‖_1‖P_eK_tP_e‖`.
`D` normal, `chir D chir=D*` ⇒ `chir|D|chir=|D|`; `D^{-1}=|D|^{-1/2}Ω|D|^{-1/2}`, `Ω` unitary ⇒ `D^{-1}chir=|D|^{-1/2}Ωchir|D|^{-1/2}`;
`‖P_eK_tP_e‖ ≤ ‖P_e(H−it)^{-1}|D|^{-1/2}‖·‖|D|^{-1/2}(H−it)^{-1}P_e‖ = (γ(−t)γ(t))^{1/2} ≤ ½(γ(t)+γ(−t))`, `γ(t):=‖P_e(H+it)^{-1}|D|^{-1}(H−it)^{-1}P_e‖` ⇒ `∫‖P_eK_tP_e‖dt ≤ π𝒢_1`.
`Ṙ=ad(iy·σ)R_τ`, `ad(iy·σ)=2(y×·)`: singular values `2|y|,2|y|,0` ⇒ `‖Ṙ‖_1=4|y|`; `‖Ḣ‖_1=2·2·4|y|=16|y|`.
`|d log f/dτ| ≤ ½·(1/2π)·16|y|·π𝒢_1 = 4|y|𝒢_1`. (c) integrate (b); `F_e` geodesically convex. ∎
Massive version: `D_m=D+m(1−D)` normal, `chir D_m chir=D_m^*`, `|D_m|≥|D|` (I3) ⇒ `𝒢_1^{(m)}≤𝒢_1`, `Ḋ_m=(1−m)Ḋ` ⇒ `|d log p_m/dτ| ≤ 4(1−m)|y|𝒢_1^{(m)}`. `M` links (`S`, product geodesic): `‖Ḣ‖_1≤16Σ_{i}|y_i|`, `P_e→P_S`.
Comparison with Lemma 3.1 (I4): `𝒢_e` weights `tr(D*D)^{-1}` (`|D|^{-2}`), constant `c_F=690`, `‖ρ_e‖_1≤1.5·10^{16}`; `𝒢_1` weights `|D|^{-1}`, constant `4`, support `P_e`.
[N] `line_ax0_L23.out` (J5(2·10^{−4}), link `((0,0,0,0),1)`, `z=se_1`): `max|d log f/ds|/(4𝒢_1)=0.412` (`L=2,3`); at `s=0.00833`: `4𝒢_1=946.3` (`2³×4`), `945.8` (`3³×4`); Carleman endpoint Green `tr(D*D)^{-1}` restricted to `P_e`: `7.37·10^6`, `2.49·10^7`, ratio `3.375=108/32=V_3/V_2`. `𝒢_1` is `V`-independent, the second-order quantity of (I4) scales with `V` (delocalized exact zero modes, coupling `∝1/V`).

### 3.1 Fibre ratio from the path bound (Theorem 4, proved)
`U_*∈argmax_{F_e}f_e` (`F_e` compact), `f_e(U_*)>0`; `U=exp(iz·σ)U_*`, `Z_F∋z` star-shaped about `0`; `𝒢̃_1(z):=𝒢_1(exp(iz·σ)U_*)`; `I(z):=|z|∫_0^1𝒢̃_1(sz)ds`.
Theorem 3(c): `f_e(U) ≥ f_e(U_*)e^{−4I(z)}` ⇒ `Φ_e ≤ [E_{π_e}e^{−4I}]^{-1} ≤ exp(4E_{π_e}I)` (Jensen); with (1.1): `Φ_e ≤ e^{β/4800}exp(4E_{π^w_e}I)`.
`π(dz)=p(z)d³z`, `u=sz`: `E_πI=∫d³u 𝒢̃_1(u)|u|∫_0^1s^{-4}p(u/s)ds`, `p(u/s)=0` for `s<|u|/R_F` ⇒ `∫_0^1s^{-4}p(u/s)ds ≤ p_max R_F³/(3|u|³)`:

**`log Φ_e ≤ β/4800 + (4/3)σ^w_F ∫_{Z_F}𝒢̃_1(u)|u|^{-2}d³u`**,  `σ^w_F:=R_F³·sup p^w`.  (3.1)

Same without the Wilson term with `σ_F=R_F³sup p` (`π_e`). Round fibre (six coincident staples), `R_F` replaced by the fibre radius `2arcsin(1/240)`: `R³sup p^w=54.0` [N, `model_k.out`]; with `R_F`= diameter: `≤432`. `σ^w_F` depends only on the staples; thin fibres (nearly inconsistent staples) have `σ^w_F→∞`.
Finiteness: `𝒢̃_1` bounded near `u=0`; near a fibre zero set `Z_0` of codimension `c` in `F_e` with `|∇log f|≍1/dist` [H], `∫𝒢̃_1|u|^{-2}<∞` iff `c≥2`. Codimension-1 zero sets (sign change of `Pf` across a surface) make (3.1) void.

---

## 4. Zero sets of f_e on the fibre

### 4.1 Vanishing order (Proposition 5, proved)
`dim ker D(U_0)=4k`, `U_0∈F_e`: Weyl `σ_{(j)}(D(U))≤σ_{(j)}(D(U_0))+‖D(U)−D(U_0)‖`, Prop 2(a), `‖D‖≤1`:
**`f_e(U) ≤ (ε(U,U_0)/√2)^{2k} = (√2 sin|z|)^{2k}`**, `U=exp(iz·σ)U_0`.
Hence (Markov) for every `r>0`: `E_{π_e}f_e ≤ (√2 sin r)^{2k}+π_e(|z|>r)sup_{F_e}f_e` ⇒ `Φ_e ≥ [(√2sin r)^{2k}/sup_{F_e}f_e + π_e(|z|>r)]^{-1}`.

### 4.2 J5 environments: zero curves in the fibre (Proposition 6, proved)

> Correction (`single_link_fibre/single_link_fibre.md`, Prop 6'): at `α = 0` the zero set of `f_e` on a spatial-link fibre contains the whole plane `z ⊥ e_1` (constant zero modes in colour `z/|z|`); codimension 1, transverse order 4 [N]; the right side of (3.1) and the (I_p) integrand are `+∞` there. The two-curve statement below is withdrawn at `α = 0`; at `α = 2·10^{−4}` the plane is near-zero and exact zeros remain only on the `e_3` axis [N].
`env` = J5(α) restricted off `e`, any link `e`, `U_e^0` its J5 value. For `t` with `exp(itσ_3)U_e^0∈F_e`: **`f_e(exp(itσ_3)U_e^0)=0`**.
Proof. `Ad(exp(itσ_3))` fixes `e_3`; `Ad(U_e^0)e_3=±e_3` with the J5 sign; every transport of the `σ_3` colour line unchanged ⇒ argument of `TZ@P:11` verbatim ⇒ four constant zero modes. ∎
`α=0`: same with `σ_2` (`Ad(iσ_1)e_2=−e_2`, other links `1`) ⇒ `f_e=0` on two curves through `U_e^0`.
Consequence: in admitted environments `{f_e=0}∩F_e` can have dimension 1 (codimension 2 in the 3-dim fibre), not the generic codimension 4 of (I5)(f2).
[N] (`line_3334_ax0.out`, `line_ax0_L23.out`, `fibre4d.py 2 4 2e-4 0 1 line {0,1,2} 9`): at `z=0`, `dim ker D=8` (`k=2`); along `σ_3`: `v_1≡0` (one quartet), `v_2∝s²`; along `σ_1`: `v_1=v_2∝s²`, `f∝s⁴` (`log f(2s)−log f(s)=2.773=4log2`), i.e. the bound of 4.1 is attained in order (`2k=4`); `v/s²=9.8·10^{−4}` (`2³×4`), `8.6·10^{−5}` (`3³×4`), ratio `11.4=(108/32)²`.

### 4.3 Φ_e at and near J5 (numerics)
[N] `fibre4d.py ... grid` (round fibre, `9³`-grid `h=0.00219`, 251 admitted nodes on `2³×4`; exact SU(2) bump convolution for `w`; Haar density included):

| environment (`2³×4`) | `v_min` on fibre | `logΦ^w_e` | `logΦ_e`, `β=4800` | `logΦ_e`, `β=10^6` |
|---|---|---|---|---|
| J5(0), J5(2·10^{−4}) | `0`–`4.2·10^{−8}` | 6.813 | 6.877 | 21.09 |
| J5(0) + noise `10^{−5}` | `1.0·10^{−11}`–`4.2·10^{−8}` | 6.821 | 6.885 | 16.67 |
| J5(0) + noise `10^{−4}` | `1.0·10^{−9}`–`4.6·10^{−8}` | 6.296 | 6.343 | 7.61 |
| J5(0) + noise `3·10^{−4}` | `9.1·10^{−9}`–`5.9·10^{−8}` | 3.620 | 3.626 | 3.72 |
| J5(0) + noise `10^{−3}` (85 nodes) | `9.7·10^{−8}`–`1.4·10^{−7}` | 0.602 | 0.602 | 0.60 |
| no seam + noise `3·10^{−4}` | `0.146` | `<10^{−4}` | `<10^{−4}` | `<10^{−4}` |

`5³`-grid (`h=0.00438`, 27 nodes) J5(2·10^{−4}): `logΦ^w_e=11.7861` on `2³×4` and on `3³×4` (identical to 4 digits; node `z=0` with `f=0` carries large weight, grid-dependent value) ⇒ `Φ_e` independent of `V` at fixed fibre structure (`f_{3³×4}/f_{2³×4}` constant on the fibre to this accuracy).
Reading: `Φ_e` is finite and continuous at the exact-zero environment J5 (zero set of codimension 2 in the fibre); `Φ_e` depends on the order of vanishing, not on the coupling strength (`∝1/V`) of the zero modes; noise lifting the zeros decreases `Φ_e` monotonically.

### 4.4 Multi-quartet model (numerics)
Model: `k` quartets vanishing transversally at the fibre centre, `f_k=|z|^{2k}` (isotropic) or `|z_1|^{2k}` (aligned), round fibre, `π^w∝w(|z|)^6(sin|z|/|z|)²d³z`, Wilson `e^{6βcos|z|}` (`model_k.out`):

| `k` | 1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 |
|---|---|---|---|---|---|---|---|---|---|
| `logΦ^w` iso | 3.36 | 6.21 | 11.0 | 18.5 | 29.7 | 45.5 | 67.0 | 96.0 | 134.9 |
| `logΦ^w` aligned | 4.46 | 7.82 | 13.2 | 21.4 | 33.2 | 49.7 | 71.9 | 101.5 | 141.2 |
| `logΦ` iso, `β=10^6` | 5.14 | 9.76 | 18.1 | 32.5 | 56.3 | 93.5 | 146.8 | 213.7 | 284.5 |

`logΦ^w_k ≈ 8.4√k` for large `k` (bump law: `E|z|^{2k}` dominated by `R_F−|z|≍k^{-1/2}R_F`); `k=2` iso `6.21` vs J5 `6.81`.
Upper side in the model: (3.1) with `𝒢̃_1≈Σ_{quartets}c/dist` gives `logΦ^w≲Cσ^w_Fk` [H].

---

## 5. Decisions

(D1) `β`: Theorem 1 — `Φ_e/Φ^w_e∈[e^{−β/4800},e^{β/4800}]`; no `β^c` growth beyond this; on `B_T` the factor is `N^{6.3·10^{−5}+o(1)}`.
(D2) Pointwise, N-independent: not proved. Theorem 4 reduces it to an N-independent bound on `σ^w_F∫_{Z_F}𝒢̃_1|u|^{-2}`; this is the first-order local Green function of the link integrated over the fibre, finite whenever the fibre zero set of `f_e` has codimension `≥2`.
Obstructions: (i) multi-quartet accumulation — in the model `logΦ^w≥8.4√k−O(1)`, unbounded in `k`; Prop 5 shows any `k`-fold kernel at a fibre point forces `f_e≤(√2sin|z|)^{2k}`; exact admitted examples: `k=2` (J5, Prop 6, `logΦ^w=6.8`, `V`-independent). Existence of admitted environments with `k(N)→∞` quartets vanishing at one fibre point: open (flat-connection mechanism gives `k≤3`: three colour lines × four constant spinors [H]). (ii) thin fibres: `σ^w_F→∞` as staples approach inconsistency (shape, `β`-independent, fermion-independent). (iii) codimension-1 zero sets of `Pf(CD)` on a fibre (sign change at `ν=0`): not excluded; (3.1) void there.
Counterexample to a pointwise bound `Φ_e≤C(β,M)`: holds in the `k`-quartet model; for the overlap it requires (i) with `k→∞` — not constructed.
(D3) `e^{Cr}`, `r∼log N`: from (3.1) [H] `logΦ_e≲β/4800+Cσ^w_FK_e`, `K_e:=#{l: √v_l≲(coupling of l to e)·R_F}`; `K_e=O(log N)` would give `Φ_e≤N^{C'}`; not established.
(D4) `L^p(μ_0)`: **`(Φ_p) ⇐ (I_p): E_0 exp[(4p/3)σ^w_F∫_{Z_F}𝒢̃_1(u)|u|^{-2}d³u] ≤ K'_p`**, with `K_p = e^{pβ/4800}K'_p`.
Compared with (EM_p) (I4/I5): a single transversal near-zero quartet gives `𝒢_1≍1/dist` (`V`-independent, [N] 3.0), fibre-integrable uniformly in the distance of `env` to the zero set; the divergence `∫|x|²e^{ca/|x|²}d^{3M}x=∞` of (I5)(f2) is absent in (I_p) [H for the profile]. Remaining content of (I_p): exponential tails of the local quartet count `K_e` and of `σ^w_F` under `μ_0`; not implied by (W2), (DL) (first moments).

---

## 6. Consequences

Lemma F_mean (`AR@P:91-96`): under (I_p), `μ_0(A) ≤ (e^{pβ/4800}K'_p)^{1/p}(E_0π_e(A))^{1−1/p}`; pointwise (`p=∞`) only under (D2) with a bound on `K_e` and `σ^w_F`.
`ζ_1^{loc}` (`AR@P:150-157`, `LB@P:106-117`): the factor `e^{c_F(M)𝒢_S(U')}` (second order, `V`-scaling for delocalized near-zero modes, [N] 3.0) can be replaced via Theorem 3 (massive form, `M` links) by `exp[4∫_{[U',U]}𝒢_1^{S,(m)}ds_1]`, `ds_1=Σ_i|y_i|dτ`, `𝒢_1^{S,(m)}≤min(𝒢_1^S,√2/m)`; at the endpoint `U` (`h=1`) the integrand is controlled only through `m`, and `m^2=[V(Y+A)(U')]^{-1}` (Lemma 6.1) makes `√2/m≍V^{1/2}`: the chain does not close without a lower bound `v_low(U_τ)≳dist(U_τ,U)²·c` along the segment (transversality of the zero quartet at `U`). `K_M` stays an exponential moment; status of `ζ_1^{loc}→0` unchanged.

Not done: 2D U(1) extension of `fiber_toy.py` (superseded by the 4D fibre); `3³×4` fine grids (cost `≈1.3 s` per node).
