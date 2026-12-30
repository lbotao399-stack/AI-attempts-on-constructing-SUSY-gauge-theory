Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head a768a66. Distinct (non-Anthropic) analytic review requested.

# Lemma G on components containing reducible fields: all flux matrices with Pf(m)=0 (pull-back of a 2D unwinding), twisted-abelian fields, index of U(1)-reducible fields, near-abelian retraction and its limit

Keys. `P` = `a768a66beec9ab0fff96452a8972d5c1d8a46080` (PR #600 head, read-only clone). `CC` = `n1/research/overlap_adjoint_20261205/claude_c14_20261216/`, `LGC` = `CC/lemma_G_components/lemma_G_components.md`, `BL` = `CC/bernstein_locality/bernstein_locality.md`.
[N] numerical, [H] heuristic; unmarked = proved here. Scripts/outputs in `c14/LG2/`: `lg2.py`, `run.sh`, `replay.sh`, `*.out`, `*.time` (all runs `≤ 87 s`, peak `≤ 0.35 GB`, one thread, one process); six runs replayed byte-identical apart from `[t=…]` (`replay/`).

## 0. Imported (read at P)

- (I1) `LGC@P:26-29`: `ρ=2arcsin(1/480)`, `O={φ(U_p)<4arcsin(1/480) ∀p}`, `supp μ_β=Ō`. `LGC@P:19`: `φ(U)∈[0,π]`, chord `‖1−U‖=2sin(φ/2)`, `d` bi-invariant, `𝒢={det H≠0}⊃Ω`, `𝒢_1`. `BL@P:10`: admitted `‖1−U_p‖<1/120`.
- (I2) `LGC@P:32-34`: `ν=−½Tr sign H` locally constant on `𝒢`. `LGC@P:42` (1.1): Lemma G `⇔ p_0≢0` on every component of `Ω∩{ν=0}` meeting `O`. `LGC@P:45-48` (1.2): Lemma G holds on every component `C` with `C∩𝒢_1≠∅`; sufficient: a path in `𝒢` from a point of `C` to a flat field.
- (I3) `LGC@P:55`: flat fields `ℱ` connected, `1∈ℱ⊂Ω_1`.
- (I4) `LGC@P:67-80`: Theorem 2.3 hypothesis (U(1)-reducible, `F_p` principal values, periods `m_{μν}`) and Step 1 (cube constraint `dF=0` from `max|F|<π/3`; `F^{[m]}_{μν}=2πm_{μν}/(N_μN_ν)`, `|F^{[m]}_{μν}|≤max|F|`; abelian path `dθ_t≡(2−t)F+(t−1)F^{[m]}` to any U(1) field with constant curvature `F^{[m]}`). `LGC@P:82-91`: single-plane comb. `LGC@P:118-119`: open cases.
- (I5) `LGC@P:150-155`: non-flat flow-stable critical points in `Ω∩{ν=0}` [N].
- (I6) `BL@P:97-99`: Prop R flux family. `BL@P:105-115`: `ind D_{2D}^{(±2)}=∓2n` [N].

## 1. Which set the path must stay in

`(I2)`: a path in `𝒢` suffices; `𝒢` is not controlled outside `Ω` (`H²>(2/5)1` only on `Ω`, `LGC@P:10`).
`Ω={φ(U_p)<2arcsin(1/200) ∀p}⊂𝒢` ⇒ sufficient: path in `Ω`; start point any `U∈C` (`C` open, `C∩O≠∅`).
All paths below: `max_pφ(U_p(t)) ≤ max_pφ(U_p(0))` ⇒ `U(0)∈O ⇒` path `⊂O⊂Ω`; `U(0)∈Ω ⇒` path `⊂Ω`. Exception §5.1 (bound `φ_0+4δ`).

## 2. Discretization bound (non-abelian Stokes)

`A`: continuous, piecewise `C¹` `su(2)`-valued 1-form on `ℝ²`; `W(y'←y)` along segments: `dW/dλ=−A(ẏ)W`, `W(0)=1`. `|iθn̂·σ|:=|θ|` (`n̂` unit) ⇒ `d(1,e^Z)=|Z|` for `|Z|≤π`, `|Ad(g)Z|=|Z|`.
Parallelogram `R=p+[0,1]a+[0,1]b`, `F_{12}=∂_1A_2−∂_2A_1+[A_1,A_2]`.
**(S) `φ(hol(∂R)) ≤ ∫_R|F_{12}|d²y`.**
Proof. Lasso `γ_τ`: `p→p+τb→p+τb+a→p+a→p` (edges straight), `h(τ):=W(γ_τ)`, `h(0)=1`, `h(1)=hol(∂R)^{±1}`;
first variation: `h'(τ)h(τ)^{−1}=−∫_0^1Ad(W_{τ,σ})F(a,b)(p+σa+τb)dσ` (`W_{τ,σ}` transport to `p` along `γ_τ`; a.e. `τ`, `h` absolutely continuous)
⇒ `φ(h(1))=d(1,h(1))≤∫_0^1|h'h^{−1}|dτ≤∫_0^1∫_0^1|F_{12}||a×b|dσdτ=∫_R|F_{12}|`. ∎

Lattice discretization: map `x↦ŷ(x)∈ℝ²`, links `U_μ(x)=W(ŷ(x)←ŷ(x+μ̂))` (up to bundle identifications, §3.2) ⇒ `U_p` conjugate to `hol` of the image quadrilateral; affine `ŷ` ⇒ image = parallelogram ⇒ (S) applies; Bianchi/cube relations hold automatically (genuine connection).

## 3. U(1)-reducible fields with Pf(m)=0

### 3.1 Integer factorization
`Pf(m):=m_{12}m_{34}−m_{13}m_{24}+m_{14}m_{23}`, `det m=Pf(m)²` ⇒ `Pf(m)=0 ⇔ rank m≤2`.
`rank m=2`: row space `R⊂ℚ⁴`, `L:=R∩ℤ⁴` saturated, basis `p,q` (extends to a `ℤ`-basis of `ℤ⁴`) ⇒ `m=λp∧q`, `λ∈ℚ`; `p∧q` primitive in `Λ²ℤ⁴`, `m` integral ⇒ `λ∈ℤ`.
⇒ **`Pf(m)=0 ⇔ m=u∧v`, `u,v∈ℤ⁴`** (`m_{μν}=u_μv_ν−u_νv_μ`; `rank 0`: `u=v=0`).

### 3.2 2D family on `ℝ²/ℤ²` and its pull-back
`X:=iσ_3`, `Y_β:=i(cosβ σ_3+sinβ σ_1)`, `β∈[0,π]`, `R_s:=e^{πsX}`;
`g_β(s):=e^{πsX}e^{πsY_β}`: `g_β(0)=1`, `g_β(s+1)=(−1)(−1)g_β(s)=g_β(s)`;
`Λ_β(s):=g_β∂_sg_β^{−1}=−π(X+R_sY_βR_s^{−1})`, `|Λ_β(s)|=π|e_3+Rot_{e_3}(2πs)n_β|=2πcos(β/2)` (`∠(e_3,n_β)=β`).
Connection: `A^β(s,n+τ):=g_β(s)^n·(τΛ_β(s)ds)`, `τ∈[0,1)`, `n∈ℤ`, `h·A:=hAh^{−1}+hdh^{−1}`.
Continuity at `t=n+1`: `g^n·(Λds)=g^nΛg^{−n}+g^n∂_sg^{−n}=g^{n+1}∂_sg^{−(n+1)}=g^{n+1}·0` ✓.
Deck: `A^β(s+1,t)=A^β(s,t)`, `A^β(s,t+1)=g_β(s)·A^β(s,t)`; sections `ψ(s,t+1)=g_β(s)ψ(s,t)`, `ψ(s+1,t)=ψ(s,t)`.
Curvature (strip `n`): `F=−Ad(g^n)Λ_β ds∧dt` ⇒ **`|F_{12}|≡2πcos(β/2)`**.
`β=0`: `Y_0=X`, `A^0=−2πtX ds` (abelian, flux 1). `β=π`: `Y_π=−X`, `g≡1`, `A^π≡0`.
Transport in strip `0`, segment `(s_0,τ_0)+λ(δs,δt)`: `W=R_{s_0+δs}ZR_{s_0}^{−1}`, `Z'=πδs[(τ_0+λδt−1)X+(τ_0+λδt)Y_β]Z`, `Z(0)=1` (closed form `δt=0`; Magnus-4 otherwise [N, `K` vs `2K` difference `≤3.5·10^{−12}`]); strip `n`: conjugate by `g_β^n` at the endpoints.

Pull-back. `m=u∧v`, `A_μ:=(u_μ/N_μ,v_μ/N_μ)`, `ŷ(x):=Σ_μx_μA_μ` (`0≤x_μ<N_μ`), `ŷ(x)+A_μ=ŷ(x+μ̂)+δ_{x_μ,N_μ−1}(u_μ,v_μ)`;
**`U^β_μ(x):=W^β(ŷ(x)←ŷ(x)+A_μ)·g_β(ŷ_s(x+μ̂))^{v_μδ_{x_μ,N_μ−1}}`**.
`U^β_p` = conjugate of `hol(∂(ŷ(x)+[0,1]A_μ+[0,1]A_ν))`, `|A_μ×A_ν|=|m_{μν}|/(N_μN_ν)` ⇒ by (S):
**`φ(U^β_p) ≤ 2πcos(β/2)|m_{μν}|/(N_μN_ν) = cos(β/2)|F^{[m]}_{μν}|`, every plaquette in every plane `(μ,ν)`.**
`m_{μν}=0`: `A_μ∥A_ν` ⇒ loop on one line ⇒ `U^β_p=1`.
`β=0`: all factors in `U(1)_X`; `U^0_p=exp(−2πX∮_{∂R}t ds)=exp(2πX A_μ×A_ν)=e^{iσ_3F^{[m]}_{μν}}` (principal, `|·|<π`; `∂R` oriented by `(A_μ,A_ν)`, [N] periods `+m`) ⇒ periods `m`.
`β=π`: `U^π≡1`. `β↦U^β` continuous (transports continuous in `A^β`).

### 3.3 Theorem M
Hypothesis: `U∈Ω`, U(1)-reducible (`LGC@P:67`), periods `m`, `Pf(m)=0`.
Claim: path `U(t)`, `t∈[0,3]`, `U(0)=U`, `U(3)=1`, `max_pφ(U_p(t))≤max_pφ(U_p)` ∀t.
Step 0 (`[0,1]`): gauge path to `e^{iθσ_3}` (`LGC@P:70`).
Step 1 (`[1,2]`): `LGC@P:72-80` with `θ^{[m]}` replaced by `θ^{pb}` (`U^0_l=e^{iθ^{pb}_lσ_3}`; `dθ^{pb}≡F^{[m]}` by §3.2): `F−F^{[m]}=da`, `θ−θ^{pb}−a` flat, `dθ_t≡(2−t)F+(t−1)F^{[m]}` ⇒ `φ≤max|F|`; `θ_2=θ^{pb}`.
Step 2 (`[2,3]`): `U(2+β/π):=U^β` ⇒ `φ(U_p)≤cos(β/2)|F^{[m]}_{μν}|≤|mean_{Π_{μν}}F|≤max|F|`. ∎
Single-plane case (`u=m e_1`, `v=e_2`) re-proves `LGC@P:66-91` with a different Step 2.

[N] `pb_*.out` (non-admitted analogues; admitted `28³×T`):

| lattice | `u`, `v` | `m` (12,13,14,23,24,34) | `max_{p,β}[φ(U^β_p)−cos(β/2)|F^{[m]}|]` | index, `min|H|` along `β∈{0,π/8,…,π}` |
|---|---|---|---|---|
| `4³×2` | `(1,0,0,0)`, `(0,1,1,0)` | `(1,1,0,0,0,0)` | `≤2.3·10^{−16}` | `0`; `1.0000, 1.0190, 1.0000` (`β=0,π/2,π`) |
| `4³×2` | `(1,0,1,0)`, `(0,1,1,0)` | `(1,1,0,−1,0,0)` | `≤1.4·10^{−15}` | `0`; `≥1.0000` (9 points) |
| `4⁴` | `(1,0,1,0)`, `(0,1,1,1)` | `(1,1,1,−1,0,1)` | `≤5.7·10^{−16}` | `0`; `0.488→1.000` (9 points) |
| `28³×T` | `(1,0,1,0)`, `(0,1,1,0)` | `(1,1,0,−1,0,0)` | `≤7.8·10^{−16}` | not computed |

`28³×T` (`x_4`-independent, `U_4=1`, numbers `T`-independent): max chord `0.008014246` (`β=0`, `<1/120`, admitted) `→7.859628·10^{−3}, 7.401929·10^{−3}, 6.659297·10^{−3}, 5.660996·10^{−3}, 4.446032·10^{−3}, 3.061438·10^{−3}, 1.560352·10^{−3}, 7.8·10^{−16}` (`β=π/8,…,π`) ⇒ path `⊂O`. `β=0`: off-diagonal parts `0`, periods `m` exactly (all four rows). Planes `(1,3)` (slanted `A_3`) strictly below the bound: `β=π/2`, `4³×2`: `0.25155 < 0.27768`.

### 3.4 Plane-by-plane comb fails (answer to the cube question)
Field: plane-(1,2) comb `C` (`LGC@P:82-88`, curve `q_r`) times abelian plane-(1,3) part: `U_1=C_1(x_1,x_2)e^{iθ^{(13)}_1(x_3)σ_3}`, `U_2=C_2`, `U_3=e^{iθ^{(13)}_3(x_1)σ_3}1{x_3=N_3−1}`, `U_4=1`.
`x_3=N_3−1`, plane `(1,3)`: `U_p=C_1ae^{−iθ^{(13)}_1(0)σ_3}C_1^{−1}b`, `a=e^{i(θ^{(13)}_1(N_3−1)+θ^{(13)}_3(x_1+1))σ_3}`, `b=e^{−iθ^{(13)}_3(x_1)σ_3}`, `θ^{(13)}_3(x_1)=2πm_{13}x_1/N_1=O(1)`, `[C_1,σ_3]≠0` for `r<π/2` ⇒ `φ(U_p)=O(1)`; plane `(1,2)`: `e^{iθσ_3}` between `C`-factors breaks the comb cancellation.
[N] `nv_*.out`, `m_{12}=m_{13}=1`, `r=π/4`: max `φ` per plane `(12,13,23)`: `4³×2`: `2.43, 1.61, 1.05`; `6³×2`: `1.77, 0.99, 1.41` (initial `0.39`, `0.17`). §3.2 avoids this: one 2D connection, all planes from (S).

## 4. Index of U(1)-reducible fields

(a) `U∈Ω` U(1)-reducible, `Pf(m)=0` ⇒ `U∈Ω_1` (Theorem M) ⇒ **`ν(U)=0`**.
(b) Admitted U(1)-reducible fields with periods `m` exist ⇔ **`2π|m_{μν}|<4arcsin(1/480)N_μN_ν` ∀μ<ν** (⇒: `|F^{[m]}|≤max|F|`; ⇐: `U^0` of §3.2 when `Pf=0`, `θ^{[m]}=Σ_{μ<ν}θ^{[m_{μν}]}_{(μν)}` in general, `LGC@P:77`, curvature constant `F^{[m]}`).
(c) `ν` depends on `m` only (Step 1 path inside `Ω` between any two U(1)-fields with equal `m`).
(d) [N] `ab_4444_*.out` (`4⁴`, `θ^{[m]}`, non-admitted, `|F|=π/8`):

| `m` (12,13,14,23,24,34) | `Pf` | `ν` | `min|H|` |
|---|---|---|---|
| `(1,0,0,0,0,1)`, also generic `U(1)` holonomies | 1 | `−8`, `−8` | `0.2736`, `0.2654` |
| `(1,0,0,0,0,−1)` | −1 | `+8` | `0.2736` |
| `(0,1,0,0,1,0)` | −1 | `+8` | `0.2736` |
| `(0,0,1,1,0,0)` | 1 | `−8` | `0.2736` |
| `(2,0,0,0,0,1)` | 2 | `−16` | `0.0527` |
| `(1,1,1,1,1,1)` | 1 | `−8` | `0.0190` |
| `(1,1,0,0,1,1)` | 0 | `0` | `0.4581` |
| `(0,1,0,0,0,0)`, generic holonomies | 0 | `0` | `0.7206` |

(e) [H] `ν=−8Pf(m)` for all admitted U(1)-reducible fields: adjoint `=` charge `0⊕(+2)⊕(−2)`, continuum `ind(L^{q})=q²·½∫c_1(L)²=q²Pf(m)` ⇒ `|ν|=(4+4)|Pf(m)|`; sign from (d). Not proved on the lattice here (Lüscher, Nucl. Phys. B538 (1999) 515, abelian index theorem: hypotheses for this kernel at this bound not checked; not used).
⇒ under (e): admitted U(1)-reducible with `ν=0` ⇔ `Pf(m)=0`. Unconditional: `Pf(m)=0 ⇒ ν=0`; `Pf(m)≠0 ∧ ν=0` not excluded (open; absent in (d)).

## 5. Statement for Lemma G (target 2)

**Theorem G_red.** `C` component of `Ω∩{ν=0}`. If `C` contains a U(1)-reducible field with `Pf(m)=0`, or an `N(T)`-valued field with nonzero `ℤ_2`-class (§6), then `C⊂Ω_1⊂𝒢_1` and Lemma G holds on `C`.
Proof: Theorem M / Prop T ⇒ path in `Ω` to `1` resp. to `ℱ`, `(I3)` ⇒ `C∩𝒢_1≠∅` ⇒ (1.2). ∎
Under §4(e): "U(1)-reducible with `Pf(m)=0`" = "U(1)-reducible with `ν=0`".

## 6. Twisted-abelian fields (`N(T)`, `T=U(1)_X`, `j:=iσ_1`)

`N(T)=T⊔jT`, `φ(jt)=π/2` ⇒ `U_p∈T` on `Ω`. Field `V_l=j^{ε_l}E(θ_l)`, `E(θ)=e^{iθσ_3}`, `E(θ)j=jE(−θ)`.
`dε=0` mod 2 ⇒ `ε=dη+Σ_μc_μ1_{slice_μ}` (`H¹(T⁴;ℤ_2)=ℤ_2⁴`); gauge `j^{η(x)}` ⇒ `ε=Σc_μ1_{x_μ=N_μ−1}`, `c∈ℤ_2⁴`. `c=0`: U(1)-reducible.
Plaquette (`σ_l:=(−1)^{ε_l}`, `a=σ_{(x,μ)}`, `b=σ_{(x,ν)}`; `ε_μ(x+ν̂)=ε_μ(x)`, `ε_ν(x+μ̂)=ε_ν(x)` ⇒ `j`-part `[j^{ε_μ},j^{ε_ν}]=1`):
`U_p=E((d_wθ)_p)`, `(d_wθ)_p=aθ_μ(x)+abθ_ν(x+μ̂)−abθ_μ(x+ν̂)−bθ_ν(x)` (cellular coboundary with local coefficients `ℝ_w`, `w=c`).
**Prop T.** `U∈Ω`, gauge-equivalent to `N(T)`-valued with `c≠0` ⇒ path to a flat field with `φ(U_p(t))=t|F_p|≤|F_p|`; `U∈Ω_1`, `ν(U)=0`.
Proof. `F:=`principal `d_wθ`, `F=d_wθ−2πk`; `d_w²=0` ⇒ `d_wF∈2πℤ`, `|(d_wF)_K|≤6max|F|<2π` ⇒ `d_wF=0`.
`H²(T⁴;ℝ_w)=0` (`c≠0`): basis `f_1` with `w(f_1)=1`, `f_{2,3,4}∈ker w` ⇒ `T⁴=S¹_w×T³`, Künneth over `ℝ`: `H^*(S¹;ℝ_w)=0` (`H⁰`=invariants of `−1`, `H¹=ℝ/2ℝ`) ⇒ `H^*(T⁴;ℝ_w)=0`.
⇒ `F=d_wa`, `ψ:=θ−a`: `d_wψ=2πk` ⇒ `j^εE(ψ)` flat; `θ_t:=ψ+ta` ⇒ `d_wθ_t=2πk+tF` ⇒ `U_p(t)=E(tF_p)`; `t:1→0`; flat `∈ℱ⊂Ω_1` (I3). ∎
No flux, no `Pf` condition for `c≠0`. Ad-reducible fields (adjoint holonomy in `O(2)=Ad N(T)`) = `N(T)`-valued after gauge (tree gauge: links = holonomies).
[N] `tw_4442_*.out` (`4³×2`, `θ=d_wχ+0.05·`gaussian, `χ` uniform): `dim H²_w=6` (`c=0`), `0` (`c=e_3,e_4,e_1+e_2`); `d_wd_w=0`; `F=d_wa` residual `≤1.1·10^{−15}`; `φ(U_p(t))=t max|F|` to `10^{−15}`; `ν=0`, `min|H|≥0.94` at `t=1,0.75,0.5,0.25,0`.

## 7. Components without reducible fields (target 3)

### 7.1 Near-abelian retraction
`Δ(U):=min_g max_l dist((g·U)_l,T)`, `dist(V,T):=min_{s∈T}d(V,s)`, `φ_0:=max_pφ(U_p)`.
**Prop A.** `U∈Ω`, `φ_0+4Δ(U)<2arcsin(1/200)` ⇒ path in `Ω` to a U(1)-reducible `U'`, `ν(U')=ν(U)`; if moreover `Pf(m(U'))=0` (⇐ `ν(U)=0` under §4(e)) ⇒ `U∈Ω_1`.
Proof. gauge with `max_l dist(U_l,T)=Δ`; `π_T(U_l)` nearest point (`Δ<π/2`); `U_l(t):=π_T(U_l)exp((1−t)log(π_T(U_l)^{−1}U_l))` ⇒ `d(U_l(t),U_l)≤tΔ`;
`d(abc^{−1}e^{−1},a'b'c'^{−1}e'^{−1})≤d(a,a')+d(b,b')+d(c,c')+d(e,e')` ⇒ `φ(U_p(t))≤φ_0+4tΔ`; `U(1)∈T^{links}`. ∎
Slack on `O`: `(2arcsin(1/200)−φ_0)/4 ∈ (4.17·10^{−4}, 2.50·10^{−3}]`.

### 7.2 Gauge-invariant lower bound on `Δ`
`h=(cosφ, sinφ n̂)∈S³`: `cos dist(h,T)=|proj_{span(1,iσ_3)}h|` ⇒ `sin dist(h,T)=sinφ sinα`, `α:=∠(ℝn̂,ℝe_3)`.
`dist(ab,T)≤dist(a,T)+dist(b,T)` (`a=t_ae_a`: `ab=t_at_b(t_b^{−1}e_at_b)e_b`) ⇒ loop `ℓ`: `dist(h_ℓ,T)≤|ℓ|Δ`.
Two loops at one base point, `ω̃:=∠(ℝn̂_1,ℝn̂_2)` (gauge invariant): `α_1+α_2≥ω̃` ⇒
**`Δ(U) ≥ min_{i=1,2} arcsin(sinφ_i sin(ω̃/2))/|ℓ_i|`.**
[N] `lb_28281.out`: `U^{π/2}` on `28³×T` (§3.2, `m=(1,1,0,−1,0,0)`, `φ_0=5.661·10^{−3}`, in `O`, in `Ω_1` by Theorem M); loops `0→(0,x_2)→` around direction 1 `→0`, `|ℓ|=2x_2+28`, `φ(x_2)` up to `0.9202`; pair `x_2=4,19`: `φ=0.4117,0.7827`, `ω̃=0.9633` ⇒ **`Δ≥5.04·10^{−3}` > slack `1.08·10^{−3}`** (and `>2.50·10^{−3}`, the slack bound on all of `O`).
⇒ Prop A does not reach all of `Ω_1∩O`; abelianization by a link-local retraction is not a route to the general case; Theorem M uses a nonlocal deformation (holonomy axes rotate coherently over the whole torus).

### 7.3 Other routes, status
- Gradient flow: non-flat flow-stable critical sets in `Ω∩{ν=0}` (I5); maximum principle for `max φ(U_p)` open (`LGC@P:148`).
- Maximal abelian gauge projection `U_l↦π_T(U_l)`: plaquette change `≤Σ_{l∈∂p}dist(U_l,T)≤4Δ` (§7.1), uncontrolled once `Δ>` slack (§7.2); cube constraint `dF=0` of the projected U(1) field guaranteed only for `6(φ_0+4Δ)<2π` (else abelian monopoles allowed, no period matrix).
- Continuum reformulation [H]: (S) gives `Θ: A↦U` with `φ(U_p)≤‖F_A‖_∞` (lattice units); any path of connections on the trivial `SU(2)` bundle over `ℝ⁴/⊕N_μℤ` with `‖F‖_∞<2arcsin(1/200)` ending at a flat connection maps into `Ω_1`. Missing: (i) every `U∈Ω` equals `Θ(A)` with `‖F_A‖_∞≤κφ_0`, `κφ_0<2arcsin(1/200)` (interpolation with explicit `κ`; not proved here); (ii) connectivity of `{A: ‖F_A‖_∞<ε, c_2=0}`/gauge for `εN²≫1` (not proved here, no reference used).

### 7.4 Precise remaining gap
Proved: Lemma G on every component of `Ω∩{ν=0}` containing a field of `𝓡_0:={`U(1)-reducible, `Pf(m)=0} ∪ {N(T)`-valued, `c≠0} ∪ {Δ(U)<(2arcsin(1/200)−φ_0(U))/4`, retraction endpoint with `Pf=0}`; with §4(e): `𝓡_0⊇{`Ad-reducible fields with `ν=0}`.
Open: **(G_rest)** every component `C` of `Ω∩{ν=0}` with `C∩O≠∅` meets `𝒢_1` (sufficient: meets `𝓡_0`). Equivalent obstruction: a component `C⊂Ω∖Ω_1` with `ν=0`, `C∩O≠∅` would consist of Ad-irreducible fields with `Δ(U)≥(2arcsin(1/200)−φ_0(U))/4` throughout `C`; neither existence nor non-existence is proved here; first-order criterion (L1) (`LGC@P:135`) remains the alternative.
