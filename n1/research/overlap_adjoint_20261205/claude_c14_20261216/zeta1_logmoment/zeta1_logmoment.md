Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head f1d67f7. Distinct (non-Anthropic) analytic review requested.

# Log-moment Lemma F_mean (local_wegner §2.3–2.4) against ζ_1^loc

Keys. `P` = `f1d67f7bac24e7cb12970431a7dada1afd649c42` (PR #600 head). `Mn` = `f2759e34cc432ce4a0492dd0ae0aea8f9ba7b993` (main). `OA` = `n1/research/overlap_adjoint_20261205/`, `CC` = `OA/claude_c14_20261216/`.
`LW` = `CC/local_wegner/local_wegner.md`, `AR` = `CC/annealed_reduction.md`, `FT` = `CC/fine_tags_one_variable.md`, `ER` = `CC/errata_review_604.md`, `FM` = `CC/fibre_moment.md`, `SLF` = `CC/single_link_fibre/single_link_fibre.md`, `BL` = `CC/bernstein_locality/bernstein_locality.md`, `LB` = `CC/low_band_zero_sectors.md`, `LIC` = `OA/local_index_change_probability.md`, `FS` = `OA/overlap_fine_susceptibility_dec14.md` (all at `P`); `FR6` = `OA/review_claude_c14_20261216/fine_review.md@Mn`.
Script `consts_Z1.py`, output `consts_Z1.out` (this directory; < 1 s).

## 0. Imported (read at the stated commit)

- `LW@P:44-47` (Lemma L'), `:50-54` (proof), `:57-64` (Cor. 2.3), `:67-70` (Cor. 2.4).
- `BL@P:25-46` (Lemma L, steps (i)–(vii)); `SLF@P:13,29-31,35,56-70,72-78,80,158,160-165`; `FM@P:19,25-31,45-51,62-63,84,138,149`.
- `AR@P:29-30` (W2), `:78-80` (Lemma 3.2), `:89-96` (§4.1), `:90` (ν constant on `F_e`), `:132` (plaquette deficit `<1/28800`), `:145-149` (Lemma 6.1), `:151-159` (§6.2, `K_M`).
- `FT@P:17-19` ([I3], [I4], [I5]), `:21`, `:36-44`, `:77`, `:164-178`; `FS@P:74-82` ([I5] source, OpenAI Codex proof).
- `LB@P:87-88` (Lemma G), `:106-122` (§2.6), `:135` (Lemma D), `:145-152` (§3.1–3.2); `ER@P:7,16-19`; `FR6@Mn:56-83,98-121,123-145`.
- `LIC@P:5` (`R`, `E_R`, fillable), `:17-23` ((2)), `:25-36` ((3)), `:50-52` (shape count `4N⁴C^M`).

---

## 1. Corollary 2.3–2.4: line check

### 1.1 Lemma L' (`LW@P:44-54`)
`Z=(1+iτθ̂·σ)U*`, `|τ|=κ_0ρ_θ≤κ_0tan R_F=x` ⇒ `‖AdZ−AdU*‖≤2x/(1−x)=ε_*` (`SLF@P:30`).
`U=e^{iy·σ}U*`, `‖1−e^{iy·σ}‖=2sin(|y|/2)<1/60` ⇒ `|y|<R_F`; `‖AdU−AdU*‖=2sin|y|≤2sin R_F` (`FM@P:19`).
`‖H(Z)−H(U)‖=‖AdZ−AdU‖≤ε'=ε_*+2sin R_F=0.255580<g=0.70711` (`FM@P:47`; `consts_Z1.out`).
`rankΔ'≤2·rank½(1∓γ_μ)·rankΔR≤2·2·3=12`; `H(U)²≥½`; `D(U)` normal, invertible (`f_e(U)>0`).
`sup_{s≥g}ε's/(s−ε')=ε'g/(g−ε')=c'=0.40025`.
`|g_θ(τ)|/m≤|F(Z)|/|F(U)|` (`m=f_e(U*)≥f_e(U)=|F(U)|`) ⇒ `B_e≤sup_Z log|F(Z)/F(U)|`.
`S=∅`: `½Σ_jlog(1+s_j(Y))≤½‖Y‖_1≤½·(r_Δc'/2π)∫½(γ(t)+γ(−t))dt=(r_Δ/4)c'𝒢_1(U)≤3c'𝒢'(U)`.
`sign H(Z)=(1/π)PV∫(H(Z)−it)^{−1}dt` is base-independent once both resolvent bounds hold; no holomorphy at base `U` needed.
**Lemma L' correct.**

### 1.2 Translation-averaging identity
`P_e` = 24 components (2 sites × 4 spin × 3 colour). Each site is an endpoint of exactly two `μ`-links ⇒ `Σ_xP_{e_μ(x)}=2·1` (`N_μ≥3`).
`Σ_xQ_{e_μ(x)}=(1/π)∫(H−it)^{−1}·2·(H+it)^{−1}dt=(2/π)∫(H²+t²)^{−1}dt=2|H|^{−1}`.
`tr(|D|^{−1}Q_e)` gauge invariant, invariant under site-diagonal `Σ` (`P_e`, `|D|` conjugated consistently) ⇒ (A6) `E_0tr(|D|^{−1}Q_{e+x})` independent of `x` (direction `μ` fixed).
`E_0𝒢'=V^{−1}Σ_xE_0tr(|D|^{−1}Q_{e+x})=2V^{−1}E_0tr(|D|^{−1}|H|^{−1})`. No missing direction, spin or colour factor.

### 1.3 Passage to `E_0Y`
`tr(|D|^{−1}|H|^{−1})=tr(|D|^{−1/2}|H|^{−1}|D|^{−1/2})≤‖|H|^{−1}‖tr|D|^{−1}≤√2tr|D|^{−1}`.
`s(D)=√v_l` (mult. 4) ⇒ `tr|D|^{−1}=4Σ_lv_l^{−1/2}` (this is `|D|^{−1}=(D*D)^{−1/2}`, not `(D*D)^{−1}`).
`v≤1` ⇒ `v^{−1/2}≤v^{−1}=1+w`; `h=0` `μ_0`-a.s. ⇒ `Σ_lv_l^{−1}=3V+V(Y+A)`.
`E_0A=R_1−L_1` (`AR@P:80`, `FT@P:121`); `E_0Y=L_1−ζ_1` (`FT@P:77`).
`E_0B_e≤3c'·2√2·4[3+E_0A+E_0Y]=24√2c'[3+(R_1−L_1)+E_0Y]=13.585[3+(R_1−L_1)+E_0Y]` (`consts_Z1.out`: `13.5849`). Normalization of `E_0Y` correct.
Finiteness at fixed `N`: `E_0Y≤L_1≤R_1≤exp[O(N⁴β^{−221/220})]<∞` (`LB@P:145`). `E_0Y³=∞` (`ER@P:7`, `FR6@Mn:70-78`) concerns the third moment; tube heuristic `Pr_0(Y>t)≍t^{−3}` gives `E_0Y^p<∞` for `p<3` only [H]; `E_0Y` itself finite, not uniformly bounded by any proved estimate.
Uniform: `(W_1)` (vacuum, `k=1` of (W2)) ⇒ `E_0Y≤2C_1/β` (`LB@P:42`); [I5]+[I3] ⇒ `R_1−L_1=α_N+O(q²)≤C`.
**`E_0B_e≤13.585[3+α_N+Cq²+2C_1/β]` correct; uses `(W_1)` only, not `n_k^{(h)}`, not `k≥2`.**

Weakening (the step `v^{−1/2}≤v^{−1}` is lossy). `V^{−1}Σ_{Lo}v^{−1/2}≤(V^{−1}#Lo)^{1/2}(V^{−1}#Lo+Y)^{1/2}`, `#Lo≤c_1Vu_0⁴` on `E` (`LB@P:150-151`), `#Lo≤3V`, `μ_0(E^c)≤e^{−Vσ}`:
`E_0B_e≤24√2c'[3+E_0A+c_1^{1/2}u_0²(c_1u_0⁴+E_0Y)^{1/2}+√3e^{−Vσ/2}(3+E_0Y)^{1/2}]`;
last term `→0` with `E_0Y≤e^{O(Vs)}`, `σ/s→∞` (`LB@P:98`); hence `sup_NE_0B_e<∞ ⇐ E_0Y=O(β²(log β)^{−2})` + [I5]+[I3]. Still open.

### 1.4 Corollary 2.4
`μ_0(A|env)≤π_env(A)Φ_e` (`AR@P:94`), `μ_0(A|env)≤1` ⇒ `μ_0(A)≤E_0min(1,π_envΦ_e)≤λE_0π_env(A)+μ_0(Φ_e>λ)`.
`{s^w_F≤S̄}`: `logΦ_e≤β/4800+log8S̄+a_1(S̄)B_e` (`SLF@P:78`, `a_1` increasing); Markov ⇒ stated bound. **Correct.**
Optimal `λ` (`K:=a_1(S̄)E_0B_e`, `a:=β/4800+log8S̄`, `δ:=E_0π_env(A)`): `λ=K/(δ(log(1/δ))²)` ⇒
`μ_0(A)≤μ_0(s^w_F>S̄)+K/(log(1/δ)−a)·(1+o(1))`. Rate `≍1/log(1/δ)`: `δ=e^{−cβ}` ⇒ `≍1/((c−1/4800)β)≍1/log N` on `B_T`.

---

## 2. (W2), [I5]: status

| item | statement | status |
|---|---|---|
| (W2) | `n_k,n_k^{(h)}≤C_k∏ε_i²`, `0<ε_i≤1/β`, along `B_T` (`AR@P:29-30`) | hypothesis; [H-B1] heuristic (`LB@P:50-55`); `FR6@Mn:123-145` treats it as assumption. Used here: `k=1`, vacuum only |
| [I5] | `R_1−L_1=α_N+O(q²)` (`FT@P:19`) | proved in `FS@P:74-82` (OpenAI Codex), imported unre-derived (`FT@P:21`); (8.1) accepted in `FR6@Mn:52` |
| [I3] | `0<c≤α_N≤C` (`FT@P:18`) | imported |

Under `(W_1)`+[I5]+[I3]: `sup_{N∈B_T}E_0B_e<∞`.

---

## 3. `μ_0(s^w_F>S̄)`

`s^w_F=𝔥(F_e)·ess sup p^w` depends only on the 18 staple links (`FM@P:84`); `s^w_F→∞` for thin fibres asserted without proof (`FM@P:84,138` (ii)); moments of `log s^w_F`, `a_1(s^w_F)`: open (`SLF@P:158` (ii)).
Tightness of `s^w_F` under `μ_0` uniformly in `N`: not in the repo. Reduction by the corollary itself: `{s^w_F(e)>S̄}` is measurable w.r.t. 18 links jointly; one-link conditioning `π_{e''}` of a joint thinness event is not small, and the corollary at `e''` reintroduces `μ_0(s^w_F(e'')>S̄')`: circular. Remains open.

---

## 4. ζ_1^loc

Definition (`LB@P:108`): `A_S={h=1,ν≠0}∩{ext(S) fillable at η, ν(U_0)=0}`, `ζ_1^{loc}(M)=V^{−1}Z_0^{−1}∫_{∪_{|S|≤M}A_S}p_red dμ_β`.

### 4.1 Single link: `A_e=∅`
(a) `F_e` convex, `H²≥½` on `F̄_e` ⇒ `ν` constant on `F_e` (`AR@P:90`) ⇒ no index change by one link.
(b) Quantitatively, `U∈A_S`, `U_0` low filling: `LIC@P:17-23` (2): `E(U)−E(U_0)=E_R(U)−E_R(U_0)≥9π²/5−2η`;
`E(U)−E(U_0)=Σ_{p∈𝒫}[e_p(U)−e_p(U_0)]≤Σ_{p∈𝒫}e_p(U)<|𝒫|/28800≤6M/28800=M/4800` (`e_p=½‖1−U_p‖²<1/28800`, `AR@P:132`) ⇒
**`A_S≠∅ ⇒ M>4800(9π²/5−2η)`**, `4800·9π²/5=85273.4` (`consts_Z1.out`).
⇒ Corollary 2.4 (one link, `p_0`) has no event `A_e` contributing to `ζ_1^{loc}`.

### 4.2 Wilson oscillation on `F_S` ≥ action gain
`A_S∩F_S≠∅` ⇒ `sup_{F_S}Ω_S/inf_{F_S}Ω_S≥e^{β(E(U)−E(U_0))}≥e^{β(9π²/5−2η)}` (same chain).
`M`-link form of (3.1) (`FM@P:31`, `SLF@P:80`): `logΦ_S≤Mβ/4800+log8s_S+a_1^{(M)}B_S`, `Mβ/4800≥β(9π²/5−2η)`.
On `B_T`: `e^{Mβ/4800}=N^{3M/(4800π²)+o(1)}≥N^{27/5−6η/π²+o(1)}` (`4800·(9π²/5)·3/(4800π²)=27/5`).
Gain (`LIC@P:30-34`, pure-gauge `π_S`): `π_S(A_S)≤ε̄_N(M):=(Cβ^{3/2})^Mexp[−β(9π²/5−2η)+C√(βMη)+CM]`.
⇒ `e^{Mβ/4800}ε̄_N(M)=(Cβ^{3/2})^Mexp[β(M/4800−9π²/5+2η)+C√(βMη)+CM]≥(Cβ^{3/2})^M`: no decay in `N`; with `4N⁴C_0^M` positions (`LIC@P:52`) every bound through FM Theorem 1 / SLF (3.1) diverges, for any moment hypothesis on `B_S`, `s_S`.
Also: `ν` locally constant on admitted fields ⇒ `A_S≠∅` forces `F̄_S` disconnected (`U`, `U_0` in different components); Theorem A (`SLF@P:56-70`) needs a convex chart image `K∋0` (polar coordinates at `U*`): not applicable on `F_S`.

### 4.3 Integrand: first moment, not event probability
`p_red1_{h=1}` lives on a `μ_0`-null set; the needed transfer is
`V^{−1}Z_0^{−1}E_β[p_red1_{A_S}]=E_0[r_S]`, `r_S(env):=V^{−1}E_{π_S}[p_red1_{A_S}]/E_{π_S}[p_0]`
(`r_S` env-measurable, `E_β[E_{π_S}[p_0]r_S]=Z_0E_0r_S`).
No cap: `r_S≤1` fails (`E_{π_S}p_0→0` allowed); the step `μ_0(A|env)≤1` of 1.4 has no analogue.
Split at `X_S>λ` (`X_S` any env-measurable majorant ratio with `r_S≤X_Sπ_S(A_S)`):
`E_0r_S≤λε̄_N+E_0[r_S1_{X_S>λ}]`, `E_0[r_S1_{X_S>λ}]=V^{−1}Z_0^{−1}E_β[p_red1_{A_S}1_{X_S>λ}]` — a ζ_1-type integral, unbounded by `μ_0(X_S>λ)`.
⇒ needed: `E_0[X_Sπ_S(A_S)]=o(N^{−4})` per position, i.e. `E_0X_S=o(N^{7/5−6η/π²}·β^{−3M/2}e^{−C√(βMη)−CM})`: a first moment. A log-moment `E_0logX_S≤K` does not bound `E_0X_S`.

Correction to `SLF@P:162`: `E_{π_S}p_m≤E_{π_S}[p_0e^{m²V(Y+A)}]` uses `p_m=p_0∏(1+m²w_l)`, valid only on `{h=0}`; on `A_S` (`π_S(A_S)>0` in the case of interest) `p_0=0<m²p_red≤p_m`. Correct form:
`E_{π_S}p_m≤e^{m²VȲ^0_S}E_{π_S}p_0+π_S(h≥1)sup_{F_S}p_m`, `Ȳ^0_S:=sup_{F_S∩\{h=0\}}(Y+A)` ⇒ on `{Φ^{(m)}_Sπ_S(h≥1)≤½}`:
`E_β[p_red1_{A_S}|env]≤2eVȲ^0_SΦ^{(m)}_Sπ_S(A_S)E_{π_S}p_0`; off that event no bound. (`Ȳ^0_S=∞` if `F_S∩{h=0}` accumulates at an accidental zero.)

### 4.4 Rate
Even in event form, union over `4N⁴C_0^M` positions requires per-position `o(N^{−4})`; 1.4 gives at best `K/log(1/δ)`, `log(1/δ)≤(27/5+o(1))log N` ⇒ `N⁴K/((27/5)log N)→∞` unless `E_0B=o(N^{−4}log N)`; proved: `E_0B_e≤13.585[3+α_N+…]≥40.7` only: fails.

---

## 5. Status of ζ_1^loc → 0

Corollary 2.3–2.4: correct; uniform under `(W_1)`+[I5]+[I3] (or `E_0Y=O(β²(log β)^{−2})`+[I5]+[I3]); plus open tightness of `s^w_F`.
It does not enter ζ_1^loc: 4.1 (one link: `A_e=∅`), 4.2 (`M`-link Theorem-1 factor `≥` action gain; `F_S` disconnected), 4.3 (first moment of an uncapped ratio needed), 4.4 (log rate vs `N⁴`).
Hypothesis set for ζ_1^loc unchanged: `K_M<∞` (`AR@P:154-157`) or LB Lemma F (`LB@P:110-111`) or a cross-component first-moment comparison `E_0[X_Sπ_S(A_S)]=o(N^{−4})` with `M>4800(9π²/5−2η)`, not routed through FM Theorem 1; and for ζ_1: Lemma G (`LB@P:87-88`), Lemma D (`LB@P:135`), `h≥2` (`ER@P:16`).
