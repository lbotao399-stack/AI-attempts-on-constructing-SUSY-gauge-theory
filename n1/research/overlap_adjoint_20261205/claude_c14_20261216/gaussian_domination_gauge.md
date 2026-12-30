Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input PR #600 head 0926fae; review #604. Distinct (non-Anthropic) analytic review requested.

# Lemma G: second variation, linear level, obstructions, truncated Brascamp–Lieb form

Keys. `M` = `0926fae` (PR #600 head, read-only clone), `R` = `dc54614e432a3e5e52fd6bff7c129c508f4dfd9a` (main). `OA` = `n1/research/overlap_adjoint_20261205/`, `CC` = `OA/claude_c14_20261216/`.
`PB` = `CC/perimeter_block_holonomy.md`, `ER` = `CC/errata_review_604.md`, `CO` = `CC/coarse_overlap_comparison.md`, `AR` = `CC/annealed_reduction.md`, `GW` = `OA/gauge_weight.md`, `JS` = `n1/research/joint65_20261211/joint_strip_law_dec12.md`, `PR` = `OA/review_claude_c14_20261216/perimeter_review.md`.
[N] numerical, [H] heuristic, unmarked = proved here or imported. Scripts/outputs in `c14/G/`: `lattice.py`, `su2hess.py` (modules); `hodge_check.py`, `landau_ratio.py`, `landau_vs_G.py`, `hess_check.py`, `collar_w.py`, `no_threshold.py`, `axial_consts.py` with `.out`. Each run `≤ 69 s`, `≤ 0.96 GB`, one thread; all seven replayed byte-identical apart from timing lines.

## 0. Imported (read at the stated commit)

- (I1) `PB@M:124-131`: Lemma G, G_V, minimal form `s ∈ {u1_q: q ∈ Q_y}`. `PB@M:133-138` (Thm 5.1), `PB@M:140-158` (Thm 5.2), `PB@M:110-118` (Lemma 4.2), `PB@M:104-108` (Prop 4.1: `w* = dGj`, `‖w*‖² = V_1 = min{‖w‖²: ∂w = j}`), `PB@M:31-47` (`V_1(d) < 4G_3(0)d`, values), `PB@M:164-173` (Prop 6.1), `PB@M:175-182` (Prop 6.2), `PB@M:189` (§7(iii)), `PB@M:55` (`κ_w = 118096.7`).
- (I2) `ER@M:38-40`: Thms 5.1–5.2 conditional on G with one common gauge for all dyadic paths of a box.
- (I3) `PR@R:85-91`: same; `PR@R:110-115`: `μ_β(R_c ≥ m) ≥ (7·2^{−67}exp[−972/19 − 3β/25600])^m`, `1 ≤ m ≤ V/16` (`R_c` = #plaquettes with chord `≥ r/4`, `r = 1/120`).
- (I4) `GW@M:22-77`: `f(U) = exp[−1/(1−240²(2−TrU))]_+`, `w = f*f`, `W_β = e^{(β/2)TrU}w`, support `‖1−U_p‖ < 1/120`; `GW@M:79-86`: `‖Ad U − 1‖ ≤ 2‖U − 1‖`; `GW@M:104-137`: `w` positive type, `w ≤ w(1)`.
- (I5) `JS@M:30-47`: temporal-gauge increments, `log E exp Σt·Δ ≤ (1/2β)Σ|t|² + CV_s(1+log β)` (torus, projection cost `CV_s(1+log β)`).
- (I6) `CO@M:172-174` (Lemma Z), `CO@M:186-200` ((H̄0)–(H̄3), supply).
- (I7) `AR@M:15` (A5: `|log p_m(U') − log p_m(U)| ≤ CM(1+|log m|)²` for `M` changed links), `AR@M:87-96` (Lemma F_mean, (Φ_p)), `AR@M:98-101` (§4.2: (EM_p) expected false [H]; local model `p_0 ∝ |x|²` near a codimension-4 kernel, [H]).
- (I8) `AR@M:20` (A10): `β_N = (3/π²)log N + (1/π²)log log N + β_* + o(1)` along `B_T`.

Conventions. `U = exp(i a·σ)`, `|a| ≤ π` = geodesic distance to `1` on `SU(2) =` unit `S³`. Tangent vectors left-trivialised: `U_e → e^{itξ_e·σ}U_e`, `|ξ|² = Σ_e|ξ_e|²`; `t ↦ (e^{itξ_e·σ}U_e)_e` is a geodesic. `Ad(V)` = rotation by `2·angle(V)`, `‖Ad V − 1‖ = 2 sin(angle V)` (`angle ≤ π/2`). Box `B = {0..L}⁴` (side `L = 2d+2`), interior links = links with an interior endpoint, interior vertices `{1..L−1}⁴`, Dirichlet: links of `∂B` fixed (`b`). `curl`, `d` = lattice exterior derivative on 1-forms, 0-forms; `d_I`, `d_∂` = columns of `d` at interior, boundary vertices; `P` = restriction to interior links. `A := P(−Δ)P`, `K := P curl^T curl P`, `M := K + d_Id_I^T`. `G = Δ^{-1}` on `ℤ⁴`. Plaquette `p = (x;μ<ν)`: `U_p = U_1U_2U_3^†U_4^†` (links `(x,μ),(x+μ,ν),(x+ν,μ),(x,ν)`).

---

## 1. Second variation

### 1.1 Proposition 1.1 (exact Hessian of a central plaquette weight)

`S(U) = Σ_p Φ(θ_p)`, `U_p = cos θ_p + i sin θ_p n_p·σ`, `Φ ∈ C²` even. For `ξ`:
`B_1 = ξ_1`, `B_2 = Ad(U_1)ξ_2`, `B_3 = −Ad(U_1U_2U_3^†)ξ_3`, `B_4 = −Ad(U_p)ξ_4`, `α_p = Σ_kB_k`, `c_p = Σ_{k<l}B_k×B_l`,
`Hess S(ξ,ξ) = Σ_p [Φ''(θ_p)(n_p·α_p)² + Φ'(θ_p)cot θ_p|α_p − (n_p·α_p)n_p|² − 2Φ'(θ_p) n_p·c_p]`   (1.1)
(`Φ'cot θ := Φ''(0)` at `θ = 0`).
Proof. `U_p(t) = e^{itB_1·σ}e^{itB_2·σ}e^{itB_3·σ}e^{itB_4·σ}U_p` (move each factor left through the preceding links). BCH: `∏_k e^{tX_k} = exp(tΣX_k + (t²/2)Σ_{k<l}[X_k,X_l] + O(t³))`, `[iB_k·σ, iB_l·σ] = −2i(B_k×B_l)·σ` ⇒ `U_p(t) = exp(i(tα_p − t²c_p)·σ + O(t³))U_p`. For `t ↦ exp(iζ(t)·σ)U_p`, `ζ = tv + t²r`: `d²/dt² φ = Hess φ(v,v) + dφ(2r)`; central `φ = Φ(θ)` on unit `S³`: `Hess φ = Φ''dθ² + Φ'cot θ(g − dθ²)`, `dφ(r) = Φ'(θ)n·r`. ∎
[N] `hess_check.out`: finite differences vs (1.1), random fields `θ_max ≤ 2.78`: relative error `≤ 2·10^{−6}` (`h = 10^{−3}`).
Wilson `Φ = β(1−cos θ)`: `Hess = βΣ_p[cos θ_p|α_p|² − 2 sin θ_p n_p·c_p]`. Gauge directions `ξ_e = g(x) − Ad(U_e)g(y)`: `S` constant on the orbit curve `γ` ⇒ `Hess S(γ',γ') = −dS(∇_{γ'}γ') ≠ 0` off critical points.

### 1.2 Corollary 1.2 (crude bound)

`|c_p| ≤ Σ_{k<l}|B_k||B_l| ≤ (3/2)Σ_{k∈p}|ξ_k|²`, each link in `6` plaquettes, `θ_max ≤ π/2`:
`Hess S(ξ,ξ) ≥ β[cos θ_max Σ_p|α_p|² − 18 sin θ_max|ξ|²]`. [N] `hess_check.out`: margin `> 0` on 600 random `ξ`.

### 1.3 Proposition 1.3 (no global convexity on the compact configuration space)

`Ric(SU(2)^n) = 2g`. Let `S ∈ C²(SU(2)^n)` be invariant under a group of isometries and `ℋ_U` = orthogonal complement of the orbit tangent. If `Ric + Hess S ≥ a|ξ|²` for all `ξ ∈ ℋ_U`, all `U`, then `a ≤ 2`.
Proof. At a maximum `U*` of `S`, `Hess S(U*) ≤ 0` on all directions ⇒ `(Ric + Hess S)(ξ,ξ) ≤ 2|ξ|²` on `ℋ_{U*} ≠ 0`. ∎
⇒ No modification (truncation, convexification) of any gauge-invariant potential on the group satisfies `Ric + Hess S ≥ cβ μ(L)` horizontally once `cβμ(L) > 2` (`μ(L)` of §3.3). A Brascamp–Lieb proof of G with proxy `∝ β^{−1}` needs flat slice coordinates.

---

## 2. Linear level (one colour; colours decouple)

### 2.1 Proposition 2.1 (lattice Hodge identity)

`ℤ⁴` and torus `ℤ_n⁴`: `curl^T curl + dd^T = −Δ ⊗ 1_4` on 1-forms.
Proof. `(curl^T curl a)_μ = Σ_ν∂_ν^*(∂_νa_μ − ∂_μa_ν) = −Δa_μ − ∂_μΣ_ν∂_ν^*a_ν` (`∂_μ`, `∂_ν^*` commute), `(dd^Ta)_μ = ∂_μΣ_ν∂_ν^*a_ν`. ∎ [N] `hodge_check.out` A: integer matrices, difference `0` (`n = 3,4,5`).
Dirichlet box (restriction; interior links have both endpoints in `B`): `A = K + d_Id_I^T + d_∂d_∂^T`, i.e. `A − M = d_∂d_∂^T ≥ 0` (exact, [N] residual `0`, `L = 2..8`).

### 2.2 Gauge-fixed box operators [N] (`hodge_check.out`, `landau_ratio.out`)

| `L` | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 12 |
|---|---|---|---|---|---|---|---|---|---|
| `λ_min(M,A)` | .857 | .783 | .705 | .636 | .576 | .525 | .481 | .412 | .359 |
| `λ_Landau := inf_{ker d_I^T} K/A` | .857 | .792 | .726 | .665 | .614 | .571 | .534 | | |
| `λ_W := λ_min(K|_W)` (axial, dir. 3) | .838 | .300 | .147 | .0848 | .0541 | .0369 | .0264 | | |
| `λ_min(A)` | 7.00 | 3.59 | 2.14 | 1.41 | 1.00 | .746 | .577 | | |

`1/λ_min(M,A) − 1 = λ_max(d_∂d_∂^T, M) = 1.077, 1.430, 1.788` (`L = 8,10,12`): linear in `L` ⇒ `λ_min(M,A) → 0`. [H] soft modes `a = dg`, `g` supported near `∂B`, `g|_{∂B}` const: `curl a = 0`, `|d_I^Ta|² ≍ L³/ℓ³`, `|d_∂^Ta|² ≍ L³/ℓ²` (depth `ℓ ≤ L`). `λ_Landau` decreasing [N]; no uniform `c` with `K ≥ cA` on the Landau slice established. `λ_W ≈ 4.5L^{−2.48}` (`L = 4..8`).

### 2.3 Proposition 2.3 (closed currents: box ≤ ℤ⁴)

`j` = current of `C ⊂` interior, `∂j = 0`. For every linear slice `W` complementary to `ran d_I` (Landau `ker d_I^T`, axial), `K_W` = compression of `K` to `W`, and for `M` (block diagonal on `ker d_I^T ⊕ ran d_I`):
`⟨j_W,K_W^{−1}j_W⟩ = ⟨j,M^{−1}j⟩ = sup_{a ∈ ℓ²(int. links)} ⟨j,a⟩²/‖curl a‖² ≤ V_1(C)`.
Proof. `⟨j,dg⟩ = 0` (`g` at interior vertices) ⇒ the sup is gauge invariant and equals the slice value. `⟨j,a⟩ = ⟨∂w*,a⟩ = ⟨w*,curl a⟩ ≤ ‖w*‖‖curl a‖`, `‖w*‖² = V_1` (I1, Prop 4.1); plaquettes containing interior links lie in `B`. ∎
[N] `L = 8`: `d = 1,2,3`: `0.49978, 1.36620, 2.28577` (all gauges equal) vs `V_1 = 0.5, 1.369312, 2.305193`.

### 2.4 Open paths [N] (`hodge_check.out`, `landau_vs_G.out`, `axial_consts.out`)

`σ_L²(L) := sup_s ⟨s,C_Ls⟩/⟨s,Gs⟩`, `C_L = Π(K + d_Id_I^T)^{−1}Π` (Landau covariance, `Π` onto `ker d_I^T`):
| `L` | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|
| all `s` | 1.0000 | 1.0596 | 1.1460 | 1.1928 | 1.2306 |
| `s` at distance `≥ 1` from `∂B` | | 0.9691 | 1.0003 | 1.0017 | 1.0057 |
| distance `≥ 2` | | | | 0.9994 | 1.0000 |
Straight segments through the centre, `L = 8`, `⟨1_q,X1_q⟩/|q|`, `|q| = 1..6`: Landau `0.116..0.208`, `G`: `0.155..0.221`; axial `1.433, 0.976, 0.755, 0.630, 0.542, 0.482` (`∝ L` at `|q| = 1`: `1.097` at `L = 6`).
Axial constants (`axial_consts.out`): `g_1 := max_e(K_W^{−1})_{ee} = 1.065, 1.753, 2.425`; `g_Q := max_{q∈Q, q≠C}⟨1_q,K_W^{−1}1_q⟩/|q| = 0.749, 1.095, 1.433` (`L = 4,6,8`, `d = 1,2,3`).
Gaussian Lemma G: Landau, `σ_G² ≤ σ_L²(L)` (`≤ 1.231`, `L ≤ 6`), `K_0 = 0`; axial: closed `C` exact (`V_1`), open dyadic `q` proxy `g_Q|q|/β ∝ L|q|/β`.

---

## 3. Obstructions

### 3.1 Proposition 3.1 (G uniform in the boundary condition, `s` on `links(B)`: false)

Gauge acting at all vertices of `B`; G for `s = λu1_e`, `⟨1_e,G1_e⟩ = G(0) = 0.1549333902`:
`P(|a_e| > t) ≤ 6e^{K_0}exp(−βt²/(6σ_G²G(0)))`. `p ⊂ ∂B`: `θ_p ≤ Σ_{e∈p}|a_e|` (bi-invariant triangle inequality), `θ_p` fixed by `b`. `t² := 6σ_G²G(0)(K_0 + log 24 + 1)/β` ⇒ `P(all four |a_e| ≤ t) > 0` ⇒
`θ_p² ≤ 16t² = 14.873σ_G²(K_0 + 4.178)/β` for every plaquette of `∂B`.
Admitted `b` with `θ_p = 0.008` (`chord 0.0080 < 1/120`) violates this for `β > 2.33·10⁵σ_G²(K_0 + 4.178)`. With gauge only at interior vertices: `|a_e| ≤ (2K_0σ_G²G(0)/β)^{1/2}` on `∂B`, false for generic `b`. ∎

### 3.2 Proposition 3.2 (minimal form, Gaussian model, uniform in `b`: false)

Precision `βK` on interior links, `b` = constant flux `F_0` in plane `(0,1)`: `a_F` with `curl a_F = F_0` on `(0,1)`-plaquettes, `0` else ⇒ `curl^Tcurl a_F = 0` on interior links ⇒ conditional mean `m(b) = a_F` (mod gauge), `⟨j,m⟩ = F_0d²`. G for `s = λu j` ⇒ `|E⟨j,a⟩| ≤ (2K_0σ_G²V_1/β)^{1/2} ≤ (8K_0σ_G²G_3(0)d/β)^{1/2}`: false for `F_0 > d^{−3/2}(2.03K_0σ_G²/β)^{1/2}`. ∎
SU(2) [H]: `U_1(x) = e^{iθx_0σ_3}` is a critical point (Wilson, collar); a local minimum only for `θ < θ_c(L)` (§3.3).
⇒ G is a statement about the unconditioned law (global gauge on the torus) or must be centred at the background `m(b)`.

### 3.3 Proposition 3.3 [N] (Nielsen–Olesen threshold; `no_threshold.out`)

Background `U_1(x) = e^{iθx_0σ_3}` (plaquette angle `θ` in plane `(0,1)`), Wilson, `β = 1` units, Dirichlet box; horizontal = `ker D_I^T`, `D_Ig(e) = g(x) − Ad(U_e)g(y)`; `λ_hor = lim_{κ→∞}λ_min(Hess + κD_ID_I^T)` (`κ = 200, 2000` agree to `10^{−5}`); `c(θ) := inf_{hor} Hess/⟨ξ,M_Uξ⟩`, `M_U = D_c^TD_c + D_ID_I^T` (`D_c ξ = α`).
| `L` | `μ(L) = λ_hor(0)` | `θ_c` (`λ_hor = 0`) | `θ_cL²` | `θ_c/μ` | `c(0.02)` | `c(0.05)` | `c(0.1)` | `c(0.2)` |
|---|---|---|---|---|---|---|---|---|
| 3 | 3.00000 | 1.0472 | 9.42 | 0.349 | .986 | .964 | .926 | .842 |
| 4 | 1.75736 | 0.6034 | 9.65 | 0.343 | .976 | .937 | .869 | .717 |
| 5 | 1.14590 | 0.3961 | 9.90 | 0.346 | .964 | .905 | .798 | .549 |
| 6 | 0.80385 | 0.2801 | 10.08 | 0.348 | .949 | .865 | .705 | .325 |
[H] continuum reading: charged adjoint mode in field `2θ`, lowest Landau level plus spin `−2θ`, Dirichlet cost `≈ 2π²/L²` ⇒ `θ_c ≈ π²/L²`.
Consequence. Every BL/Bakry–Émery argument whose truncation set contains `{θ_max(B) ≤ ε}` needs `ε < θ_c(L) ≈ 10/L²`. Collar bound `θ ≤ 2 arcsin(1/240) = 0.00833` ⇒ deterministic range `L ≲ 35` for this family. [H] `μ_β({θ_max(B) ≤ ε}) ≥ ½` needs `ε ≳ (3 log(6L⁴)/β)^{1/2}` ⇒ `L ≲ (β/log β)^{1/4}` for any sup-type truncation; beyond: multiscale.

### 3.4 Collar (`collar_w.out`; Euclidean small-angle model of `w`, relative error `O(240^{−2})`, as `CC/collar_consts.py`)

`v := 240·chord`, `Φ_w(v) := −log(w/w(1))`. [N]:
| `v` | 0.1 | 0.5 | 1.0 | 1.5 | 1.8 | 1.9 | 1.95 |
|---|---|---|---|---|---|---|---|
| `w/w(1)` | .980 | .631 | .155 | 3.77e-3 | 6.37e-7 | 3.16e-12 | 6.48e-22 |
| `Φ_w''` | 3.87 | 3.39 | 7.40 | 45.1 | 585 | 4348 | 33448 |
| `Φ_w'/(vΦ_w''(0))` | .980 | .862 | 1.014 | 2.186 | 8.88 | 29.9 | 108.7 |
`Φ_w''(0) = 4.1001` ⇒ `κ_w = 240²Φ_w''(0)/2 = 118083` (`PB@M:55`: 118096.7). `Φ_w'' > 0`, `Φ_w' > 0` on the grid: `−log w` convex increasing in the plaquette angle [N].
(i) In link variables (1.1) applies with `Φ = Φ_w`: positive part `≥ min(Φ_w'', Φ_w'cot θ)|α|²`, indefinite part `−2Φ_w'n·c`. On `v ≤ 1`: `240²·3.38 ≤ min(Φ_w'',Φ_w'cotθ)`, `Φ_w'/θ ≤ 240²·4.16`: collar = Wilson with `β → β + 2κ_w`, curvature/positive ratio inflated by `≤ 4.16/3.38 = 1.23`.
(ii) `osc_{supp}Φ_w = ∞` ⇒ not a bounded perturbation (Holley–Stroock `K_0 = ∞`); restricted to `v ≤ 1`: `osc = 1.862` per plaquette, extensive (`6L⁴·1.862`).
(iii) `Φ_w' → ∞` at `v → 2` multiplies the indefinite term; [N] `L = 4`, one interior link rotated (6 plaquettes at `v`), `β = 0`: `λ_hor/(2κ_w) = 1.7538, 1.7574, 1.7611, 1.7647, 1.7654, 1.7620` (`v = 0.5,1,1.5,1.8,1.9,1.95`; flat `1.7574`): no negative direction through `v = 1.95`; `v > 1.95` not computed.

### 3.5 Proposition 3.5 (the overlap weight `p_0`)

(a) `μ_β` is Markov: vertex-disjoint boxes have conditionally independent interiors given the outside (no plaquette meets two interiors). `μ_0 ∝ p_0μ_β`, `p_0` a function of all links: no factorisation; G_V under `μ_0` does not reduce to boxes.
(b) Hölder. `ρ_B := dμ_0(·|out)/dμ_β(·|out) = p_0/E_β[p_0|out]`, `q = p/(p−1)`. G under `μ_β(·|out)` with `(σ_G²,K_0)` ⇒
`E_0[e^{⟨s,a⟩}|out] ≤ ‖ρ_B‖_{L^p(μ_β(·|out))}exp(qσ_G²⟨s,Gs⟩/(2β) + K_0/q)`.
Required (F_B,p): `sup_{out}‖ρ_B‖_p ≤ K_F` independent of `L` (box analogue of (Φ_p), `AR@M:87-96`; single link open, `AR@M:98-101`). Available: (I7) `log ρ_B` oscillation `≤ C|links(B)|(1+|log m|)²` ⇒ `K_0 ∝ L⁴`, `∞` at `m = 0`.
(c) BL. If `p_0 ∝ |x|²` near a transversal codimension-4 kernel (`AR@M:99`, [H]): `Hess(−log|x|²) = −(2/|x|²)1 + (4/|x|⁴)xx^T`, eigenvalue `−2/|x|²` on `x^⊥` ⇒ `−log p_0` not semiconvex; no BL with `p_0`.
⇒ `p_0` enters only via (F_B,p) or via events of failure `e^{−Vσ'}` (`PB@M:149,157`, Step 6).

---

## 4. Truncated Brascamp–Lieb form

### 4.1 Theorem 4.1

`μ(da) = Z^{−1}e^{−H(a)}da` on `ℝ^n` (`H = +∞` allowed), `G ⊂ ℝ^n` convex, `H ∈ C²(G)`, `Hess H ≥ Q > 0` on `G` (`Q` constant). Then there is a probability `ν`, `Hess(−log ν) ≥ Q` (Alexandrov), with, for `F ≥ 0` and all `s`:
`E_μ[F1_G] ≤ E_νF/ν(G)`, `log E_ν e^{⟨s,a−E_νa⟩} ≤ ½⟨s,Q^{−1}s⟩`, hence
`log E_μ[e^{⟨s,a⟩}1_G] ≤ ⟨s,E_νa⟩ + ½⟨s,Q^{−1}s⟩ + log(1/ν(G))`.   (4.1)
If `H` and `G` are invariant under an orthogonal group whose fixed vectors are `0`, then `E_νa = 0`.
Proof. `Ĥ(a) := sup_{y∈G}[H(y) + ∇H(y)·(a−y) + ½⟨a−y,Q(a−y)⟩]`: Taylor on segments of `G` ⇒ `Ĥ = H` on `G`; `Ĥ − ½⟨a,Qa⟩` = sup of affine ⇒ convex. `ν := e^{−Ĥ}/Ẑ`. `Z ≥ ∫_Ge^{−H} = Ẑν(G)` ⇒ first claim. `b = Q^{1/2}a`: potential with Hessian `≥ 1` ⇒ log-Sobolev constant `1` (Bakry & Émery 1985, Sém. Probab. XIX, LNM 1123; non-smooth convex part by mollification) ⇒ Herbst: `log E e^{λ(F−EF)} ≤ λ²/2`, `F` 1-Lipschitz; `F = ⟨Q^{−1/2}s,b⟩`. Invariance: `Ĥ` invariant ⇒ `ν` invariant ⇒ `E_νa` fixed ⇒ `0`. ∎

### 4.2 Proposition 4.2 (flat axial coordinates, explicit Hessian bound)

Box `B`, boundary data `b ≡ 1` after a boundary-vertex gauge. Axial tree `T = {(x−e_3,3): x interior}` (Haar Jacobian `1`), `W` = interior links `∖ T`, `U_e = exp(ia_e·σ)`, `e ∈ W`; conditional density on `{|a_e| < π}`:
`H(a) = βΣ_p(1 − cos θ_p) − Σ_{e∈W}2 log sinc|a_e|` (Wilson; `−2 log sinc|a|` convex: `(log sinc)'' = x^{−2} − sin^{−2}x < 0`, `(log sinc)' < 0`).
`G'_η := {max_{e∈W}|a_e| ≤ η}` (convex), `4η ≤ π/2` ⇒ `θ_p ≤ 4η`. With `j(η) := (e^{2η}−1−2η)/(2η) ≥ ‖φ(ad_X) − 1‖` (`φ(z) = (e^z−1)/z`, `‖ad_X‖ = 2|a|`), `δ_1 := 8η(1+j) + j`, `C_r` with `|r(a;ξ)| ≤ C_r|a||ξ|²` (`exp(i(a+tξ)·σ) = exp(i(tφ(ad)ξ + t²r)·σ + O(t³))e^{ia·σ}`; [N] `C_r ≤ 0.33334`, `|a| ≤ 0.2`; leading `−(1/12)[Y,[Y,X]]`), `0 < ε < 1`:
`Hess H(ξ,ξ) ≥ β[cos 4η(1−ε)|curl ξ|² − E(η,ε)|ξ|²]`, `E := 24(ε^{−1} − 1)cos 4η δ_1² + 18 sin 4η(1+j)² + 12C_rη sin 4η`.
Proof. `d²/dt² H(a+tξ) = Hess_R S(Jξ,Jξ) + dS(2r) + Haar part (≥ 0)`. `|α_p − (curl ξ)_p| ≤ δ_1Σ_{k∈p}|ξ_k|` (`‖Ad V − 1‖ ≤ 2 sin(kη)`, `k ≤ 4`) ⇒ `Σ_p|α_p|² ≥ (1−ε)|curl ξ|² − (ε^{−1}−1)24δ_1²|ξ|²`. Corollary 1.2 with `|Jξ|² ≤ (1+j)²|ξ|²`. `|dS(w)| ≤ 6β sin θ_max Σ_e|w_e|`, `|2r_e| ≤ 2C_rη|ξ_e|²`. ∎
On `W`: `|curl ξ|² ≥ λ_W|ξ|²` ⇒ `Hess H ≥ cβK_W` on `G'_η` whenever `cos 4η(1−ε) − E/λ_W ≥ c`.   (C1)
Collar [N/H, §3.4(i)]: (C1) with the curvature terms of `E` multiplied by `1.23` and `β → β + 2κ_w`, on `240·4η ≤ 1`; not written out.

### 4.3 Corollary 4.3 (G, truncated, explicit; box ensemble with trivial boundary)

Wilson weight, `b ≡ 1`, `c = ½`, `ε = 0.1`, `L ∈ {4,6,8}` (`d = 1,2,3`), `η = η_max(L)` (largest `η` with (C1)), `β ≥ β_0(L)`:
(a) `log E_μ[e^{⟨s,a⟩}1_{G'_η}] ≤ ⟨s,K_W^{−1}s⟩/β + log 2` (centred: global rotations fix `b ≡ 1`, `T`, `G'_η`);
(b) `μ(G'^c_η) ≤ d/β²`.
Proof. Theorem 4.1 with `Q = cβK_W`; `ν(G'^c_η) ≤ 6|W|exp(−cβη²/(6g_1)) ≤ ½` for `β ≥ β_(b)`. (b): `|a_e| ≤ (L²/2)θ_max` (`e ⊥ e_3`: `U_e` = holonomy of a `1×x_3` ladder, `x_3 ≤ L−1`; `e ∥ e_3` with head on the top face: loop through the nearest side face, spanning `≤ (L/2)·L` plaquettes; angle subadditive under products of conjugated plaquettes) ⇒ `G'^c ⊂ {∃p: θ_p > t}`, `t = 2η/L²`; numerator `≤ #P e^{−β(1−cos t)}`; denominator `≥ [(4/3π)ρ³(1−ρ²/5)]^{|W|}e^{−#P·8βρ²}`, `ρ² = |W|/(8β#P)` ⇒
`μ(G'^c) ≤ #P exp(−β(1−cos t) + |W|[1 + 1.5 log(8β#P/|W|) + log(3π/4) + 0.01])`, `≤ d/β²` for `β ≥ β_(c)`. ∎
[N] (`axial_consts.out`; `λ_W`, `g_1` numerical eigen/inverse values):
| `L` | `|W|` | `#P` | `η_max` | `β_(b)` | `β_(c)` | `β_0` |
|---|---|---|---|---|---|---|
| 4 | 351 | 864 | 6.98e-4 | 2.19e8 | 4.64e12 | 4.64e12 |
| 6 | 2375 | 5400 | 2.81e-4 | 2.73e9 | 1.14e15 | 1.14e15 |
| 8 | 8575 | 18816 | 1.42e-4 | 1.67e10 | 5.59e16 | 5.59e16 |
Scaling [H, `λ_W ∝ L^{−2.48}`, `|W| ≍ 3L⁴`]: `η_max ≍ L^{−2.48}`, `β_(c) ≍ L^{12.95}log β` ⇒ `d ≲ (β/log β)^{1/13}`.

### 4.4 Proposition 4.4 (G_V: exact reduction)

Boxes `B_y`, `y ∈ S`, pairwise vertex-disjoint; `𝔉` = links not interior to any `B_y`. Markov property (§3.5(a)):
`E_{μ_β}exp Σ_y⟨s_y,a^{(y)}⟩1_{∩G_y} = E_{μ_β}∏_yE[e^{⟨s_y,a^{(y)}⟩}1_{G_y} | b_y]`.
With (4.1) per box: `≤ E_{μ_β}[∏_y e^{⟨s_y,m_y(b_y)⟩}/ν_y(G_y)]·exp(Σ_y½⟨s_y,Q_y^{−1}s_y⟩)`, `m_y := E_{ν_y}a^{(y)}`.
G_V(σ') ⇐ (i) per-box (C1) and `ν_y(G_y) ≥ ½` for `μ_β`-typical `b_y` (then `K_V ≤ |S|log 2 = (V/R⁴)log 2`, `≤ Vσ'` iff `R⁴ ≥ log 2/σ'`); (ii) backgrounds: `log E_{μ_β}e^{Σ_y⟨s_y,m_y(b_y)⟩} ≤ (σ_b²/2β)Σ_y⟨s_y,Gs_y⟩ + K_b`; (iii) `Σ_yμ_β(G_y^c)` small.
Proved: (i) at `b_y ≡ 1` only (Cor 4.3). (ii) is G at the scale of the boundary data (recursive); Gaussian size of the background part: `Var(E[⟨j,a⟩|b]) = V_1 − ⟨j_W,K_W^{−1}j_W⟩ = 0.0031, 0.0194` (`d = 2,3`, `L = 8`), i.e. `≤ 0.9%` of `V_1`.
Route (ii) of the task (averaging of axial gauges): `E_T E e^{⟨s,a^{(T)}⟩} ≥ min_T E e^{⟨s,a^{(T)}⟩}`; single-scale axial open-path proxy `∝ L` (§2.4) is not removed by averaging over `T`. Multiscale axial gauges with block averaging (Balaban, Commun. Math. Phys., 1984–1989) not checked against the papers; no statement imported.

---

## 5. Consequences

### 5.1 Theorem 5.1 under Corollary 4.3

`PB@M:138` proof with `1_{G'_η}`, `v_q ≤ g_Q|q|/(cβ)` (`q ≠ C`), `v_C ≤ V_1/(cβ)` (Prop 2.3), `κ := 12g_Q log β/(cβ)` (`P(|A(q)|² > κ|q|) ≤ 6e^{K_0}β^{−2}`), `K_0 = log 2`, `K_0' = 4 log 2 + 1`:
`E_{μ^{B,1}_β}[1 − ½TrU(C)] ≤ (1+η')(3(1+K_0')/(2cβ))V_1(d) + (1+η'^{−1})32κ²d²L_d² + 192d/β² + 2d/β²`,
`= (1+η')14.32V_1(d)/β + O((log β)²/β²)`, `d ∈ {1,2,3}`, `β ≥ β_0(d)` (table §4.3). Scope: box measure with trivial Dirichlet data, not `μ_β`; for `d ≤ 3` area bounds give the same order.

### 5.2 `μ_β`

No unconditional perimeter statement beyond the area-type inputs (K1)–(K3) of `PB@M:10-12` follows. Missing, exactly: (SF) `μ_β(G_y^c | b_y)` for typical `b_y` (box analogue of (I5) without the extensive cost `CV_s(1+log β)`); (B) background moments (§4.4(ii)); for `d ≳ (β/log β)^{1/13}` the Landau slice (§2.4: `σ_L² ≤ 1.231`, `L ≤ 6`) with Faddeev–Popov operator `d_I^TD_U` positivity and Gribov uniqueness on `G'_η` (not written); for `d ≳ (β/log β)^{1/4}` sup-type truncation is excluded by §3.3. Conditional chain: (SF)+(B)+(C1) on boxes of side `2d+2` ⇒ G_V ⇒ `PB@M:140-158` (c),(d).

### 5.3 (H̄0)

`ν_β` (Gaussian, `PB@M:177`), `ℓ×ℓ` coarse loop, colour component `A_y^{(1)} ~ N(0,V_1^{(N)}(ℓ)/β)`, `θ_0 = 1/120`:
`E#{y: |A_y| ≥ θ_0} ≥ V·2Φ̄(θ_0(β/V_1)^{1/2})`, `log V = 4 log N = (4π²/3)β(1+o(1))` along `B_T` (I8) ⇒ `E# ≥ exp[β(4π²/3 − θ_0²/(2V_1(ℓ)))(1+o(1))] → ∞` for all `ℓ ≥ 1` (`θ_0²/(2V_1) ≤ 6.9·10^{−5}`). [H] probability `→ 1` (decorrelation).
G-type inputs bound per-site tails by `e^{K_0 − cβθ_0²/V_1}` at best; a union over `V` sites needs `≤ 1/V = e^{−(4π²/3)β(1+o(1))}`: (H̄0) as a supremum is not derivable from G. Under `μ_β`, rigorous for every supremum statement on fine plaquettes at threshold `≤ r/4`: conditional independence of the `V/16` links of `S` (`PB@M:168`) with `p = 7·2^{−67}e^{−972/19−3β/25600}` (I3) ⇒ `μ_β(R_c = 0) ≤ (1−p)^{V/16} ≤ e^{−pV/16} → 0` along `B_T` (`4π²/3 > 3/25600`). (H̄0) must be replaced by a density/excision form for `Ū`.

### 5.4 Lemma Z

(Z2), (Z4) (`CO@M:168,170`) need `Σ_yω(y)ρ(y)` (mode-weighted ℓ-loop chords); G_V gives only site averages (`PB@M:147`: `⟨1−½TrU⟩ ≲ ℓ/β + floors ∝ R⁴σ'`); the `ρ`-weighting needs delocalisation of `Π_t` (`CO@M:174`), unchanged. Reachable `ℓ` under `μ_β`: `ℓ ≲ σ'^{−1/3}` (`PB@M:181`) and, for BL-based G, `ℓ ≤ L ≲ (β/log β)^{1/4}` (§3.3); proved here only `ℓ ≤ 3` in the trivial-boundary box ensemble. `μ_0`: via `PB@M:157` (failure `e^{−Vσ'}`) only; (F_B,p) open (§3.5).

MC test of the gauge-fixed covariance (`mc_su2.py`): not run.
