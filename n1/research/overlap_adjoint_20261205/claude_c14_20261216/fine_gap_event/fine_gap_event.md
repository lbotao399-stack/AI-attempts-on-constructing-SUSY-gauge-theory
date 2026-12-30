Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Input <pins: main e4588bf17fd1ecb489b46f4a9473e5a046e9b6e8; PR #600 head 3d46451d14c98524ec84b68d02247c54e46b8db5 (branch work/305-claude-c14-regime-finetags)>. Distinct (non-Anthropic) analytic review requested.

# Fine-gap event F_a: flat sector, reference law, one-loop shift (C14 clause 3, route adjoint_overlap)

Paths: `R/` = `n1/research/overlap_adjoint_20261205/`, `C/` = `R/claude_c14_20261216/`. Tags: [R] proved, [N] numerical, [H] hypothesis/one-loop.

Gate (`C/review_codex_608_610/review.md@3d46451:121-123`):
G2 ⇐ F_a: Pr_{μ_c}{ker D=0, Nσ_min(D) ≥ a} ≥ ε (K=64/a);
F_a ⇐ ∃0<a<96, ε>0 ∀N: Pr_{μ_c}{ker D≠0} + E_{μ_c}#{quartets 0<v_l<a²/N²} ≤ 1−ε.

## 1. Flat sector [R]

Links U_{x,μ}=e^{iθ_μσ_3/N}, adjoint charges q∈{0,±1}, antiperiodic time (`R/overlap_toron_localized_event_dec16.md@e4588bf:27-48`, `C/lemma_G_components/lemma_G_components.md@3d46451:54-60`).
X(p)=Σ_μ(1−cos p_μ)−1+iγ·sin p, w:=Σ(1−cos p_μ)−1, s²:=Σsin²p_μ, R:=(w²+s²)^{1/2}.
D*D=Re D=(1+Re V)/2, Re V(p)=w/R ⇒ v(p)=(1+w/R)/2 = s²/(2R(R−w)) (w<0) (`R/overlap_mean_gap_dec16.md@e4588bf:80-130`).
Momenta: q=0: p∈((2Z+δ_{μ0})π)/N; q=±1: p∈((2Z+δ_{μ0})π ± 2θ_μ)/N.

(1.1) ∂(w/R)/∂w = s²/R³ ≥ 0, ∂(w/R)/∂(s²) = −w/(2R³) ≥ 0 on {w<0} ⇒ v nondecreasing in each |p_μ| on {w<0}.
(1.2) ⇒ Nσ_min(D_flat(θ)) = N·min{ sin(π/2N), v(p*)^{1/2} }, p*_0=d(2θ_0, π+2πZ)/N, p*_j=d(2θ_j, 2πZ)/N.
(1.3) ker D_flat ≠ 0 ⇔ p*=0 ⇔ 2θ_0∈π+2πZ, 2θ_j∈2πZ.
(1.4) a ≤ inf_N N sin(π/2N) = 96 sin(π/192) = 1.570726 ⇒ #{quartets 0<v<a²/N²}(θ) = 2·1{0 < Nv(p*)^{1/2} < a} (e_+ at p*, e_− at −p*, 4 states each).
(1.5) Nσ_min gauge invariant (spectral) ⇒ no Polyakov base point enters.
Checks [N] (`flat_check.out`): (1.2) vs full momentum scan N=8,12,16, 40 θ each: max err 6.0e-15; dense overlap on 4×4×4×2 flat links = (1.2) to 12 digits (4 θ incl. resonance → 0); (1.1) on 41⁴ grid: 0 violations; dense spectrum U vs U^g: 3.8e-15.

Cell [0,π/2]⁴ of ν: resonance corner θ=(π/2,0,0,0); ψ:=(π/2−θ_0,θ_1,θ_2,θ_3), δ=2ψ.
R_a := {θ: Nσ_min(D_flat(θ)) ≥ a}.
Small a: Nσ_min = N v(2ψ/N)^{1/2} = |ψ|(1+O(|ψ|²/N²)+O(|ψ|²)) ⇒ R_a^c ∩ cell ≈ {|ψ|<a, ψ≥0} (1/16 of 4-ball, vol π²a⁴/32).

## 2. ν(R_a^c) [N]

ν: density j(θ)B(θ)/Z̃, j=(Σ_μ N²sin²(θ_μ/N))^{-2}, B=e^{-2H_P}, plus exact quartic corner |θ|<8λ^{-1/4} (`C/reference_law/reference_law.md@3d46451:118-183`); λ=β+2κ_w, 2κ_w=236193.3 (`:38-59`); Z̃=6.845573, 6.847433, 6.847640, 6.847663 (N=96,288,864,2592; c14/nu `analyze_nu.out`); inputs `inputs/H_N*.npz`, `inputs/corner.npz` (sha256 = `C/reference_law/npz_sha256.txt`).
Quadrature: hyperspherical about the corner, exact radius r_a(ω) by bisection on (1.2); corner part bounded above by θ_s=0 (spatial angles only raise Nσ by (1.1)). Check ν(θ_0>π/3)=0.120528 (N=96), 0.120581 (N=2592) = `reference_law.md:205-225`.

Leading term: ν(R_a^c) ≈ (jB)(π/2,0,0,0)·π²a⁴/(32 Z̃) = 0.900·0.3084 a⁴/6.8456 = 0.0405 a⁴.

| a | ν(R_a^c) N=96 | N=2592 | corner ≤ | ν(R_a) | 2ν(R_a^c) | (1+(64/a)²)/ν(R_a) | (1+(64/a)²)/(1−2ν(R_a^c)) |
|---|---|---|---|---|---|---|---|
| 0.10 | 4.05e-6 | 4.05e-6 | 0 | 0.999996 | 8.1e-6 | 409603 | 409604 |
| 0.25 | 1.5798e-4 | 1.5798e-4 | 0 | 0.999842 | 3.16e-4 | 65547 | 65558 |
| 0.50 | 2.51727e-3 | 2.51735e-3 | 0 | 0.997483 | 5.035e-3 | 16426 | 16468 |
| 0.75 | 0.0128794 | 0.0128805 | 0 | 0.987121 | 0.025759 | 7378 | 7475 |
| 1.00 | 0.0427999 | 0.0428050 | 0 | 0.957200 | 0.085600 | 4280 | 4481 |
| 1.20 | 0.0978431 | 0.0978538 | 0 | 0.902157 | 0.195686 | 3154 | 3538 |
| 1.40 | 0.218091 | 0.218099 | 1.06e-2 | 0.771260 | 0.457480 | 2711 | 3854 |
| 1.50 | 0.313214 | 0.313216 | 9.32e-2 | 0.593562 | 0.812876 | 3069 | 9734 |
| 1.55 | 0.367954 | 0.367953 | 0.218 | 0.413969 | 1.172063 | 4121 | — |

(N=96 columns 4–8; N-variation ≤ 1.1e-5 relative to N=2592.) Angular 12 vs 16 nodes: identical to 8 digits at a=0.5,1.0; 3e-3 at a=1.5.
Pr_ν{ker≠0}=0 (1.3, measure zero).
Best a (flat sector, law ν): sufficient-condition route (#610) a=1.2, ε=1−2ν(R_a^c)=0.804, (1+K²)/ε=3538; direct F_a route a=1.4, ε=ν(R_a)=0.771, (1+K²)/ε=2711.

## 3. ν♯(R_a^c) [N]

ν♯ = θ_0 smeared by wrapped N(0,σ²) mod π, σ_N=0.0101, 0.0175, 0.0304, 0.0527 (N=96…2592), σ_N→∞ (`reference_law.md:231-263`, `:240`).
ν♯(R_a^c) = ∫dν(θ) Pr{θ_0+φ ∈ (π/2−L_a(θ_s), π/2+L_a(θ_s)) mod π}, L_a by bisection on (1.2); σ=∞: factor 2L_a/π. Corner: same quadrature as c14/nu `corner.py`, 16 Dirichlet frames/node, |θ_s| on one axis (abelian approximation of the corner, [H]); corner χ-mass 696.861449 = corner.npz.

| a | σ=0.0101 | σ_N (N=2592: 0.0527) | σ=0.3 | σ=1.0 | σ=∞ |
|---|---|---|---|---|---|
| 0.10 | 4e-6 | 4e-6 | 5e-6 | 0.003051 | 0.004162 |
| 0.50 | 0.002518 | 0.002534 | 0.003519 | 0.091619 | 0.117034 |
| 1.00 | 0.042799 | 0.043237 | 0.078293 | 0.304621 | 0.343050 |

(N=288, 864, 2592 agree to 1e-5.) σ=∞, a=1: 1−2ν♯(R_1^c)=0.314; a=0.5: 0.766.
Relevant law for σ_min: averaged holonomy (toron), not θ_P: first-order shift from non-zero modes vanishes (§4, (4.2)); `C/flat_distance/flat_distance.md@3d46451:117-125`. ν♯ column = worst case if θ_P were the relevant variable.

## 4. One-loop shift about flat θ ∈ R_a

Field: U_{x,μ} = e^{iA_μ(x)·T} e^{i(θ_μ/N)·2T_3}, A Gaussian, E a_μ(k)ā_ν(k) = (4/λ)[δ_{μν}/k̂² − (1−ξ)k̂_μk̂_ν/k̂⁴], k̂=2 sin(k/2); torons (k=0 Cartan) excluded. Channels: A_3 (neutral, k∈2πZ⁴/N∖0), B=(A_1+iA_2)/√2 (charge −1, k∈(2πZ−2θ)/N).

(4.1) X(U)=X_0+εX_1+ε²X_2; Re V to second order (Daleckii–Krein); lowest level of D*D at flat θ: span{e_+(p*), e_−(−p*)}⊗C⁴ (8 states).
(4.2) First order: ⟨e_±|X_1|e_±⟩ ∝ A(k=0) Cartan only ⇒ 0 after toron removal.
(4.3) Second order on the 8-dim space: W_± (4×4 spin), coupling κ (only B·B pairs, k+k'=−2p*). Levels (Re V units): δ ∓ s', δ=tr W_+/4, s'² = [tr W_0² + tr κκ†]/4, each 4-fold.
(4.4) Δv = Δ(Re V)/2 ⇒ Δ(Nσ) = Nδ/(4v^{1/2}) ∓ Ns'/(4v^{1/2}), Δlog(Nσ) = δ/(4v) ∓ ….
Validation [N] (`val_oneloop.out`): dense overlap 4×4×4×2, θ=(0.5,0.3,0.2,0.1), few-mode field: predicted (v−v_0)/ε² = −0.06147411, 0.00283173; exact ε=0.04, 0.02, 0.01, 0.005: −0.06071968/0.00246913, −0.06116696/0.00263572, −0.06133829/0.00273009, −0.06141066/0.00278001 (difference halves with ε); quartet spread ≤ 5.6e-15.
Symmetric reduction (θ_s=0, signed-permutation orbits, group-averaged E[W]) vs full grid N=8: equal to 10 digits (`check_sym.out`).

Results (`sc_N*.out`), θ=((π−δ_0)/2,0,0,0), all × 1/λ:

| δ_0 | Nσ_flat | λE Δlog(Nσ) Feynman, N=8/16/32/64/96 | λE Δlog(Nσ)+(3/π²)log N (N=96) F / L | λ sd(Δ(Nσ)) | λ (N/4√v)(E s'²)^{1/2} |
|---|---|---|---|---|---|
| 0.2 | 0.1000 | 1.3916/1.1899/0.9820/0.7720/0.6489 | 2.0363 / 2.2936 | 0.1909 | 0.2560 |
| 1.0 | 0.5000 | 1.3424/1.1393/0.9306/0.7203/0.5971 | 1.9845 / 2.3425 | 0.2943 | 0.3153 |
| 2.0 | 1.0000 | 0.7608/0.5327/0.3163/0.1037/−0.0200 | 1.3674 / 2.7029 | 1.4462 | 0.7610 |

Local slopes d(λEΔlog v)/dlog N, N=64→96: −0.6073 (δ_0=0.2), −0.6077 (1.0), −0.6100 (2.0), Feynman and Landau equal to 4 digits; −6/π² = −0.6079.
(4.5) ⇒ [N] λ E Δlog(Nσ_min) = −(3/π²) log N + c_ξ(θ) + O(N^{-2}), c_1 = 2.036, 1.985, 1.367; c_0 = 2.294, 2.343, 2.703 (δ_0=0.2, 1.0, 2.0).
(4.6) λ sd and λ s'_rms converge in N (N=64→96 change < 1e-4): no IR log, no √N/perimeter growth; order λ^{-1}, not λ^{-1/2}.
(4.7) c_1 ≠ c_0: mean gauge dependent at O(1/λ); log coefficient gauge independent. [H] difference = O(1/λ) reparametrization of the toron coordinate θ̄.
(4.8) [H] −(3/π²)log N = first term of log(λ_IR/λ_UV), λ_IR=λ−(3/π²)log N (SU(2) N=1: β-running (3/π²)log N, `reference_law.md:59`); mass/g² RG invariant.

One-loop law of the event:
Nσ_min(U) = Nσ_flat(θ̄)·[1 + (c(θ̄) − (3/π²)log N)/λ] + O_p(λ^{-1}),
E#{quartets 0<v<a²/N²} = 2ν(R^c_{a(1+r)}), |r| ≤ (2.7 + 0.304 log N)/λ + O_p(λ^{-1}).
λ = 2κ_w + β_N ≥ 236193: |r| ≤ 4.1e-5 for N ≤ 10^{10}; change of 2ν(R_a^c) at a ≤ 1.2 < 1e-4 (§2 table slope).
[H] uniform in N on β_N iff (3/π²)log N/λ_N bounded away from 1; λ_N = 2κ_w + (3/π²)log N + (1/π²)log log N + β_* ⇒ RG form Nσ ∝ (2κ_w + (1/π²)log log N + β_*)/λ_N → 0 only for log N ≳ (π²/3)·2κ_w ≈ 7.8·10⁵; on β = 4log N/K_0: ratio ≥ 1 − 3K_0/(4π²) uniformly.

## 5. Status

[R]: (1.1)–(1.5); Pr_ν{ker≠0}=0.
[N]: §2 table (ν), §3 (ν♯), (4.5)–(4.6).
[H]: law of θ̄ under μ_c equals ν (reference_law.md); one-loop law §4; (4.7)–(4.8).
F_a under one-loop law: a=1.2, ε=0.80 (route #610), ε=0.90 (direct); under ν♯, σ ∈ {0.0101, σ_N, 0.3, 1, ∞}: a=1, ε ≥ 0.31 (route #610), ε ≥ 0.65 (direct).

Remaining lemma (sufficient for F_a, direct route; θ̄(U) := toron / averaged holonomy coordinate of `C/flat_distance/flat_distance.md@3d46451:117-125`):
(L1) Pr_{μ_c}{ Nσ_min(D(U)) ≥ Nσ_min(D_flat(θ̄(U))) − ηa } ≥ 1 − η_1,
(L2) Pr_{μ_c}{θ̄(U) ∈ A} ≤ C_ν ν(A) + η_2, A = R^c_{(1+η)a},
⇒ Pr_{μ_c}{ker D=0, Nσ_min ≥ a} ≥ 1 − η_1 − η_2 − C_ν ν(R^c_{(1+η)a}).
a=1.2, η=0.1, η_1=η_2=0.05, C_ν=2: ν(R^c_{1.32}) ≤ ν(R^c_{1.4}) = 0.218 ⇒ ε ≥ 0.464, K=64/1.2.
One-loop content of L1: |Nσ_min − Nσ_flat(θ̄)| = O(λ^{-1})·(1 + log N), §4.

Clause-1 comparison (`C/coarse_overlap_comparison.md@3d46451:20, 114-124, 180-184`):
Π_t(X)=1_{X*X≤t²}, k(t)=rank Π_t(D) ⇒ #{quartets 0<v<a²/N²} = (k(a/N) − dim ker D)/4 (strict vs ≤ at v=a²/N² aside). Same spectral object.
Clause 1: k(t) under μ_0 (density ∝ Pf(CD)), window max(t_a,t_b) ≤ t ≤ √(εδ)/(16ℓ) (`:182`); F_a: k(a/N) under μ_c (density p_c = (1−x_c)^{n_c/2}Pf(CL_c), `C/clause3_normalization.md@3d46451:24-37`).
Flat resonance: μ_0 (massless, e^{L_A} ∼ d⁴) suppresses it, μ_c (top law, L_A+L_T const, `reference_law.md:61-116`) does not ⇒ ν(R_a^c) above is the μ_c quantity; a μ_0 bound on k(a/N) does not transfer without sup p_c/p_0 on R_a^c.

## 6. Replay

Directory `/private/tmp/claude-501/s/778581959142/scratchpad/c14/Fa/`; every run `python3 -I -B -W ignore` single-thread via `guard.sh` (RSS watchdog: kill at 900 MB / 115 s; `ulimit -v` rejected by macOS setrlimit).

| command | time | peak RSS |
|---|---|---|
| flat_check.py | 13.0 s | 656 MB |
| val_oneloop.py | 10.4 s | 311 MB |
| check_sym.py | 0.4 s | 159 MB |
| run_scaling.py N (N=8…64) | ≤ 52 s | ≤ 229 MB |
| run_scaling.py 96 1 δ_0 (δ_0=0.2, 1.0, 2.0, separate runs) | 84–85 s | ≤ 477 MB |
| nu_Ra.py N ball (N=288, 864, 2592) | 7.8 s | 290 MB |
| nu_sharp.py N (N=288, 864, 2592) | 19 s | 107 MB |

nu_Ra.py at N=96: output `nu_Ra_96_ball.out` (7.9 s, 291 MB) from the restructured script; earlier unstructured versions (one N=96 dense-grid ball run, one N=96 smeared run) exceeded 1 GB and were killed; smeared law moved to nu_sharp.py (streaming, N ≥ 288). Do not rerun N=96 variants.
`./replay.sh` (REPLAY_LIST env) reruns into `replay/` and compares outputs modulo timing fields: flat_check, val_oneloop, check_sym, sc_N24, nu_Ra_288_ball, nu_sharp_288 identical.
Debug scripts (vertex/toy checks used for (4.1)): dbg1.py, dbg2.py, dbg3.py, speed.py.
