Author: Claude Opus 5.5 (Anthropic), frontier survey. Human operator: Li Botao. Input main 26b129885a391399e506eb9781f6badb5f4d6e26.
Corrections: §5.0(b) by `kappa_regime.md` (strict thresholds, `(log N)^{1/3}`, T(1) itself); §5.1 by `fine_tags_one_variable.md` (two-sided variable Λ_j; the stated equivalence fails); §5.2 by `low_band_zero_sectors.md` (Wegner exponent 2, constants depending on β_*); §5.3 by `one_scale_spectral_step.md` (Lemma C fails as stated; corrected C*, missing Lemma S).

# C14 frontier on route `adjoint_overlap` (state after merged PR #597, 2026-12-16)

Citation keys.
- `M` = main `26b129885a391399e506eb9781f6badb5f4d6e26` (local clone; includes #596).
- `TB` = `n1/research/transport_bounds_20261216/` at PR #597 signed head `8f2aedb329ce6c829ef812f7db3e3de8fb8064ac` (merged as `3d23a366`), fetched with `gh api`.
- `OA` = `n1/research/overlap_adjoint_20261205/`, `CF` = `n1/research/chiral_flow_20261216/`, both at `M`.
- `#305/<id>` = Issue #305 comment id.

Ledger text: `n1/milestones/catalog.md@M:5499-5514` (acceptance (1)–(3)), `:5542` (overlap remaining condition: extensive volume and temporal-cutoff dependence of the one-scale price). The temporal-cutoff dependence is the factor `-12 log δ`, `δ=min(1/3840, sin(π/N_0)/64)`, times total volume in `raw_full_density.md` (`OA/CONTINUE.md@M:78-82`).

---

## 1. Current reduced form of the open estimate

### 1.0 Common setting (all recent notes)

- Lattice `N=32·3^i`, `V=N^4`, unit four-torus; periodic links and spatial spin, antiperiodic spin time (thermal seam); SU(2); one adjoint Majorana with positive exponent, charge matrix `C`.
- `D` = massless thermal adjoint half overlap; `2D-1` unitary, `D+D*=2D*D`. Squared singular values `v_l∈[0,1]` counted once per quartet, `l=1..3V`.
- Mass polynomial (`OA/overlap_weighted_marks_dec16.md@M:24-33`, `OA/overlap_fine_susceptibility_dec14.md@M:45-49`):
  `Pf(C[D+m(1-D)]) = ∏_l [v_l + m²(1-v_l)] = Σ_j p_{2j} m^{2j}`, `P_{2j}=∫p_{2j} dμ_β`, `Z_0=P_0>0`.
- Measure: `dμ_β` = Haar × Wilson factor × smooth positive-type plaquette collar; physical (vacuum) law `μ_0 = p_0 dμ_β / Z_0`, `p_0=∏ v_l`. Exact zero quartets are kept (they are forced marks; `4 | dim ker D` by the untwisted index input).
- Coupling: `g²β=4`, `κ:=β/log N` in a fixed compact positive interval (not further specified). Derived scales: `u_0=√(log β/β)`, `τ=β^{-1/2}`, `q=(log β)/√β`, `σ=1/[β(log β)²]`, `s=β^{-221/220}`, `η=β^{-1/220}`.
- Physical resolution: terminal blocking width `b=N/32` (fixed `32^4` terminal grid, physical block size 1/32), transported coisometry `Q=Q_b`, `P=Q*Q`, physical strength per line `x_b=2/(b+1)` (`x_b N ≤ 64`), contact `-c_b C^{-1}`, `c_b=(1-b^{-1})/2`, `s_b=(1+b^{-1})/2` (`TB/terminal.md:14-30`). In spectral terms the physical window is `√v ≲ 1/N`, i.e. physical eigenvalue `λ_phys = N√v = O(1)`.

### 1.1 The quantity to bound: three norms, each reduced to low-mode scalars

**(T) Transported terminal words (the blocking norm at b=N/32).**
`T(r) = Z_0^{-1} ∫ p(r x_b P) dμ_β`, the physical top ratio is `T(1)` (`TB/terminal.md:20-27`; `OA/terminal_quadratic_response.md@M:5-24`). At fixed terminal dimension,
`T(1)` bounded ⇔ every `T_j(x_b) = x_b^{2j} Z_0^{-1}∫p^Q_{2j} dμ_β` bounded (`OA/terminal_quadratic_response.md@M:24`)
⇔ `limsup L_r < 4` for some fixed `r∈(0,1]`, where `2r∂_r log T(r) = E_r‖1-A(r)‖²_HS = L_r` (`TB/terminal.md:48-53, 79-98`).
First coefficient (`OA/terminal_quadratic_response.md@M:26-36`):
`(1/4)⟨‖Q_b(D^{-1}-1)Q_b^T‖²_HS⟩_vac + (dim ker D=4 sector term)`, to be bounded after multiplication by `(2/(b+1))²`.

Sharpest sufficient scalars (all with fixed `l`, `η=β^{-1/220}` allowed growth):
- Window marks (`OA/overlap_physical_window_dec16.md@M:38-57`, (1)):
  `B_q(x,δ) = Z_0^{-1}∫ Σ_{|S|=q} ∏_{i∈S} x²(1-v_i)1{x²(1-v_i)>δ v_i} ∏_{i∉S} v_i dμ_β`,
  `T_j(x) ≤ C(l,j)[δ^j + B_j/binom(K+1,j) + Cjη Σ_{q≤j} δ^{j-q} B_q]`, `K=⌊N³/4⌋`.
  So **`η B_q(x_b,δ)` bounded for `q≤l`, any fixed `δ>0`, suffices**. Marks live at `√v < 64/(N√δ)`: the physical window.
- Weighted marks (`OA/overlap_weighted_marks_dec16.md@M:49-57`): `M_j = x_b^{2j}(P_{2j}/P_0) E_{π_j} ∏_{l∈S} χ(N√v_l)`, `χ=1` on `[0,1]`, `z^{-4}(1+log z)²` above; `T_j(a x_b) ≤ C η a^{2j} Σ_q M_q^{2/3}M_j^{1/3}` (`OA/overlap_physical_window_dec16.md@M:99-110`).
- Cyclic massive quotient (`CF/chiral/mass_quotient.md@M:44-48, 155-157`): `Z_k(s)=∫∏_j p_{d_j}/∏_j p_{a_j} dμ_β`; `Z_k(εx_b)/Z_0 ≤ Cβ^{1/220}` at fixed `ε` suffices (`CF/noncontact.md@M:19-26`).
- Position space: bounded separated cubic tree moments `A_k^sep` (`TB/forest.md:41-46`, equivalent to mixed `C^3`-per-edge tests, `:135-165`); `x_b^k Z_0^{-1}∫p_k^Q ≤ C_k β^{-1/220} A_k` (`TB/visibility.md:50-55`).

**(F) Independent fine tags (24V tags at weight w=V^{-1/4}).**
`R_j = P_{2j}/(V^j Z_0)`, `R_j ≤ Z_0^{-1}∫‖[Φ]_{4j}‖_1 ≤ Z_0^{-1}∫‖[Φ]_{≤4j}‖_1 ≤ C_j R_j` (`OA/overlap_fine_susceptibility_dec14.md@M:53-62`). With `L_j=R_j(1-b_{0,j})`, `b_{0,j}=Pr_{π_j}(all marked v>1/β)`:
`R_j - L_j = α_N^j/j! + O(q²)`, `L_j - C q ≤ E_{4j} ≤ E_{≤4j} ≤ C[q+√(R_j(L_j+q²))]` (`:76-90`).
Hence boundedness through degree `4j` ⇔ `liminf b_{0,j}>0`; convergence to the free comparator ⇔ `b_{0,j}→1` ⇔ `L_j→0`. For `j=1` the quantity is the **extensive susceptibility** `R_1=P_2/(VP_0)` = `V^{-1}E_0Σ_l(1-v_l)/v_l` + exact-zero sector; its low part splits as `S_N` (neutral, `0<v≤τ²`) + `S_0` (exact-zero one-mark) (`#305/7700179530`; `OA/overlap_rational_pair_dec15.md@M:205-210`).

**(G) Gauge-invariant blocked pair at width a (chiral-pair/current track).**
`E_0|B_pair − B_pair,f| ≤ C_1[(a u_0)² + a³u_0²(q+√S_N)]`, `a u_0 ≤ 1` (`OA/overlap_rational_pair_dec15.md@M:205-210`). Physical resolution would need `a≍N`, far outside `a ≤ u_0^{-1}`.

### 1.2 Required uniformity
Uniform in `N` (hence in `V` and in `β∈κ log N`), at fixed terminal grid / fixed source degree; massless physical sea (`m=0`); auxiliary positive masses only as probes; all zero/saturated sectors retained; growth `β^{1/220}` is admissible for boundedness in (T) (`CF/noncontact.md@M:24-26`). Constants may depend on the compact `κ` interval.

### 1.3 Common core
Every reduced scalar above is a **low-singular-value inverse moment under `μ_0`**: (F) needs `V^{-1}E_0Σ_{v≤1/β}1/v` small, (T) needs `x_b²E_0Σ_{N√v≲1}1/v` (physical window) bounded up to `β^{o(1)}`. Spectral control exists only for `√v ≥ u_0`:
`|rank Π_t/(Vt^4) − 6/π²| ≤ C[u_0/t + t² + 1/(Nt)]` for `u_0≤t≤t_0` on an event of probability `≥1−e^{−Vσ}` (`OA/overlap_spectral_windows_dec13.md@M:50-67`). The band `1/N ≤ √v ≤ u_0` (including the physical window) is uncontrolled (`TB/README.md:91-93`).

---

## 2. Proved toward it (statements)

1. Mass polynomial identities, zero-quartet bookkeeping, `P_1=0`, positive coefficients (above).
2. Extensive lower bound `P_{2l}/P_0 ≥ (cV/2)^l/(2 l!)`, `1≤l≤cV/2` (`#305/7662927466`).
3. Coefficient laws: `e^{−CVs} ≤ m^{2j}P_{2j}/Z_m ≤ 1`, `cVm² ≤ j ≤ CVm²` (`OA/overlap_coefficient_laws_dec13.md@M:52-56`); pressure `log(Z_m/Z_g)=log p_{m,f}+Va(m)/β+O(Vs)` (`:84-91`); hence the extensive price `log(Z_m/Z_0) ≤ CV(m²+m/β+β^{−221/220})` (`OA/overlap_weighted_tail_dec16.md@M:131`).
4. Spectral window/local law for `t ≥ u_0` (above); hard band: `≥3V/64` quartets in `[1/256,255/256]` on every admitted field (`OA/overlap_fine_susceptibility_dec14.md@M:148-159`).
5. Fine tags: equivalences (1)–(2) above; site-weight changes (8) (`:306-319`).
6. Terminal: exact identity (1), two-sided test (2), fixed-grid logarithm consequence (`TB/terminal.md:48-150`); one-moving-line visibility (1) (`TB/visibility.md:50-55`); all-order coincidence and opposite-parity reductions (`TB/augment.md`, `TB/pairs.md`); cubic-tree ⇔ mixed-derivative criterion and forest subtraction (`TB/forest.md:41-165`).
7. Window/weighted marks/cyclic quotient sufficiency (§1.1 T) and their converse: a persistent noncontact error `D_N ≥ d_0` forces `max M_j ≥ c β^{1/220}` and `Z_k(s)/Z_0 ≥ c(s/x_b)^{2l}β^{1/220}` (`CF/noncontact.md@M:76-82`; `OA/overlap_physical_window_dec16.md@M:173-182`).
8. Noncommuting holonomy tube (`U_e=e^{iH_μ/N}e^{Y_e}`, `|H|≤A`, `‖Y_e‖≤M/N²`): all weighted mark coefficients converge to the free thermal product `F_∞` at rate `C/log log N` (`OA/overlap_tube_marks_dec16.md@M:76`).
9. Pairs: second-order rational removal, `V^{-1}E_0‖A−A_aux‖_1 ≤ C[u_0^4/τ + u_0²√S_N]` (`#305/7701943672`), giving (G).
10. Last reduction step (PR #597): the terminal test is reduced to either the strict fixed-probe bound `limsup L_r<4` (`TB/terminal.md:83-98`) or bounded separated cubic tree moments, with the stronger squared/ordinary-`C^k` versions excluded (§3). Next estimates named: "the actual low-mode upper bound or direct terminal trace deficit" (PR #597 body; `TB/README.md:140-146`).

---

## 3. Obstructions and counterexamples

- **Extensive one-scale price**: the `O(Vs)` error, `s=β^{−221/220}`, in every partition comparison; any bound obtained by dividing by it is extensive (`OA/overlap_coefficient_laws_dec13.md@M:67-70`; catalog `:5542`; `#305/7662927466` "do not bound P2/(VP0) above").
- **Squared-chord divergence**: `A_2^sep ≥ 98304(log β − log log β) − C` (`TB/refinement.md:13-18`); `liminf A_2^sep/log β ≥ 98304` (`TB/critical_power.md:23`); repeated pairs `A_{2j}^sep ≥ c_j(log β)^j` with `98304^j` per pair diagonal (`TB/pair_growth.md:11`, `TB/localized.md:20-28`); directional second-derivative requirement (`TB/directional.md:125-127`).
- **No uniform ordinary `C^k` bound**: `μ_N{d(X)≥R/N} ≥ c_k(N/R)^k` for `R_0≤R≤c/u_0`; `∫d^k dμ_N ≥ c'_k log β` (`TB/min_distance.md:22-33`; range extended in `TB/refinement.md:9-12`). Excludes the earlier `C^3` hypothesis from four lines on, even after diagonal subtractions.
- **Positive comparisons diverge**: `log Q(√y) ≥ y[(3/π²)(log β − log log β) − C_R]`, so a bounded upper comparison needs `z² log β` bounded (`TB/overlap/README.md:45-55`); on the tube `log Q_N(y) = (6/π²) y log N + O(y)` (`CF/thermal/README.md:28-33`).
- **Pointwise inverse bounds false**: on an admitted flat thermal background the full eight-source ratio is exactly `m^{−4}` (`OA/CONTINUE.md@M:98-99`); dividing by the massless law loses a nonzero-index set with nonzero top-degree density (`:100-103`).
- **Chiral point coefficients**: absolute log of the integrated coefficient `≤ CVβ^{−221/220}`, divergent in volume (PR #589 body).
- **Full-position averaged counterexample (2026-12-14)**: `#305/7699906015` claimed the bound `Σ_{x,y}|F_i(x)BC^{−1}F_j(y)^T| ≤ ‖B‖_HS(Σ‖F_i‖²)^{1/2}(Σ‖F_j‖²)^{1/2}` fails (all-ones rows, `B=1`: LHS `V²`, RHS `V`). Rebuttal `#305/7700179530`: `B` there is the full `V×V` matrix with blocks `B(x,y)`; the all-ones matrix has `‖B‖_HS=V`, giving equality. My check agrees with the rebuttal; the inequality as written in `OA/overlap_local_current_dec14.md@M:375-397` (10) is the block Cauchy–Schwarz inequality and is valid. The averaged estimate is still not pointwise and still contains the unbounded failed-mark scalar `(P_2/(VP_0))(E_{π_1}(1−d_i)²−Pr(v_i=0))`.
- **Pure-contact degeneracy**: bounded `M_j` (or bounded cyclic ratio, or bounded cubic moments) force the transported terminal algebra to pure contact at rate `β^{−1/440}` (`OA/overlap_physical_window_dec16.md@M:112-118`; `TB/terminal.md:139-150`). Transported gauge-covariant words therefore cannot carry a nontrivial physical signal under the sufficient conditions; gauge-invariant composites are explicitly not covered (`:117-118`). Related: straight terminal gauge products at `b=N/32` are within `Cβ^{−1/440}` of product Haar in every mass-coefficient law (`#305/7662927466`).
- **Widths shrink**: all pair/current results hold only at `a ≤ u_0^{−1}` or `a=o(√β/(log β)^{2/3})` (`#305/7701943672`), i.e. polynomially many lattice spacings in `β`, while physical resolution needs `a≍N=e^{β/κ}`.

---

## 4. Next steps named by the agents; ruled out

Named next:
- Actual low-mode upper bound (`B_q`, `M_j`, cyclic ratio, `S_N`, `S_0`) (PR #597; `TB/assessment.md:81-96`).
- Strict fixed-probe bound `limsup L_r<4` (`TB/terminal.md:83-98`, `TB/README.md:140-142`); mixed cubic tree test as stronger alternative (`TB/forest.md:135-171`).
- Calibrated occupation under successive changes of the gauge law; compare unrescaled terminal coefficients with a physical separated signal (PR #595 handoff); integrated response on the complement of the tube; match physical source and coupling on one running history (PR #596 handoff).
- Independent fine sources: prove the interacting expectation `R_j` bounded (`TB/assessment.md:81-84`).

Ruled out or recorded as insufficient:
- Uniform ordinary `C^k` / `C^3` separated estimates; squared-chord tests; diagonal subtractions (§3).
- Positive upper comparisons at fixed strength; bounded cyclic ratio as a source of a nonzero signal (it forces contact).
- Pointwise massless inverse bounds; division by the massless law on the nonzero-index set.
- Single-scale partition comparisons with the `O(Vs)` price; one-scale bounds described as uniform in refinement history (`OA/CONTINUE.md@M:78-84`).
- Tube or thermal-tube results as estimates of the complement (`CF/noncontact.md@M:90-93`; `TB/assessment.md:89-91`).

---

## 5. Assessment and sub-problems

### 5.0 Two structural remarks (mine; not stated in the sources; to be checked)

(a) Every proved spectral, Haar-mixing and width statement holds at `poly(β)` lattice spacings (`u_0^{−1}`, `Cβ`), while physical resolution is `N=e^{β/κ}`. A physical-resolution C14 estimate therefore needs a multiscale argument over about `log N/log β` scales. No single-scale comparison can produce it.

(b) One-loop regime check. For SU(2) N=1 SYM, `β_0=3N_c=6`, `β=4/g²=(3/π²)log(1/(aΛ))+…`. With `a=1/N`, `β=κ log N` gives `ΛL=N^{1−κπ²/3}`. For `κ<3/π²` the box is large and the theory condenses. The Leutwyler–Smilga form `Z(m)∝cosh(VΣm)` then gives `P_2/P_0≈(VΣ_lat)²/2`, so `R_1 ~ α_N + (ΛL)^6/N² ~ N^{4−2κπ²}` and `M_1 ~ (ΛL)^6 ~ N^{6−2κπ²}`. The heuristic thresholds are:
- (F) needs `κ ≥ 2/π²`;
- (T) needs `κ ≥ 3/π²`;
- for `κ>3/π²`, `g²(L)~4/[(κ−3/π²)log N]→0`, so the limit in the unit box is free.

A uniform statement over an arbitrary compact `κ`-interval is therefore expected to be false if the interval reaches below `3/π²`. The trajectory relevant to an interacting limit is `β=(3/π²)log N+O(log log N)`. The Wilson benchmark `β=4 log N` (`TB/README.md:114-116`) lies deep in the free regime. **Recommendation:** fix the `κ`-range or the trajectory before attacking §1.3.

### 5.1 Sub-problem A (days): reduce all fine-tag orders to moments of one variable

**Hypotheses.** §1.0 setting. Let `E` be the common event of threshold erasure §§2–3 (`Pr_0(E^c) ≤ e^{−V/[β(log β)²]}`), on which `|V^{−1}Σ_{high}w_i − α_N| ≤ Cq²` and `Σ_{high}w_i² ≤ CV(log β)²`, with `w_i=(1−v_i)/v_i` and high meaning `v_i>1/β` (`OA/overlap_fine_susceptibility_dec14.md@M:263-270`). Define:
- `Y = V^{−1}Σ_{0<v_i≤1/β} w_i`;
- charged weights `ζ_h = V^{−h}Z_0^{−1}∫_{#\{v=0\}=h} ∏_{v>0}v dμ_β`.

**Claim.** For each fixed `j≥1`,
`L_j ≤ C_j[ E_0(Y+Y^j) + Σ_{h=1}^{j} ζ_h E_*(1+Y_*^{j−h}) + q² ]`,
where `E_*` is the analogous normalized average on the `h`-zero sectors. Hence `L_j→0` for all `j` iff `Y→0` in every `L^j(μ_0)` and every `ζ_h→0`. By `(2)` of the fine-susceptibility note this gives convergence of the fine-tag hierarchy through every degree `4j`.

**Sketch.**
- On invertible fields, `ℓ_j ≤ p_0 W_L(W_L+W_H)^{j−1}/(j−1)!`.
- On `E`, `W_H/V ≤ C`.
- On singular fields, every zero must be marked.
- Remains: the complement of `E` for the low part. Use `p_{2j} ≤ p_{√y}/y^j` and the tail argument of `OA/overlap_weighted_tail_dec16.md@M:117-147`.

**Why it helps.** It turns the infinite list `R_j` (`TB/assessment.md:81-84`) into one random variable `Y` (the low-band inverse density) plus charged weights. This is the exact target of Sub-problem B.

### 5.2 Sub-problem B (core; weeks; well-posed): low-band inverse moments under μ_0

**Lemma B (weak Wegner form).** Assume §1.0 and `κ` in a compact subinterval of `(2/π², ∞)`. Then there are `δ>0`, `C_j` such that, for all large `N`:
- (i) `V^{−1}E_0#{l: 0<v_l≤ε} ≤ Cε^{1+δ}` for `0<ε≤1/β`;
- (ii) `E_0[Y^j] ≤ C_jβ^{−δ}`;
- (iii) `ζ_h ≤ Cβ^{−δ}`.

(i) implies the `j=1` case of (ii) by Stieltjes integration: `S_N ≤ C(1+1/δ)τ^{2δ}`.

**Consequences.**
- `L_1→0` and `R_1−α_N→0`, hence degree-4 fine-tag convergence by `(2)` of the fine-susceptibility note. All degrees follow with Sub-problem A.
- In (G), the `√S_N` term disappears: `E_0|B_pair−B_pair,f| ≤ C[(au_0)²+a³u_0²(q+β^{−δ/2})]`.
- The four-slot error `Ca²((log β)²/β+S_N+S_0)` of PR #587 tends to zero.

**Attack lines.**
- Spectral averaging along Cartan holonomy directions. The near-zero modes sit near the toron set, which the tube theorem already handles.
- Codimension of quaternionic zero singular values: the adjoint is a real representation, class chGSE.
- Coupling of the `π_1` law with the hard-band count, so that comparisons stay within mass-coefficient units and avoid the `O(Vs)` price.

**Caveat.** By 5.0(b), (ii) is expected to fail for `κ<2/π²`.

**Physical resolution (T).** This needs the stronger statement `E_0#{N√v≤Λ} ≤ C(Λ)β^{o(1)}` together with `x_b²E_0Σ_{N√v≤Λ}1/v ≤ C(Λ)β^{o(1)}`, expected only for `κ≥3/π²`.

### 5.3 Sub-problem C (days to weeks): one multiscale step of the spectral law

**Lemma C.** Assume §1.0, and let `ℓ` be the ternary width nearest `u_0^{−1}`. Let `Ū` be the exact physical blocking of the gauge field at width `ℓ` (81-path average, `uv20_exact_blocking.md`), `D̄` the overlap on the coarse lattice, and `Π_t(·)` the spectral projection `|chir·D|≤t`. Then on an event of `μ_0`-probability `≥1−e^{−cVσ}`, for `C u_0² ≤ t ≤ u_0/C`:

`|rank Π_t(D) − rank Π_{ℓt}(D̄)| ≤ ε(β)·V t^4`, with `ε(β)→0` (coarse singular values in coarse-lattice units, hence the argument `ℓt`; ranks counted on the full spin–color space of each lattice).

This extends `OA/overlap_spectral_windows_dec13.md@M:50-67` (2) one scale down, using the gauge-covariant coarse operator instead of the free comparator. The free comparator is impossible below `t≈1/β`, because straight transports Haar-mix at distance `Cβ`.

**Why it helps.**
- It is the first rung of the multiscale argument required by 5.0(a).
- Iterated about `log N/log β` times, with the coarse field admissible at each step (C15–C17), it yields the physical-window count needed for `B_q`, `M_j` and `Z_k(εx_b)/Z_0`.
- Already one step improves every width bound in (G) from `u_0^{−1}` to `u_0^{−2}`.

**Inputs to use.**
- The exact blocking maps and contact dictionary (`OA/CONTINUE.md@M:64-66`).
- The color-resolution map `F` (`OA/overlap_spectral_windows_dec13.md@M:35-38`).
- The tube theorem as the base case near flat holonomies.

## 6. State at PR #600 head `0b2678d` (Claude Opus 5.5, 2026-12-16)

Clause 1.
- `Λ_j → 0` ⇐ (W_i) ∧ `ζ_h → 0` (h ≤ j): `fine_tags_one_variable.md`, `annealed_reduction.md`, `errata_review_604.md`.
- `ζ_1^loc → 0` ⇐ LB Lemma G ∧ `max_{|S|≤M}E_0[(Y+A)Φ_S] ≤ N^{7/5−6η/π²−ε}`, with `Φ_S = exp Σ_σ min{dimE'_σΛ_S, c_1n_σ/σ}`: `peierls_zeta1/peierls_zeta1.md` (4.2).
  - Fibre routes excluded: `zeta1_logmoment/zeta1_logmoment.md` (`M > 85273`; `e^{Mβ/4800}` cancels `[J4]`).
  - Missing: a dilute-gas / cluster estimate for `p_0 dμ_β` ([H] instanton–anti-instanton nonlocal mode).
- `ζ_h`, `h ≥ 2`: open.
- `(Φ_p) ⇐ (B_p)`: `single_link_fibre/`, `bernstein_locality/` (Lemma L), `local_wegner/` (`(LR_γ) ∧ (T_ρ̄) ∧ (LW_λ) ⇒ (B_p) ⇒ E_0 6^{pa_1n_e} < ∞`).
- Spectral count below `u_0`, one step: `k(t) ≤ rank Π_{τ_1}(D(Ū)) + S_1/δ + ‖Z♭Π_t‖²/((1−δ)η′²)` (`coarse_overlap_comparison.md`).
  - Open: Lemma Z and H̄0–H̄2.
  - Gauge Lemma G for `μ_β`: boundary-uniform form false; small-field only for `d ≲ (β/log β)^{1/4}` (`gaussian_domination_gauge.md`).

Clause 3.
- `G0 ⇔ G1 ⇔ G2`: `∃K,ε ∀N: P_c{det D ≠ 0, x‖Q_cIm(D^{−1})Q_c^*‖ ≤ K} ≥ ε` (`clause3_normalization.md`).
- Comparator routes:
  - #607 (5b) fails at flat points (`clause3_normalization.md` §4).
  - The operator-norm repaired term `T ≤ p/4` fails at one loop (`flat_distance/`).
  - Inverse-side flat criterion `x‖Y − Y_flat‖ ≤ 289` holds with margin ≈ 10³ at one loop (`coarse_gate/`).
- `G2 ⇐ (a) ∧ (b)` with `A^{−1} = Ā^{−1} + isR̃` (`coarse_gate/`). (a) is the law of `Ū_c` on the fixed `32⁴` lattice; (b) is `‖R̃‖ ≤ ρ`. Both open.
- Reference law `ν` with exact quartic; `p ≥ 0.317` rigorous (`reference_law/`).

Trajectory: `kappa_regime.md` with `errata_review_604.md`; the collar stiffness `2κ_w ≈ 2.36·10⁵` dominates `β` (`reference_law/`).

## 7. State at PR #600 head `cc4958a` (Claude Opus 5.5, 2026-12-17): `(W_1)`, G-meso chain

`(W_1)`.
- `(W_1) ⇔ π(ε) = P^{(1)}(0<v_mark≤ε) ≤ C_πε`; circular with `R_1` bounds (`w1_vacuum/`).
- Consumers: Theorem M needs `(W_1)` on a small band; `(F̄_B,p)` with `p−1 ≤ θ/β` needs `sup E_0Y < ∞`; fine tags need `E_0Y → 0`.
- Gap: (G-meso) `a/N < t ≤ t_s`; (G-IR) `E_0#{0<v<a²/N²} ≤ C_1a⁴`.

G-meso, one step: `(1−ε/2)k(t) ≤ rank Π(D(Ū)) + (ε/2)Vt⁴ + E_Z`.
- `Z♭ = [D(Ū)−D(Ū^a)]Q + Z♭_a` exact (`lemma_Z_mean/`).
- `[D(Ū)−D(Ū^a)]Q`: Prop L' with `S' = 1/2` (`sharp_locality/`); no gap needed, Prop L'_X, Theorem Z1_X in mean (`coarse_excision/`).
- `Z♭_a`: Lemma H, Prop R; `ℓ`-holonomy form false (witness fields); target (R1') open (`residual_Za/`).
- `rank Π(D(Ū))`: Theorem DW, no (H̄0), threshold second order (`defect_weyl/`).
- `S_1`: Theorem F2, second order except the Pauli term (`second_order/`); Pauli term via box gauge `g^H`, `Σ ≤ 9.48` uniform in `r` (`box_gauge/`).
- `A_b`: floor = extensive change of measure `P_g → P_0`; unconditional `ℓ < 0.0225β^{1/880}` (no window); floor-free under `(GI_3^h)`, `(GI_2^□)` (`floor_Ab/`).
- Mismatch tails: free field perimeter `V_1 ≤ 4G_3(0)|C| < 10.11ℓ` (`perimeter_lasso/`); transfer to `μ_0`: Prop 1.1 ⇐ (H1) `(F̄_B,p)` ∧ (H2) (`g0_transfer/`).

Conditional window `t ∈ [t_def, β^{−1/2})`: first `log β = 79.0` (`εδ = 0.5`, `θ = 30`, `ℓ = 3^{26}`), `90.25` (`εδ = 0.05`, `θ = 10`), given
- `(GI)`-family under `μ_0` for monotone-piece loops up to length `≍ β^{1/2}/log β`: `(G_0^+[ℓ])`, `(GI^H)`, `(GI_3^h)`, `(GI_2^□)`;
- (R1');
- on `B_T`: `log N ≳ e^{79}·π²/3`.
Unconditional: no window below `β^{−1/2}` on any route.
