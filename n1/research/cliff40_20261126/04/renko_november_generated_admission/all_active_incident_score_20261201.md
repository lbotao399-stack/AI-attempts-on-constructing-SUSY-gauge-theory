# A lower bound for two distinct physical bond scores after exact gauge integration

Issue #138, PR #274, Wilson–Majorana C15. Input `0a5c1507914a5cb185e5987fb022e9cd8f1ad7be`. Existing workstream owner recorded on this head: Renko6626. Calculation and proof: OpenAI Codex. The quantitative application is the bare direct odd-`L` step at `m=W=0`, fixed patch `J`, physical penalty `p>0`, and `t=βp`. Use an even four-dimensional coarse torus of side at least four with the inherited predictor patch margin and thermal fermion seam.

Let `b` be the first positive edge in an oriented elementary coarse plaquette `P` based at `x`, and let `ε_P` be its mean SU(2) price under the actual coarse scalar marginal. For each unit quaternion colour generator at `x`, the seven *other* incident bonds satisfy the exact Ward identity and lower bound
```text
 Σ_{e∋x, e≠b} E_q Cov_{ν_V}(s_b,s_e) = E_q [(X_b log q)²]
                                         ≥ 3(1−ε_P)²/(2ε_P).                 (1)
```
The scores use the native gauge directions specified below. The average is over real, fully integrated physical coarse targets with all original bonds at strength `t`. At each fixed elementary plaquette on the original bare torus, `ε_P=O_{L,J,p}((1+log β)/β)` as `β→∞`. This forces growth of at least one unscaled, distinct-mark scalar covariance with a bounded native marked footprint. On a fixed-stage late subsequence this cost grows linearly in β, and a normalized response of the actual local predictor has a positive constant lower bound. The Ward identity applies at any admitted positive input with the same covariance and kernel. Only the stated bare input enters the concentration estimate.

## Original sources and normalization

The actual October source is `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`, `YM/RG/Block.lean` lines 44–71,114–136,146–155 (original finite tag likelihood, predictor and normalized radial bond kernel) and `YM/Branch/Covariant.lean`, lines 56ff (same-tag gauge covariance). The local W5 source is `n1/research/october_route_20261125/w5_soul_step/conditional_measure/`, `odd_ratio_and_complex_tube.md` (7),(10)–(13) and `body_gauge/normalized_conditional_gauge_derivatives.md` (2)–(8), §§2–3. W5 science pin `a901387556ac578738baa8c5e0c5360bcc865656`; these files are present at the input head. The source of the fine comparator is #208 at `3cae3ae77c5606b1be91e309bfd443b83778d612`, `n1/research/cliff40_20261126/09/coarse_lift_reference.md` §2 (1) and `actual_local_rms_bridge.md` §4.3. We use its all-tag local inequality as well as the display of that inequality in this head's `late_forest_chord_zero_20261201.md` §3. The entropy and noise estimates below are derived explicitly. The November donor `OpenAI-QCD-20261104@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`, `proof/YM/QCD/Rudder/Grove.lean` (Bloom, paid and Fractal), `proof/YM/QCD/Garden/Shrine.lean` (Offer, Engine), requires a paid family. The present result prices a necessary physical scalar derivative for one possible construction of such a family; it uses no donor inverse or fitted reference.

Let `dπ₀` be the normalized original fine/tag prior, including the fine scalar and the entire source-free fermionic body and original likelihood; let `P_e(U,k)` be the native predictor. With probability Haar on each target, write
```text
 c_t(w) = exp(t Re(w)) / ∫ exp(t Re(v)) dv,    Re(w)=tr_f(w)/2,
 K(U,k,V) = ∏_e c_t(V_e P_e(U,k)⁻¹),
 q(V) = ∫ K dπ₀,         dν_V = K dπ₀ / q(V).                              (2)
```
Then `q(V)dV` is a probability by Fubini. The omitted absolute fine mass is one `V`-independent factor and cancels in every `ν_V` and every derivative of `log q`. Equivalently sample the original `U,k`, then all independent normalized kernel dice `W_e`, and set `V_e=W_e P_e(U,k)`. Independence is conditional generation of the coarse targets; the predictors and the posterior fine variables remain correlated. Equation (2) equals the original auxiliary-Haar and any fixed-forest representation in `forest_noise_generated_forward.md` §§2–4 with every chord restored, by its triangular Haar change of variables. On differentiating use (2), or differentiate **all** target-dependent changes in forest coordinates. For any actual full source polynomial `R(U,k)` the numerator is `∫ KR dπ₀` with the very same `q(V)`. The intermediate positive bare body in (2) and the final signed Berezin normalization have separate roles.

## Two native marks and the exact identity

Use the source's `−tr(AB)/2` metric. Fix a quaternion unit imaginary basis element `A` (`A²=−1`). A coarse gauge rotation `exp(sA)` at `x` sends each outgoing `V_e` to `exp(sA)V_e` and each incoming `V_e` to `V_e exp(−sA)`. Denote their individual derivatives by `X_e`. In the native left chart the incoming tangent at `V_e` is `−Ad(V_e)A`, also of norm one and depending only on that edge. Put `s_e=X_e log c_t(V_e P_e⁻¹)` and `S_e=X_e log q`. Finite-volume smooth positive integrals at real `V` justify the derivatives by domination. Direct differentiation yields
```text
 S_e(V) = E_{ν_V} s_e,     X_b S_e(V) = Cov_{ν_V}(s_b,s_e)      (e≠b).    (3)
```
The two separate kernel factors have zero direct mixed derivative. Every mark reads its own target link with both endpoints, the original bond and both endpoint site tags, and all original fine-parent links out to `predReach(S.patch)+1` from that bond origin under the original Branches receipt. Retain the union of both source footprints along with their common site and any native connecting paths. Equation (3) evaluates their *normalized* response. Its determining read as a function of `V` may be the entire torus. The test below also reads the full four-edge plaquette, and the estimate in the next section reads its whole union of fine comparison rectangles.

Covariance of the predictor and invariance of the full prior on the same tags make `q` invariant under every coarse site gauge transform. Therefore `Σ_{e∋x}S_e=0` pointwise. Product Haar is invariant under each of these left or right one-link flows. Integration by parts gives
```text
 E_q X_b S_e = −E_q(S_b S_e),      Σ_{e≠b,e∋x} E_q X_b S_e = E_q S_b².
```
For the lower bound, let `Q_P=V_b V_2 V_3⁻¹ V_4⁻¹` denote the positively based plaquette word. Write `u=Re(Q_P)` and `y` for its imaginary coordinate along `A`. Left multiplication by `exp(sA)` on the first edge gives `X_b y=u`. Thus `E_q(y S_b)=−E_q u=−(1−ε_P)`. Coarse gauge conjugation of the based loop rotates its imaginary part through SO(3), so `3 E_q y²=E_q(1−u²)≤2 ε_P`. Cauchy–Schwarz proves (1); `ε_P>0` because the real finite density is strictly positive on the whole compact target. In particular there is a distinct incident `e` with `E_q Cov_{ν_V}(s_b,s_e)≥3(1−ε_P)²/(14 ε_P)`. Its supremum over real targets is at least this large. As a consistency bound, under the generative law the outgoing single-bond score has second moment `t E_{c_t} Re W≤t`: apply the preceding one-link integration by parts to the imaginary coordinate of a single die (`X log c_t=−t y`). Conditional expectation contracts the second moment, so `E_q S_b²≤t`.

## Concentration of the actual marked plaquette

Use `d(g,h)=||g−h||_op` on SU(2), `d(g,1)²=2 price(g)`. Write `N_f` for the number of fine sites and `S_W` for the sum of all positive fine plaquette prices. At `m=W=0`, W5 supplies `γ=2/[L³(L²−1)]` and `γ≤s_min(M)≤s_max(M)<10`. The positive Pf body `f=L^(−6N_c) Pf(C_fM)/Pf(C_f)` has global upper/lower ratio at most `(10/γ)^(6N_f)` by the singular-value determinant formula in dimension `12N_f`. At any fine field the sum of likelihoods is one. For `β≥1` choose every fine positive link in the Haar ball of chord `δ=β^(-1/2)` about the identity. Each of the `6N_f` plaquettes then costs at most `8δ²`. One SU(2) ball has mass at least `δ³/24`: in polar angle `0≤θ≤δ≤1`, chord `2sin(θ/2)≤δ`, and Haar element `(2/π)sin²θ dθ` gives this bound using `sin θ≥θ/2` and `π<4`. Taking products over all `4N_f` positive links bounds the bare Wilson Laplace integral from below. Relative entropy of its normalized Boltzmann tilt with respect to the probability prior proportional to `f(U)dU` is nonnegative. Explicitly `D=−β E_{π₀}S_W−log E_{f/∫f} exp(−βS_W)≥0`. Hence
```text
 E_{π₀}S_W ≤ (N_f/β) A_β,
 A_β = 48 + 6 log(10/γ) + 4 log 24 + 6 log β.                             (4)
```
For one die, `r=price(W)=1−Re W` has density proportional to `r^(1/2)e^(−tr) sqrt((2−r)_+)` on `r≥0`. The final factor is decreasing. Its covariance with `r` under Gamma(shape `3/2`, rate `t`) is nonpositive, by symmetrizing the product of differences with an independent copy. Consequently `E price(W)≤3/(2t)`.

For unit coarse plaquettes in a fixed coordinate plane let `D_P` contain the entire four fine predictor rectangles from the pinned comparator and the fine `L×L` filling rectangle. At fixed `L,J` this is a translated finite template (enlarge to a single deterministic patch containing all choices and both orientations). The comparator and telescoping the four straight links imply, for every actual tag,
```text
 d(P_loop,I) ≤ C max_{r∈D_P} d(U_r,I),
 C = 4 C_wire + L²,  C_wire=32R(8R+1)²(max(2,alignCost(Patch))+1),
 R=(J+4)L.
```
Reversal or intervening conjugation of a unitary factor preserves its chord. Telescoping the *four* original dice against `P_loop` and using `(Σ_{i=1}^5 a_i)²≤5 Σ_i a_i²` yields
```text
 ε_P ≤ 5[6/t + C² E_{π₀} Σ_{r∈D_P} price(U_r)].                           (5)
```
This includes every fine face read for the plaquette bound. Sum over all `N_c` translations of this oriented plaquette. Each fine face is counted at most `M_{L,J}` times, where one may take the cardinality of the fixed discrete oriented face template before periodic projection. For each template offset and a specified fine face, the coarse translation, if it exists, is unique modulo the coarse periods. This geometric counting uses no translation invariance of the fermion measure and no independence among fine plaquettes. Since `N_f/N_c=L⁴`, at least one plaquette on every permitted volume satisfies
```text
 ε_P ≤ 5[6/(βp)+ C² M_{L,J} L⁴ A_β/β] =: E_β.
```
On the original bare input the same upper bound holds for **each specified plaquette**. Coarse translations by full cells preserve the Wilson action and the bare body: the fine and coarse AP spin coordinates each undergo their matched signed permutation, `Q` intertwines the permutations, and conjugation preserves the positive Pf ratio. Thus all `N_c` translates of each fine face at a fixed offset and orientation have equal mean price (the proof of #208, `actual_local_rms_bridge.md` §4.1 (7)). Their sum is bounded by `E S_W`. In (5) each of at most `M_{L,J}` fine faces consequently costs at most `E S_W/N_c` for each `P`. The preceding bounded-overlap proof still gives existence without this symmetry. Constants also depend on fixed native branch parameters in the comparator. For sufficiently late `β`, `E_β≤1/2`; (1) gives `E_q Cov_{ν_V}(s_b,s_e)≥3/(56 E_β)` for some distinct incident partner of the specified `b`. This includes a fixed-`L,J,p` calendar with growing legal periods. At one specified plaquette a weaker bound `5[6/t+C²N_f A_β/β]` follows from (4)–(5), sufficient on fixed volumes or the polylogarithmically growing volumes in `late_forest_chord_winding_extension_20261201.md`.

## Sharp order at a positive fraction of late strengths

Keep the period, patch and bare Pf body fixed within each interval `[R₀,R₀²]`, `R₀≥2`. Write `μ=f dU/∫f` and `L_N(s)=E_μ exp(−s S_W)`. The ball estimate used for (4) gives `−log L_N(s)≤N_f A_s` at every `s≥1`. Differentiation under the finite compact integral gives `−(log L_N)'(s)=E_{π₀,s}S_W`; all original tag likelihoods sum to one. Thus, with `a_L=A_1`,
```text
 (1/log R₀) ∫_{R₀}^{R₀²} [s E_{π₀,s} S_W / N_f] ds/s
    = [log L_N(R₀)−log L_N(R₀²)]/(N_f log R₀)
    ≤ 12 + a_L/log R₀.
```
The integrand is nonnegative. At least half the logarithmic measure of this interval therefore satisfies `s E_{π₀,s} S_W/N_f≤24+2a_L/log 2`. For each such `β=s`, fix any of the indicated plaquettes and use the bare translation bound in (5). Its mean price is at most `C₀/β`, where `C₀=5[6/p+C² M_{L,J} L⁴(24+2a_L/log 2)]`. When `β≥2C₀`, (1) gives at least one distinct incident pair with
```text
 E_q Cov_{ν_V}(s_b,s_e) ≥ 3β/(56 C₀).                                     (6)
```
The upper scale is linear too: Cauchy–Schwarz under the posterior and then under `q` bounds `E_q |Cov_{ν_V}(s_b,s_e)|` by the product of the complete single-score RMS values, each at most `√t`. For an incoming field, conditional on the predictor, the right generator is rotated by the predictor when the group is written `W_eP_e`; the central die law gives the same second moment. One may take arbitrarily large `R₀` and, on each interval, a single even torus large enough for the fixed-stage period requirement throughout that interval (in particular for the pinned `B=ceil((log hatβ)²)` choice with `hatβ` comparable to `β`). This proves a statement on finite physical strengths and gives an admissible late sequence; selecting strengths by this argument does not give (6) on every preassigned discrete calendar.

There is also a consequence for a specific original fine/tag observable. Regard the original `P_e(U,k)` as a unit vector in the real quaternion space. Since `Re(V_e P_e⁻¹)=⟨V_e,P_e⟩`, equation (3) gives at each real target
```text
 s_e = t ⟨X_e V_e,P_e⟩,   ||X_e V_e||=1,
 Cov_{ν_V}(s_b,s_e) = t ⟨X_e V_e, X_b E_{ν_V}P_e⟩        (b≠e).           (7)
```
All dependence of the tangent coefficient is on its own edge; the predictor inside the expectation is literally `V`-independent. Thus the pair in (6) obeys `E_q ||X_b E_{ν_V}P_e||≥3/(56 p C₀)>0`. An unscaled `o(1)` price for every such local, distinct-bond posterior-predictor response fails at those late strengths. This tests the original predictor of the gauge transition, without treating it as a Majorana source or assuming anything about the Schur numerator.

## Scope

Any proposal bounding the **raw absolute scalar two-score** responses on all real targets by a late-strength-independent constant, even after regrouping and integration, conflicts with (1). The native marked distance here is one incident star. Thus the estimate fixes a minimum local cost and still permits spatial decay at large separation, changing level constants, physical rescaling or extraction of a large local scalar reference. The lower bound is an average under the full positive coarse density and an existence statement on real targets; it imposes no lower bound on an independently restricted small-field chart. The companion [Haar star proof](all_active_haar_star_20261201.md) §5 separately obtains a fixed-flat lower bound with one actual Schur insertion. An upper bound for the full mixed hull with those insertions remains open. The two-score argument here stays on real physical targets. The C15 forward admission and all-depth changing-parameter trajectory remain open.

## Local formal replay

From this packet directory run `lean AllActiveIncidentScore_20261201.lean` with the repository's Lean 4.19.0. The actual replay using `/tmp/c15-lean/lean-4.19.0-linux/bin/lean` exited 0. It proves the homogenized sphere-price identity, the Fisher-price implication from isotropy and Cauchy–Schwarz, signed seven-partner selection and the composed distinct-pair inequality for integer/common-denominator rational certificates. The four printed axiom reports contain only subsets of `propext`, `Classical.choice` and `Quot.sound`. The continuum Haar and thermodynamic arguments are the written proof above.

For an independent exact symbolic check, the following standard-library replay uses the SU(2) halftrace even moments `m(n)=E_Haar x^(2n)`. It matches 64 Taylor coefficients of the physical one-die score identity and tests the Haar integration-by-parts/Ward algebra for 64 rational positive two-link test densities `(1+a x)^2/z`, where `x=Re(V₁V₂)`. This analytic fixture tests outgoing-left and incoming-negative-right directions and normalization; its two-link density is only a control for the identities.

```sh
python3 -I -B - <<'PY'
from fractions import Fraction as F
from math import comb, factorial

def m(n):
    return F(comb(2*n, n), (n+1)*4**n)

for n in range(1, 65):
    assert (m(n-1)-m(n))/(3*factorial(2*n-2)) == m(n)/factorial(2*n-1)
for j in range(1, 65):
    a = F(j, j+1)
    z = 1 + a*a*m(1)
    ex = 2*a*m(1)/z
    ey2 = (1-m(1) + a*a*(m(1)-m(2)))/(3*z)
    fisher = 4*a*a*(1-m(1))/(3*z)
    paired = (2*a*a*m(1) + 2*a*a*(1-m(1))/3)/z
    assert paired == fisher
    assert ex*ex <= ey2*fisher
    assert 3*ex*ex <= 2*(1-ex)*fisher
print('PASS Haar-score Taylor coefficients 64; exact two-link Ward/Fisher tests 64')
PY
```
This replay exited 0 with the stated PASS line.
