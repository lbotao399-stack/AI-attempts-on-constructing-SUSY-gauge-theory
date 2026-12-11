# R141 addendum — actual gauge/fermion hopping split pays the two unequal odd-order quartic currents

Original Wilson–Majorana D06 (Issue #300; evidence PR #303), operator Renko6626. Native Dot root proposed the improved range and spectral-time estimate; independent native Astra author lane derived and checked it here. No Codex. Input 9ac8eb730357d814d20e935c19adf5f77553bb68, frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2; companion confirmed Hodge source/current reduction `hodge141.md` eea11f616385cf6e5717621754a39960232c3547. At the original strict inner-subpole mass and K=1 calendar β=4 log N, with a=P/N and fixed P or joint P~sqrt N. **On the longer R140 common selected or individually centered historical-average mass clock, the ordered n=2 rosters (l,b,j₁,j₂)=(0,0,1,3) and (0,0,3,1) are now paid, each separately.** This result does not assume that any other mixed-current term is small.

## 1. Two actual pieces, not a hypothetical new covariance

Use the true stationary positive gap-matched compressed law of R134 `collective134.md` 97ad7d945335f44be0571344c4142ff9559f9e96 §§2–4 and `clip_entropy134.md` 910b34a068585baa255d1135b4571d86ac7204f4 §2, particularly (5), for the full joint mass/link Hessian price. Original positive-vs-signed bounded comparison, source, normalization and contacts unchanged. Separate −Hess L in the true one-form Hodge operator as −Hess(−β E_W) and −Hess F_c. The first is literal Wilson plaquette action: radius O(1) in anchored link index with true Hessian norm ≤Cβ by fixed incidence. The second comes from the actual gap-matched compressed polynomial fermion trace: radius R=O(β² L_β), L_β=1+log β, with Hessian norm ≤C L_β² uniformly in all fields by R134 (5). Choose the working cap R=C_* β² L_β as in the Hodge locality proof. This is an upper cutoff; no assumption about saturation of the derivative estimates.

With `hodge141.md` §1's unitary grid translation fibers, split the bounded trigonometric polynomial J(k)=J_g(k)+J_f(k) using precisely these Hessian pieces. They are each translation-covariant, so the grid uniform operator norm bounds hold separately. The scalar polynomial convolution/nearest-grid Bernstein proof of that note applies separately to degrees O(1) and ≤R. Let J_j=∂_d^j J(0)/j! for any |d|≤2 in either proper-cube probe orbit. Then
```
 ||∂_d^j J||∞ ≤ C_j(β + R^j L_β²),     1≤j≤4,
```
on the real continuous fine momentum torus. No norm improvement is claimed for the free weighted connection part or the full Hessian's β stiffness; only the **anchor-changing derivative** J_j has the split range. In particular set A=β+R² L_β² ≤ C R² L_β²; then ||J_3||≤C R³ L_β². Convex product interpolation of the surrounding grid twists as in `hodge141.md` gives H(k)≥−δ with δ=C A/N², because every Hessian directional second derivative (or coordinate mixed derivative) has the split bound CA. Constant δ is not a spectral gap. The same diagonal form Taylor discriminant and polarized balance in that note now give
```
 |<x,J₁ y>| ≤ C sqrt(A)(||x|| ||H^1/2 y|| + ||H^1/2 x|| ||y||)
                   + C A N^-1||x||||y||.                              (1)
```
Here H=H(0)≥0 is the genuine zero-spatial-momentum one-form operator. All form estimates hold by continuity from smooth core, and y below is in the form domain for all strictly positive heat times. Use of off-grid H(k) does not assume positivity: only the δ correction obtained from actual grid positivity. No separate stiffness positivity of either Hessian piece.

## 2. Actual zeroth mass gradient and the logarithmic time bound

Use `hodge139.md` 7951a9720f66e1c92a2437038609ba90fe35262b §1, `shell138.md` 6bf754a651082b9ff57b44d850b4f1259549b767 §4 and `hodge140.md` 14ef665f9fa9043de0063f0fdf6adea6184abf99. The unit uniform mass profile gives v₀ unitarily exactly d g₀ where g₀=V^-1/2 Σ_x (q_x−E q_x). Its scalar Hodge spectral measure σ has total S=Var(g₀)≤M_m, no atom at zero (centering at each mass); ∫λ dσ=||v₀||²≤D=C L_β⁴ by actual R139 mixed Hessian. The relevant selected M_m or its historical average is O(β^15/16) by R139/R61, `mass_selected_variance.md` 6e375e82bda22bd6461ccc709a09c4aae4006424.

Set f_u=exp(−uH)v₀. Exact Hodge intertwining and spectral theorem:
```
 ∫₀^∞ ||f_u||²du = S/2,
 ∫₀^∞ u||H^1/2 f_u||²du = S/4,
 ∫₀^1 ||H^1/2 f_u||²du ≤ D/2.
```
Indeed ||f_u||²=∫λe^(−2uλ)dσ and ||H^1/2 f_u||²=∫λ²e^(−2uλ)dσ. Tonelli applies to nonnegative integrands, no lower stochastic eigenvalue used. Scalar zero contributes nothing. In the anchored space there can be unexcited one-form zero modes; they do not alter these bounds for the exact endpoint.

Cauchy in u gives, for t≥1,
```
 B₀=∫₀^t ||f_u||du ≤ sqrt(t M_m/2),
 B₁=∫₀^t ||H^1/2 f_u||du ≤ sqrt(D/2)+sqrt(M_m log(t)/4).
```
For B₁ split at u=1, then insert sqrt u times u^-1/2 in the second part. The selected long clock is eventually t>1 and t≤N²; thus sqrt(log t)≤C√β. Constants are uniform on both calendars. The above integral estimates are strictly about the fixed physical mass-gradient endpoint, not every derivative v_l or every vector in the anchored space.

## 3. Estimate each ordered pair, not a cancellation between directions

For the literal (0,0;1,3) coefficient of the exact integrated Duhamel tensor (2) of `hodge141.md`, use nonnegative time coordinates u_i with s≤u₀+u₁+u₂≤t. Lebesgue measure dτ du in (2) becomes du₀du₁du₂ with Jacobian one. We can overestimate by the whole cube [0,t]³ for absolute values. Using E_u=e^(−uH), its integrand is
```
 I=<f_(u₀),J₁ E_(u₁) J₃ f_(u₂)>.
```
For u₁>0, ||E_(u₁)||≤1, ||H^1/2 E_(u₁)||≤ C u₁^-1/2 by the exact spectral bound for H≥0. With x=f_(u₀), y=E_(u₁)J₃f_(u₂), (1) and ||J₃||≤C R³ L_β² give
```
 |I| ≤ C R⁴L_β³ [u₁^-1/2 ||f_(u₀)|| ||f_(u₂)||
                       + ||H^1/2 f_(u₀)|| ||f_(u₂)||]
            + C R⁵ L_β⁴ N^-1 ||f_(u₀)|| ||f_(u₂)|| .
```
One should **not** differentiate the inner vertex J₃ or commute it with H. All singular bounds are integrable; boundaries of zero measure do not enter. Integrating over the cube gives
```
 C R⁴ L_β³ [ sqrt(t) B₀² + t B₁ B₀ ] + C(R⁵ L_β⁴/N) t B₀²
 ≤ C R⁴ L_β³ t^(3/2) [M_m + sqrt(D M_m) + M_m sqrt(log t)]
                  + C(R⁵ L_β⁴/N) t² M_m .                         (2)
```
Adjoint conjugation and exchange u₀↔u₂ give exactly the same price for the ordered (0,0;3,1) coefficient. This duality does not require the operators to commute; both orders are included as separate terms in the Taylor roster.

In the longer R140 selected/per-mass-centered-average calendar let
```
 r=floor(a^-2/3 β^(-15/96−η)),   η>0 fixed,
 t=c_p r²/(βR² log N).
```
On multiplying (2) by the physical a² of the fourth coefficient, use R=C_* β² L_β, log N=β/4, and t≤N². The first multiplier without M_m etc. is bounded by
```
 a² R⁴L_β³ t^(3/2)
     ≤ C β^(-15/32−3η) R L_β³/(β log N)^(3/2)
     = C β^(-47/32−3η) L_β⁴ .
```
The worst remaining factor in its bracket at selected masses is M_m sqrt(log t)=O(β^15/16+1/2)=O(β^46/32). Thus the product is O(β^(-1/32−3η) L_β⁴) and tends to zero. The M_m term costs O(β^(-17/32−3η) L_β⁴); the sqrt(D M_m) term costs O(β^(-1−3η) L_β⁶). In the historical average, each σ,M_m is formed at its own homogeneous mass; use the same deterministic t and E_mM_m=O(β^15/16), and Jensen only for E_m sqrt(M_m)≤sqrt(E_mM_m). The error bounds apply to the average of absolute values, not to a generator with a mixed-mass initial law. The second multiplier with M_m is
```
 a² R⁵ L_β⁴ t² M_m /N
      ≤ C (a²r⁴/N) R L_β⁴ M_m/(β log N)²
      ≤ (a^-2/3/N) poly(β) = o(1).
```
Since a^-1≤CN, this holds on both calendars, also after averaging. No need to exchange the continuum limit with an integral over the infinite tail; all exact integral upper bounds used positivity at the finite compact cutoff. The two unequal odd-order current rosters in each direction, hence their angular contraction, are now paid individually at the longer clock. No uniform mass susceptibility is claimed; (2) itself is valid per strict mass but the useful scale price uses the selected/averaged M_m. This is a structural improvement that relies on the actual long-read fermionic Hessian being only O(L_β²), not O(β).

**Scope.** Combining the earlier author note, its separate reviewer's extension for the double-J₁ with at least one bare endpoint, and the present addendum, the remaining selected quartic n=2 roster is exactly
- (l,b)=(1,1) with J₁,J₁;
- (l,b)=(0,1) or (1,0) with either J₁,J₂ or J₂,J₁;
- (l,b)=(0,0) with J₂,J₂.

The n=1 v₁–J₂–v₁ term, and n=3,4 terms, remain. Do not extend our estimate by assuming an arbitrary v_l endpoint comes from a bare scalar mass mode. The earlier every-mass roster statement is unchanged. No claim κ→0 in full, no retained slow angular covariance estimate, no D06 criterion/score change, and no signed diffusion or equilibrium replacement. Finite Lean/exact checks verify the arithmetic and finite scalar time-moment identities, not the analytic semigroup or the continuum proof.

**Native author replay.** `python3 -I -B verify_hodge_split141.py`, exit 0: seven actual input blobs, 27 rational spectral-atom moment identities by exact exponential-polynomial antiderivative coefficients, 518 scaling guards and the explicit ten-element quartic n=2 roster. `lake env lean -t0 -DwarningAsError=true HodgeSplit141.lean` from Lean 4.36/mathlib audit workspace, final exit 0: six finite declarations all with propext, Classical.choice, Quot.sound only. Initial strict attempts caught unused hypotheses, a reserved lambda binder, and the unsolved normalization 4=2²; fixed all and reran with identical warning policy. No claim of formalizing Hodge heat propagation or infinite-dimensional integrals in Lean.
