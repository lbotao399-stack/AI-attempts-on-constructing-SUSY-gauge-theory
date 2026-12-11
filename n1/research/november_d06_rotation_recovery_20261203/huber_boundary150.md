# R150: actual Huber boundary response, its saturated bias, and the scalar angular test

Original Wilson–Majorana D06 Issue #300 / evidence PR #303, human Renko6626; native Dot root, distinct AI review. Input 45bedd70cae7bcf1782a6b2f0f08d7637fca46dd; frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Same actual complete smooth positive fundamental law μ_c for the common strict real all-AP mass, β=4 log N, a=P/N in the original calendars. Scalar q_c from R134 is the original signed two-mass gauge-only carrier at bounded fixed-degree comparison precision, not a new regulator. No Codex, route, score, physical tuning, D10 or G change.

Actual pins: R88 actual_point_to_set_entropy.md 1bb8327d30bf2bf15093d0ae8a1da4642cb2a4e4 (2)–(7); R134 clip_entropy134.md 910b34a068585baa255d1135b4571d86ac7204f4 (5)–(7), collective134.md 97ad7d945335f44be0571344c4142ff9559f9e96 §2; R87 actual_scalar_source_entropy.md ef917c7b875f30f4472b435d31505faea48424c1 §5; R96 actual_sobolev_r96_review.md 2bd23678a515f096c9ea632c9e8154470646583c §4; R129 lift_score129.md ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671 §4; actual mass_selected_variance.md 6e375e82bda22bd6461ccc709a09c4aae4006424; R149 next149.md 00387ed2dbe5fd2a07759c3ef2d610feb522d0b6. No global entropy bound for a signed measure is used.

**New scope.** The actual original conditional source retains two different entropy response sectors. On a common selected mass the unsaturated far covariance row has squared ℓ² price O(β^(2/3) logβ/l); the saturated remainder has squared ℓ² price O(β³(logβ)² log(2+l)/l²), rather than l^-1. This latter estimate uses true weighted source tilts and pays the rare bias proportionally to its L¹ mass, not its square-root probability. The sharper directional version uses the actual small-profile B0_m on delocalized angular test vectors. Neither sector is asserted to meet the full H3 signed angular price, and the whole covariance is not claimed to have l^-2 squared-tail. The conditional entropy/saturation decomposition is on the original μ_c law before taking the physical test.

## 1. Actual conditional source and microscopic original boundary

Write X=stored links based inside a site cube B, Y=all remaining stored links, A_boundary the microscopic two-layer site count on both sides of the cut. For a core anchor x whose complete q_c read stays in X, define
  Z_B(v;y) = ∫ exp[-βE(U)+F_c(v,U)] dHaar^X(U),
where exterior y is held, v is an admitted deterministic real onsite mass profile supported in the core, and F_c=Tr L_R(γ5 D_{m+v})/4 is exactly the R134/R149 angularly smoothed polynomial. Pure exterior factors independent of v may be divided off. Since it is a smooth compact positive integral and the derivative is the exact local mass source, ∂_(v_x) log Z_B(0;y)=E_{μ_c}(q_c,x|Y=y). This is an actual conditional partition derivative and not a frozen inverse of the exterior boundary or a condition on a signed Pfaffian.

The R88 thin-boundary entropy proof applies directly on μ_c, without comparing conditional exponential moments in TV. In detail D_cut=P_B D P_B+P_E D P_E and rank(D−D_cut)≤12 A_boundary; rank(D*D−D_cut*D_cut)≤24 A_boundary. The cut obeys γ5 Hermiticity and has norm within the original margin on all v. The smooth L(s) in R134 is even and is nondecreasing in |s|, since L'=2χ(s)/s there with χ≥0. Its oscillation is O(logβ); L_R differs uniformly by sp (R134). Thus via minmax rank-count interlacing on squared singular values, on every field and all such profiles
  |F_c(v,D)−F_c(v,D_cut)| ≤ C A_boundary logβ + sp.
Here the L_R trace error even after volume price is sp. The cut trace is additive over the two site blocks and reads wholly inside each side. Keep all gauge plaquettes including crossing ones and use density with cut trace as the R88 entropy reference ρ. D(μ_c||ρ) ≤ 2 C A_boundary logβ+sp. The thin set Z of interior stored links appearing in Wilson plaquettes reading exterior has |Z|≤C A_boundary. Given Z the cut reference makes X\Z and Y independent. KL chain gives I_μc(X\Z;Y|Z) ≤ D(μ_c||ρ). Every full one-link conditional log density has gradient O(β), by actual Wilson fixed stencil and R134 uniform one-link derivative of F_c; compact S³ volume of a radius c/β ball then bounds its normalized Haar density by Cβ³. This bound passes by averaging to each coarser conditional and to conditional chain of links Z given Y. Thus I(Z;Y)≤C |Z|logβ and
  I_μc(X;Y) ≤ C A_boundary logβ + sp.                               (1)
No local cut gap or small oscillation of the Wilson *entire* conditional potential has been assumed. This remains uniform for each actual m in its strict interval.

## 2. Keep the exact convex dual, not a nonconvex minimum inside Jensen

Set f_x=q_c,x−E_m q_c,x, uniformly O(1) on every field. R134 (6) has B0_m=C[1+A_m+(1+logβ)^2] and real |h|∞≤t_*:=κ/β:
  log E_m exp(Σ h_x f_x)≤B0_m Σ h_x²+ε_N, ε_N=sp.
Write the exact convex Huber dual
  Φ_m(z)=sup_{|h|≤t_*}(hz−B0_m h²)
        = z²/(4B0_m) if |z|≤τ_m:=2B0_m t_*,
          t_*|z|−B0_m t_*² otherwise.
It is convex, as a supremum of affine functions, and nonnegative. For a core vector Δ_x(y)=E_m(f_x|Y=y), apply the R134 entropy inequality to the X marginal (support h in the core; this is why the full q_c read must be interior). Optimizing coordinates at fixed y then averaging gives
  Σ_(x in core) E_m Φ_m(Δ_x(Y)) ≤ I_m(X;Y)+ε_N.                     (2)
For l≫R=O(β²logβ) up to N/4, choose b≈l/3 and the core of a b-side cube, ≥c b⁴ sites. For each core x its cube lies inside the radius-l ball about x, so exterior of that ball is a sub-sigma-algebra of the cube exterior. By tower and **convex** Jensen, E Φ_m(T_l(x))≤E Φ_m(Δ_x), where T_l(x)=E_m(f_x|all links based outside radius-l ball). Translation invariance makes the left expectation independent of x; dividing (2) by core size gives
  E Φ_m(T_l(0)) ≤ A_l:=C logβ/l+sp.                                (3)
For l near N/2 use the bound at N/4 by monotonicity. Constants and sp terms are uniform on m; no optimization after conditioning a mass mixture.

Define S_l(z)=sgn(z) min(|z|,τ_m), R_l(z)=z−S_l(z). For every real z,
  S_l(z)²≤4B0_m Φ_m(z),     t_* |R_l(z)|≤Φ_m(z).
First is equality below τ_m and follows from monotonicity above it; second uses the linear branch (below τ_m zero). These inequalities also cover τ_m larger than the entire all-field mark bound. With S=S_l(T_l(0)), R'=R_l(T_l(0)),
  E S²≤4 B0_m A_l,   E|R'|≤ A_l/t_* ≤ C β logβ/l+sp.                (4)
At selected m the τ_m threshold is O(β^-2/3) and E S²=O(β^(1/3) logβ/l), using R134 B0 selection. E R'^2≤C E|R'|, hence overall E T_l(0)^2≤C (B0_m+β) A_l. This recovers R129 lift_score129.md §3's improved point-to-set rate directly in μ_c, sharper than the older R88 lift coefficient O(β²). The saturation probability itself need not be zero. For example Markov at τ_m gives P(|T_l|>τ_m)≤A_l/(B0_m t_*²); this is power in l, not superpolynomial.

## 3. Far row of the rare bias without probability square root

For d_inf(0,y)>l+R, f_y is measurable in the exterior defining T_l, so
  C_m(y)=E[T_l(0) f_y] = C_m^S(y)+C_m^{R'}(y),
  C_m^S(y)=E[S f_y], C_m^{R'}(y)=E[R' f_y].                        (5)
Both may be individually nontranslation-invariant in y relative to an anchor and neither assumed PSD. The actual synthesis bound ∥Σ v_y f_y∥_2²≤M_m∑|v_y|² from R96 transfers to μ_c for bounded sources by the original superpoly comparison (finite polynomial volume price). Take the dual against v supported on far set to get
  ∥C_m^S∥_(ℓ²,far) ≤ (4 M_m B0_m A_l)^(1/2).                     (6)
It is crucial to exploit the bias mass, not ∥R'∥_2, for the large branch. For any b with |b|≤L0=O(1), let m_±=E b_±. When m_±>0, ν_±=b_± μ_c/m_±, D(ν_±||μ_c)≤log(L0/m_±). R134 (7) with the guaranteed admissible unrestricted quadratic price B_eff,m=C(B0_m+β) gives
  ∥Cov(q_c,b)∥_2 ≤ 2 sqrt(B_eff,m) Σ_(±) m_± sqrt(log(L0/m_±)+ε_N).
Use the continuous zero convention when m_±=0. In particular for b=R' and m_l=Cβ logβ/l+sp≤small fixed constant (l≫R) all these m_±≤m_l. Monotonicity of x sqrt(log(C/x)+ε_N) on this interval then yields
  ∥C_m^{R'}∥_(ℓ²,far) ≤ C sqrt(B_eff,m) m_l sqrt(log(C/m_l)+ε_N).   (7)
This is the *actual full vector* response to an exterior bias; no informal independence of two rare exterior regions or transfer of a tilted exponential via TV.

On a common R96/R134 selected mass M_m,B0_m=O(β^(1/3)), B_eff,m=O(β). Equations (6),(7) give the announced bounds with squared powers β^(2/3) logβ/l for S and β³(logβ)² log(2+l)/l² for R'. The selected total is bounded by the sum of square roots and not by only the faster term.

For the mass-averaged covariance kernel carry out the same split separately at each actual mass with τ_m depending on m. In the direct integral over the per-mass centered Hilbert spaces, dual CS gives ∥E_m C_m^S∥_(ℓ²,far) ≤ C[ (E_m M_m)(E_m B0_m) A_l ]^(1/2). Use E_m M_m=O(β^(1/3)), E_m B0_m=O(β^(4/3)) (R134's actual maximal homogeneous pressure bound, not the selected price), and E_m sqrt(B_eff,m)≤sqrt(E_m B_eff,m)=O(β^(2/3)) for (7). Thus squared bounds for the averaged kernel components are respectively O(β^(5/3) logβ/l) and O(β^(10/3)(logβ)^2 log(2+l)/l²). No product of separately averaged random susceptibility factors and no mixture covariance are used. The actual fixed-profile averaged MGF with better B0 cannot be silently substituted for a boundary-dependent optimizer in (2).

## 4. True directional bias envelope for a smooth signed angular test

A better directional inequality for the saturated component follows directly from the *constrained* MGF, with no quadratic enlargement B_eff. For a deterministic nonzero finite real vector v, apply entropy to h=±u v, 0<u≤t_*/∥v∥_∞. At ν_± above,
  |E_(ν_±) v·f| ≤ D_±/u+B0_m u ∥v∥₂²,
  D_±=log(L0/m_±)+ε_N.
Choose u=min(sqrt(D_±/B0_m)/∥v∥₂, t_*/∥v∥_∞). In the first case the bound is 2 sqrt(B0_m D_±)∥v∥₂; in the saturated case B0_m u∥v∥₂²≤D_±/u, so the bound is ≤2β D_±∥v∥_∞/κ. Taking both signs and multiplying by m_± yields, for b=R' and far-support v,
  |Σ v_y C_m^{R'}(y)| ≤ C m_l [
     sqrt(B0_m log(C/m_l)) ∥v∥₂ + β log(C/m_l) ∥v∥_∞ ] + sp.       (8)
A vanishing D can be handled by u↓0; zero bias yields zero. Small profile amplitude is explicit; arbitrary deterministic signs of v allowed. In particular for a smooth hypercubic-projected angular relative test v_y=ψ(ay) on a dyadic shell l~r (inside physical chart), vanishing jets through three give ∥v∥₂≤C_F a⁴ r⁶ and ∥v∥∞≤C_F a⁴ r⁴ at ar≲1. On selected mass the saturated physical a^-2 bill is at most
  C_F a² [β^(7/6) logβ sqrt(log(2+r)) r⁵
             + β² logβ log(2+r) r³] + sp.
This gives a quantitative **separate** exterior source bias diagnostic, but it does not pay the intermediate or macroscopic physical window. The unsaturated (6) bound gives at best order a² polyβ r^(11/2); the old R96 near Fourier scheme is stronger in its own regime. No assertion of cancellation in the new signed shell has been made by discarding (6). The raw exact conditional source derivative (section 1) now exposes which boundary response branch must be improved to establish a real angular estimate. A source-specific signed estimate of the unsaturated boundary response and of any remaining saturated large-scale branch is still needed. E14 predictor is a different source and cannot import (2) or (8) without its own MGF.

Finite Lean checks below address the Huber exact optimizer/clip/large branch and finite directional optimization algebra, not rank minmax, entropy of the interacting law or continuum.
