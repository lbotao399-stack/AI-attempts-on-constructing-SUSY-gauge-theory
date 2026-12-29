# Actual SU2 sharp Haar radial asymptotic and explicit original Reset raw/chart entropy derivative

Signed /root/b7_group. Primary November PDF SHA1b010c933d7fa42ac693b6f3fba27ff1a7b9e32564d811ba5f66e10c814fac24 (2.18) normalized representation pairing and §7.1 chord cost; original overlap Components blob78e89b5f5123d3c7a9104642d7f2c4751a5217e4 §2, Reset blob24c9d1a2838b102f244d857bf10b0a29ab61f043 §3 Eq(7) literal |E_s|=4V, N_nt=(3L^4+1)V, actual Z_{βα} at fixed block stiffness α (called κ in primary; distinct from array norm in overlap). Complements earlier exact entropy bookkeeping `U03_actual_entropy_normalized_scalar_source.md` and actual normalized raw wide trial score, not a new counterterm/another selected fit. Prior source had only c y^-3/2≤Z(y)≤C y^-3/2 and moment bounds. Here explicit first two radial coefficients and scalar derivative. No grade.

## 1 Exact original probability Haar in its actual Lie-algebra coordinates

Primary (2.18) for fundamental SU2 uses ⟨X,Y⟩=−tr(XY)/2. Thus iσ_j orthonormal, X=i∑ x_jσ_j, θ=|x| and U=e^X=cos θ I+i sin θ ω·σ. Primary cost s=r²/2=1−cos θ. Probability Haar is round unit S³ Haar, with density (2π²)^-1 sin²θ dθ dΩ and original Lie coordinate volume d³x=θ² dθ dΩ in injective θ<π chart. Thus actual probability Haar chart j(x)=(2π²)^-1 (sin θ/θ)^2 and j(0)=1/(2π²) in exactly the original orthonormal coordinates. No arbitrary rescaling of tangent metric or Gaussian. In s=1−cos θ, ds=sin θ dθ, radial measure (2/π) sin²θ dθ becomes (2/π)√(s(2−s)) ds on [0,2].

Define C_H=(2π)^{3/2}j(0)=√(2/π). The actual original raw normalizer for complex y on real Haar is
 Z(y)=(2/π)∫_0^2 e^{-y s} s^{1/2}(2−s)^{1/2} ds.
This holds all y∈ℂ by bounded s and exact Haar reduction, not just Laplace approximation.

## 2 Sharp uniform complex asymptotic with actual derivatives

Work first on real y→∞, then uniformly in right cone Re y≥c|y|>0 for any fixed c>0. On 0≤s≤1,
 (2−s)^{1/2}=√2(1−s/4+R(s)), |R(s)|≤C s²
by real Taylor with bounded second derivative there. The 1≤s≤2 part is ≤C exp(−Re y). Replacing the first two polynomial integrals up to1 with integrals up to∞ incurs exponentially small tails by exp(−(Re y)s). R(s) contribution ≤C Γ(7/2)(Re y)^-7/2. For k=0,1, exact ∫_0∞e^{-y s}s^{k+1/2} ds=Γ(k+3/2)y^{-(k+3/2)}, with principal power in right half-plane: real positive equality from substitution, analytic identity on Re y>0 by dominated convergence on compact subsets. Hence the literal SU2 normalizer obeys

 Z(y)= (2√2/π)Γ(3/2)y^-3/2 − (√2/(2π))Γ(5/2)y^-5/2 + O_c(|y|^-7/2)
     = C_H y^-3/2 (1−3/(8y)+O_c(|y|^-2)).

The coefficient −3/8 follows actual sqrt(2−s) slope and Γ(5/2)/Γ(3/2)=3/2, not inferred from approximate Gaussian partition or a different generator. For sufficiently large |y| in this cone, normalized ratio to C_H y^-3/2 lies in fixed disk about1, so actual analytic log branch from positive real satisfies
 ψ(y)=log C_H−(3/2) Log y−3/(8y)+O_c(|y|^-2).

The remainder here is literally analytic on right sector for large |y|, and Cauchy on disk of radius δ_c|y| inside a slightly wider fixed right cone yields each fixed derivative k bounded by C_{c,k}|y|^{-2-k} on an inner fixed cone (original trial is narrow, so this applies all its late disks). In particular
 ψ'(y)=−3/(2y)+3/(8y²)+O(|y|^-3),
 ψ''(y)=3/(2y²)−3/(4y³)+O(|y|^-4).
The same can be checked by differentiating original radial integrals with extra s powers. On real y, actual normalized cost E_y s=−ψ'(y)=3/(2y)−3/(8y²)+O(y^-3), sharpening prior cost moment. All uniform on original complex β polydiscs Reβ comparable to x_s and |Imβ|≲x_s/log^30 x_s at fixed α>0 after delay, no zero of actual normalizer near them. No full physical stationary curve analyticity inferred.

## 3 Insert into literal same Reset formula and differentiate only actual explicit scalar pieces

At an actual fitted step with coarse V and ratio L, fixed real α>0 of Components §2 and actual trial β, write D_{rc}=the first two original Reset(7) flat scalar entries, NOT including −1/2 log det A_flat, log λ_z, or shortScalar. Exactly
 D_{rc} = −4V ψ(αβ)+(3L^4+1)V log[(2π/β)^{3/2}j(0)]
 = −4V ψ(αβ)+(3L^4+1)V [log C_H−(3/2)Log β].
Substitute actual expansion (αβ right cone, log α real). Then

 D_{rc}/V = −(9/2)(L^4−1) Log β
       +3(L^4−1) log C_H +6 log α +3/(2αβ)+O(|αβ|^-2).

This is from the actual number of raw coarse noises and actual true removed tree coordinates, their original common Haar normalization. The same C_H for the radial normalizer and Gaussian chart factor is exact *because* the two use identical original orthonormal chord metric and probability Haar; if coordinates changed, one would need the true Jacobian, not set j0 freely. The raw 1/β scalar sign is positive, from −4 times ψ correction −3/(8αβ). No independent coefficient or source-dependent scalar introduced, nothing changes original u_s.

Define the exact entropy-subtracted piece D^norm_{rc}=D_{rc}+(9/2)(L^4−1)V Log β for bookkeeping only. Its leading constant is 3(L^4−1)V log C_H+6V log α and first vanishing scalar correction +(3/2α)V/β. On same fixed α physical trial, u variation of this particular piece satisfies
 (1/V) ∂_β D^norm_{rc}=−3/(2α β²)+O(α^-2 |β|^-3),
 and kth derivative of its O(β^-2) remainder O_{α,k}(|β|^-2-k).
This beta derivative is smaller than individual raw −4V logZ and chart entropy derivatives; cancellation is literal same scalar coefficient and does not claim gauge kinetic or fermion running cancellation. If α varies with stage, use actual α_s separately; the stated partial derivative holds α fixed (as original trial), uniform across a family only when actual α bounded away from0 and∞. A common κ derivative or changed α requires real additional explicit terms, not hidden in this β bound. On complex actual fixed trial disk choose the same actual branch of log and no change to gauge/graph denominator.

## 4 Exact same-bare volume-scaled scalar application and limits of source contribution

At actual two trial β,β' in common convex original right sector and same fixed α,L, take their true D^norm_{rc} values on same coarse V. Then per coarse site difference is ≤C (|δβ|/min|β,β'|²) along the segment (in original trial comparable to x_s), from actual derivative, rather than only O(|δβ|/β). In a common physical period P vs A with same α,L and volume rescaling of A to P, the explicit L-dependent constant cancels per coarse cell exactly; no deterministic error from raw/chart locality since these are literal local constants, not finite-size momentum trace terms. Leading entropy −(9/2)(L^4−1) Log β still has its true explicit variation when β differs and must not be dropped from full physical u. Remaining precision/occupied determinant and actual short scalar read use other original donors. Across actual chosen variable levels use genuine V_s and α_s (and true β difference bound); if the physical comparison needs sum V_s δβ_s/β_s², this term is now explicit. This does not prove fitted P/A β closeness, nor absolute full scalar or compensated physical vacuum lower without existing true original same-state normalization and integrated bound. No additional grade.
