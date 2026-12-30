# Exact weighted eigen identity removes the broad opposite partner from residual control
Signed 947_breaking_scope, Dec27. New route for genuine nonzero physical singular mode; weighted comparison details below. No grade.

Let H=D†D, ψ pure Γ chirality eigen Hψ=s²ψ. Native GW + normality give P_σ D P_σ=H on that chirality, and D_off=P_{−σ}DP_σ. For ANY real scalar site weight W, commuting Γ, exact
〈Dψ,D(Wψ)〉=s²〈ψ,Wψ〉,
〈D_offψ,D_off(Wψ)〉=(s²−s⁴)〈ψ,Wψ〉.
Indeed diagonal pairing 〈Hψ,H(Wψ)〉=s⁴〈ψ,Wψ〉 by selfadjoint H. This avoids weighted norm of Dψ entirely, which may involve a broad opposite Weyl partner. Applies original actual D, no valence replacement. Aim compare weighted Wilson symmetric Dirac quadratic form to 4 times second identity, not bound ||w^.5 Dψ|| small.

## 1. Smooth exponential envelope, improved weighted second derivative
Use previous enlarged Ψα=√kα Pα ψ(x+α), h²=k*|ψ|², w=h^-2/3, u=h^2/3. Improve kernel to kα∝exp[-sqrt(1+κ²|α|²)] (periodic sum or torus lifting); normalized, log first differences Oκ and second Oκ². Ratio h(x+e)/h(x) ≤e^{Cκ}, all weights positive. For any v and a=w^.5, exact IMS
||D(a v)||²=Re〈a² v,H v〉−½〈v,[a,[a,H]]v〉
(sign check expanding [a,[a,H]]=a²H−2aHa+Ha²; rearrange as shown).
H exp-local so double commutator kernel (a(x)−a(y))² Hxy, slowly varying weights give absolute quadratic form ≤Cκ²||a v||². Put v=Bμψ, H v=s²v+[H,Bμ]ψ. Importantly [H,Bμ] itself exp-local curvature factor via Wilson sign contour and polynomial commutator, so weighted norm² ≤Cκ^-C ε F2 H_u (H_u=||u||4², F2=||F||₂ relevant action); do not expand into Dψ. Hence Re〈a²v,[H,B]ψ〉≤δ E_w+Cδ^-1 κ^-C ε F2 H_u. Apply actual overlap kinetic bound to a v, move B through a (cost κ²E), conclude
E2_w(ψ) ≤C(s²+κ²+ε+δ) E_w(ψ)+Cδ^-1 κ^-C ε F2 H_u.
For exact eigen mode no weighted residual assumption and no broad partner. All path transport comparisons for enlarged Ψ use prior strip estimates, yield same with polyκ error.

## 2. Weight second derivatives small relative weighted first energy
Smooth convolution kernel crucial: h²=k*|ψ|². First scalar difference controlled by local envelope of Bψ (Kato + Cauchy): |Δ h| ≤ C(k*|Bψ|²)^1/2; also |Δh|≤Cκ h from kernel ratios. For second difference, use Δ²h²=(Δk)*(Δ|ψ|²), |Δk|≤Cκ k (mixed directions also), so |Δ²h²|≤Cκ h (k*|Bψ|²)^1/2. Dividing by comparable h and subtracting first-diff squares gives |Δ²h|≤Cκ (k*|Bψ|²)^1/2 (neighbor summed). Hence
|Δw| ≤C w·(k*|Bψ|²)^1/2/h,
|Δ²w| ≤Cκ w·(k*|Bψ|²)^1/2/h.
Similarly shifted average W(y)=Σ kα w(y−α), derivative bounds after summation. Need integrate products with ψ using h≥√k0 |ψ|; naive k0^-1 loss would defeat κ small in second weight term. Use normalized kernel convolution **weighted averaging** instead: for enlarged Ψ, its norm exactly h, so multiplication of Δ²w by Ψ cancels denominator and
Σ w^-1 |Δ²w Ψ|² ≤Cκ² Σ_x w(x)(k*|Bψ|²)(x) ≤Cκ² E_w (average shift ratio).

For original ψ with averaged W, use Jensen over α with weights w(y−α): (Δ²W)²/W ≤Σ kα (Δ²w(y−α))²/w(y−α). Multiply |ψ(y)|² and sum y. At x=y−α, Σ kα |ψ(x+α)|²=h(x)² EXACT, cancels denominator. Thus ||W^-1/2 Δ²W ψ||²≤Cκ² E_w, no k0 loss. First derivative analogous O(E_w). Product rule with shifts and W ratios gives weighted second differences of Wψ: O(E2_w+κ² E_w) in W^-1 norm (cross first derivative ΔW ≤Cκ W times Bψ). This is the needed primitive estimate.

## 3. Compare actual Wilson A pairing to D_off pairing
Exact X=(2D−1)|H_W|, so for pure chirality ζ
Aζ=2D_off ζ +2P_{−σ}D(|H_W|−1)ζ−P_{−σ}(|H_W|−1)ζ.
Offdiag block of |H_W|−1 is curvature factor. Full |H_W|−1=(|H_W|+1)^−1(H_W²−1). Polynomial H_W²−1 has non-curvature terms Σ positive Wilson products containing at least two B factors (and error curvature); all surrounding bounded shifts. Thus weighted norm of difference A−2D_off on ψ is ≤C E2_w^1/2+Cκ^-C(ε F2 H_u)^1/2. On Wψ in dual W^-1 norm same with E2_w+κ²E_w by §2. D exp-local bounded in slow weighted norm. In addition A and D_off themselves controlled by first differences + curvature: D=(1+X R)/2, expand X+1=W_Wilson+A and R−1=−R(|H_W|−1); every Wilson term includes B, so ||w^.5 Dψ||≤C E_w^1/2+Cκ^-C(ε F2 H_u)^1/2, and ||W^-1/2 D(Wψ)|| similar using first weight derivative envelope. Consequently
Re〈Aψ,A(Wψ)〉=4(s²−s⁴)〈ψ,Wψ〉+o(E_w+H_u)
in regime s,κ,δ→0 and ε polyκ^-1 δ^-1→0, bounded F2. Exact weighted eigen identity replaces unavailable weighted residual.

For enlarged Ψ, transport A through Pα, curvature strip error weighted ≤Cκ^-C ε F2 H_u as before. For A(w Ψ) same because w site scalar, transport to shifted weight w(y−α); first derivatives controlled. Sum α kα:
Re〈AΨ,A(wΨ)〉=Re〈Aψ,A(Wψ)〉+o(E+H_u)
=4(s²−s⁴) Σ_x h(x)^{4/3}+o(E+H_u).
Use identity Σ_y W(y)|ψ(y)|²=Σ_x w(x) h(x)²=||u||₂². Thus residual mass =4s²||u||₂², depending ONLY localized chirality envelope, not opposite partner. At fixed physical period L_phys and lattice extent Lbox=L_phys/a, s≤aδ_phys ⇒ s²||u||₂²/H_u ≤s² Lbox² ≤ C δ_phys² L_phys² by Hölder on volume. So tends small as physical low threshold→0 after fixed box; also if effective envelope radius R_eff²=||u||₂²/H_u and s R_eff→0. This solves the earlier broad-partner weighted residual in symbolic setting, conditional on weighted action/localization below.

## 4. Localization and old weighted Kato combination
One-sided localized mass c>0 in shrinking physical patch lattice radius R=o(Lbox), R≫κ^-1, implies h core mass≥c' and H_u≥c R^-2/3. Total h²=||ψ||²=1 implies ||u||₂²≤Lbox^(4/3), hence Lbox^-2||u||₂²/H_u ≤C(R/Lbox)^(2/3)→0. Thus torus sharp Sobolev zero-order term negligible for that chirality even if broad opposite. For weighted Sobolev parity grids use finite torus localizing charts and continuum sharp Sobolev with zero-order O(Lbox^-2), same ratio; no need full R⁴ exact compact support.

However to convert global weighted curvature action to **local fixed-root** rare event, need F2 bound on active core buffer or insert slowly varying cutoff χ into weight to restrict. If ψ has ℓ2 mass→1 in core R, cutoff χ plateau there and decays on scale R produces boundary mass error ≤R^-2 Σ_{annulus} h^4/3 ≤C R^-2/3 (tail mass)^(2/3), negligible relative H_u lower. Far curvature cap tail may be paid exponential cutoff and logarithmic R buffer. Full derivative/cutoff source estimates with Wχ² and local curvature integral still to verify (including h shifted average identities). Existing weighted kinetic/refined Kato note assumes bounded relevant F2, not arbitrary huge global volume action.

With §3 residual, previous one-sided weighted exact edge energy/refined Kato and sharp parity Sobolev give symbolic shrinking-collar F^σ norm≥3π−o for genuine nonzero low eigenmode, if relevant F2 and localization as above. Fixed native cap constants still unresolved; κ,δ→0 asymptotic cannot be declared at fixed cap1/120. This is a real mathematical removal of broad-partner weighted residual, not a completed actual D01.2 probability or grade.
