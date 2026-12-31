# Actual overlap halfspace unique continuation for literal pure-gauge exterior

New exact deterministic fractional-operator UCP for an actual dislocation whose gauge links are identity outside a finite set in a genuine gauge (or more generally actual free exterior beyond chosen coordinate slice). Proves nonzero square-summable zero cannot be supported in a coordinate halfspace, therefore not compactly supported. It does not establish nonzero polynomial lower tail, purely exponential decay exclusion, or general finite-action ℓ4 exterior UCP.

## 1. Injective actual Wilson-square slice transfer

Use original X=W−I+Q, H_W=X†X positive uniformly gapped. For longitudinal axis 1 and γ1 spin projections P_±=(I±γ1)/2, write
X=A−P_-T_1−P_+T_1†,
A=W_⊥+Q_⊥
acts within each transverse ℤ³ slice. Here W_⊥ is sum of the three positive transverse Wilson Laplacians, Q_⊥ sum of centered γ_j differences for j≠1. W_⊥ preserves γ1 signs and Q_⊥ is antiHermitian and flips them. Since P_±P_∓=0, H_W has no longitudinal double-step hopping and is block tridiagonal in slices.

Take the H_W transfer from an input slice to the next outer slice (direction convention T_1 f(x)=U_1(x)f(x+e1)). After conjugating output by the longitudinal unitary shift to input frame, the offdiagonal block is
−(Ã_out† P_+ + P_- A_in),
where Ã_out is the transverse operator on output slice transported to input frame; signs interchange for the other longitudinal direction. In γ1 block order (+,−) this is triangular, diagonal blocks transported W_⊥,out and W_⊥,in; lower-left difference of Q's; upper-right zero. This follows directly from expanding X†X, no commutation of gauge links. Each transverse W_⊥ has trivial ℓ²(ℤ³) kernel: its quadratic form is half sum of squared covariant forward differences, zero implies pointwise norm constant on connected transverse lattice and square summability forces zero. Hence each triangular transfer is injective (solve first diagonal then second). The same for opposite orientation.

For any nonzero ℓ² vector f supported below a finite upper longitudinal slice n_f, the highest nonzero slice of H_W^j f is exactly n_f+j, since outermost transfer has only that one input and is injective. No claim inverse bounded, no curvature cap needed beyond operator definition.

## 2. Fractional square-root halfspace obstruction via free exterior moments

Suppose actual H_W equals literal free Wilson square beyond a fixed longitudinal slice (as on pure-gauge exterior after genuine gauge transformation). Assume f∈ℓ² and BOTH f and √H_W f vanish on all slices n≥N for some N, enlarged beyond free threshold.

For t>0 let u_t=(H_W+t)^−1 f. In the exterior n≥N+1, its transverse Fourier transform solves free scalar recurrence. Indeed with transverse momentum k and W_⊥(k)=Σ_{j≠1}(1−cos k_j), the actual free symbol is
H_0(p_1,k) = a(k)+2 W_⊥(k)(1−cos p_1),
a(k)=(W_⊥−1)^2+Σ_{j≠1} sin² k_j,
times spin-color identity. This follows by (W−1)^2+Σ sin² p and cancellation of W_1². For a.e. k, W_⊥(k)>0 (sole zero k=0 null measure). The recurrence at t>0 has roots z,z^-1 with 0<z(t,k)<1 and z strictly decreasing continuous in t, because z+1/z=(a(k)+t+2W_⊥)/W_⊥. Square summability in longitudinal n selects decaying root. Thus for a.e. (t,k),
û_t(N+j,k)=z(t,k)^j A(t,k), j≥0,
A=û_t(N,k). Fubini over t and countable n legitimizes the a.e. statement; no pointwise transverse evaluation of arbitrary ℓ² vector presumed.

The positive gapped square-root formula
√H_W f=(1/π)∫_0∞ t^-1/2 H_W(H_W+t)^−1 f dt
gives on outer slices where f=0
0=(√H_W f)_n=−(1/π)∫_0∞ t^1/2 (u_t)_n dt.
This is a genuine transverse ℓ² Bochner integral: near t=0 uniform gap bound, and for t large use resolvent identity u_t=t^-1 f−t^-1(H_W+t)^−1 H_W f; first term zero on exterior, remaining norm ≤C t^-2||H_W f||. Multiply t^1/2 integrable. Fourier and Fubini on finite transverse torus of k therefore valid. For a.e. k simultaneously all j≥0,
∫_0∞ t^1/2 A(t,k) z(t,k)^j dt=0,
and the vector measure t^1/2 A(t,k)dt has finite total variation (j=0 integrability by same bound).

Push this finite complex/vector measure forward under the injective continuous t↦z(t,k) into compact interval [0,z(0,k)]. All polynomial moments vanish, polynomials dense continuous, hence measure zero, and injectivity gives A(t,k)=0 a.e. t. Fubini implies all exterior slice projections of u_t vanish for a.e. t, then for every t by continuous resolvent. Large t expansion
u_t=Σ_{j≥0}(−1)^j t^{-j−1} H_W^j f
in ℓ² op norm shows every H_W^j f also vanishes on the same halfspace (uniqueness analytic power series in t^-1). Section1 support propagation contradicts nonzero f. Thus BOTH f and √H_W f cannot be supported below finite slices under literal free exterior.

## 3. Actual overlap zero implication and scope

For actual D=(I+V)/2, V=X H_W^-1/2, any zero ψ satisfies Vψ=−ψ and V†ψ=−ψ, hence X†ψ=√H_W V†ψ=−√H_W ψ. If ψ is supported below finite slices, the finite-range X† has same property (one extra slice). Apply §2 with enlarged N: ψ=0. Hence a nonzero actual ℓ² overlap zero of a literal pure-gauge exterior defect cannot be compactly supported or vanish on any coordinate halfspace (gauge transforms do not change support; argument each axis and side). Finite-action ℓ4 exterior gauge alone does NOT make exterior exactly free, so this theorem does not cover all blow-up dislocations without extra tail truncation argument. It also does not show an algebraic leading massless tail, simultaneous opposite relative nonescape, or local gauge jet lifting. Exponentially small but nonzero tails remain possible by this argument. It is an exact structural UCP step, not physical probability of spiky packets or old D closure.