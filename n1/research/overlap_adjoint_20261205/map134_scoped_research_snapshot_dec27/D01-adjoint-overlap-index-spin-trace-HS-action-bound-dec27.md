# Exact lattice adjoint index bound from spin-trace two-curvature expansion; constants insufficient
Signed 947_breaking_scope Dec27. This quantifies a direct lattice (not inferred continuum) index route. For finite periodic/AP boxes on original admitted fixed cap; relative infinite-lattice version requires trace-class expansion or finite exhaustion stability, not claimed. No D01 grade.

Use H_W=ΓX, X=W−1+A, A=Σγμ Sμ, Wμ=1−(Tμ+Tμ†)/2, Sμ=(Tμ−Tμ†)/2. Exact
 H_W² = L+C, L=1+Σ_{μ<ν}{Wμ,Wν} spin/color-covariant scalar,
 C=[W,A]−Σ_{μ<ν}γμγν[Sμ,Sν].
The prior rigorously accepted sign-averaged fixed-cap form gives L≥1−8a−6ε²/8≥.79979 with ε=1/60,a=3ε/2; also H_W²≥.49979. Let R_t=(L+t²)^−1. The sign integral and exact resolvent identity yield
 ν=−(1/π)∫₀∞ Tr H_W (L+C+t²)^−1 dt,
 (L+C+t²)^−1=R_t−R_t C R_t+R_t C R_t C(L+C+t²)^−1.
Trace first two terms ZERO at every t: R_t spin scalar; ΓX has at most one gamma; C one or two gamma; Clifford trace with Γ requires four distinct gamma, impossible here. This is exact on nonflat gauge fields since color/site factors commute the spin matrices, no perturbation or continuum expansion.

Exact HS curvature bound. Use box sides≥3 (or infinite) so distinct displacements ±μ±ν are orthogonal matrix diagonals; original AP phases do not affect norms. For any oriented plaquette with fundamental log F, adjoint rotation R(Ad U_p) has ||R−1||_HS,color²=4(1−cos|F|)≤2|F|². Each [Tμ^s,Tν^t] has exactly this local matrix up to unitaries, and summing its four orientations counts each increasing plaquette four times. Since [Sμ,Sν]=(1/4)Σ_{s,t} st[Tμ^s,Tν^t], orthogonal displacement sum implies ||[Sμ,Sν]||_HS,color/sites²≤(1/2) Σ_p∈plane μν |F_p|². Same for [Wμ,Sν] with sign coefficient −t/4. For fixed ν, different μ terms have distinct displacements and hence orthogonal; gamma matrices for different planes or axes orthogonal in spin trace (norm²4); odd/even spin degrees orthogonal. Therefore
 ||C_even||_HS²≤2 F2²,  ||C_odd||_HS²≤4 F2²,  ||C||_HS²≤6 F2².
These are exact actual lattice global counts, not generic operator norm.

Cyclic trace and HS Cauchy give
 |ν| ≤(6F2²/π) ∫₀∞ dt / [(l0+t²)² sqrt(h0+t²)]
with l0=.79979,h0=.49979 (using ||H_W(H_W²+t²)^−1||≤(h0+t²)^−1/2 and ||R_t||≤(l0+t²)^−1). Even crude h0≥.49,l0≥.79 yields finite universal bound, but it is vastly too large to force ν=0 from S<7.5 (F2²<60). For example replacing sqrt(h0+t²)≥sqrt h0 gives coefficient ≤ 6/(π sqrt h0)·π/(4 l0^1.5)≈3.0, versus desired <2/60≈.0333 given even index. Thus simple gap+HS two-curvature trace is off by almost two orders of magnitude. Stronger local kernel geometry/spin orientation is essential. In particular one cannot infer small action trivial index merely from the exact absence of zero/one-curvature terms.

Potential sharpening: scalar L is quantization of flat symbol ω²(p)=1+2Σ_{μ<ν}(1−cos pμ)(1−cos pν), and constituent covariant shifts almost commute under original cap. Use exact ordered Fourier functional calculus Q_U(f)=Σ fhat(n) T1^n1···T4^n4, whose product defect satisfies ≤ε Σ |n| |m| |fhat(n)| |ghat(m)| by elementary path swaps. A resolvent parametrix with numerical weighted ℓ1 Fourier norm could reduce actual R_t local trace to flat momentum integral with explicit O(ε) error. MUST retain arbitrary plaquette momenta (fixed cap does not imply slow variation); topology quantization cannot be inferred from a constant curvature principal symbol. Leading two-curvature trace kernel includes transported plaquette pairs with actual shifts; need a uniform ℓ2 bilinear bound e.g. momentum/orbit coefficient plus absolutely summable path discrepancy. This remains open; action threshold and infinite-lattice index transfer not established.
