# Qiu axial/diagonal reflection rigidity: four-dimensional conditional extension and normalization boundary

D06 Issue #300 / PR #303, input 3f6c75cc86da7bab2506385b46600397c365472d. Human Renko6626, native Astra fresh_scope_audit, independent proof_audit, root replay. No Codex. External preprint Zhongpu Qiu, [arXiv:2611.35889v1](https://arxiv.org/html/2611.35889v1), Nov 26 2026, Theorem B, §4 Lemma4.2/Theorem4.3: verified angular mechanism conditionally, not claiming the donor's entire compactness theorem transferred.

## Conditional d≥3 angle rigidity

Let C(p) be continuous real signed-permutation invariant on R^d\{0}, bounded on {|p|≥η} for every η>0. Assume for each axial normal e_i and diagonal n=(e_i−e_j)/√2 and fixed transverse k⊥,
S(Z)=C(√Z n+k)=b+∫ξ(ds)/(Z+s), b≥0, ξ≥0, ∫ξ/(1+s)<∞, Z>0.
Such unsubtracted Stieltjes restrictions themselves imply the exterior bound: positivity and coordinate monotonicity permit decreasing every coordinate except the largest to zero, then decreasing that to η/√d, using continuity off origin.

For fixed coordinate plane and nonzero spectator z∈R^{d−2}, Gaussian-average log radius:
Ψ(θ)=∫γ_σ(v−a0) C(e^v cosθ,e^v sinθ,z)dv.
Quarter turn period π/2. Normal angle α=0 or −π/4; u=θ−α. On each vertical strip kπ/2<Re u<(k+1)π/2 use s=sign(sin Re u) sin u, Re s>0, principal log branch. On the real interval shift w=v+log s:
Ψ=∫γ_σ(w−a0−log s) S_w(cot²u)dw,
S_w(Z)=C(e^w√Z n+sign(sin Re u)e^w e+z), e horizontal orthogonal. This is a scaled Stieltjes restriction. cot²u lies off negative real cut in strip, and S_w(1) uniformly bounded by fixed |z|. Continuity in w on slit follows Vitali from real continuity + local bounds; Gaussian domination yields holomorphic integral. Charts have disjoint omitted vertical lines; overlap real segments identify integrals and glue to an entire π/2-periodic function.

Choose chart |sin 2 Re u|≥1/√2; cot²u→−1, |Im cot²u|≥c e^-2|Imθ| for large imaginary part. Stieltjes weighted bound |S_w(Z)|≤M sup_s≥0 max(1,(1+s)/|Z+s|) gives O(e^{2|Imθ|}); Gaussian integral absolute cost ≤e^{π²/(8σ²)}. Entire Ψ ≤C e^{2|Imθ|}. Shift contour in Fourier modes m∈4Z: all nonzero vanish. σ↓0 returns pointwise by continuity and Gaussian domination. Then nonzero transverse spectator can tend to zero at nonzero p, yielding all plane rotations hence SO(d). This part of Qiu's conditional §4 mechanism works d=4. It assumes actual continuum spectral line representation; no d-dimensional lattice compactness proof imported. Any Fourier distribution at frequency zero or contact renormalization needs separate control.

## Twice-subtracted dispersion and physical borderline

Composite scalar may have Fourier growth p² log p in d=4, incompatible with unsubtracted Stieltjes. Consider instead twice-subtracted line
S(Z)=c0+c1(Z−1)+(Z−1)²∫ ξ(ds)/[(Z+s)(1+s)²], ξ≥0, ∫ξ/(1+s)^3<∞.
Rescaling cZ, c>0, preserves this class via positive pushed measure c^-1 ξ(c ds), recenter constants at Z=1. Kernel equals 1/(Z+s)−1/(1+s)+(Z−1)/(1+s)²; S convex real Z>0. M=sup_[1/2,3/2]|S| bounds |c0|, |c1|≤4M by secants. Central second difference h=1/2:
S(1+h)+S(1−h)−2S(1)=∫ 2h²/[b(b²−h²)] ξ(ds)≥2h² ∫ξ/b³, b=1+s.
Thus integral ≤8M. On compact slit sets, |S(Z)|≤C_Z M; near −1 (1+s)/|Z+s|≤1+|1−Z|/|Im Z| gives |S(Z)|≤C M(1+|Im Z|^-1).

If |C(p)|≤C_η(1+|p|^γ)(1+log(2+|p|))^r on exterior, 0≤γ≤2, r≥0, then real sup M_w≤C_z(1+e^{γw})(1+|w|)^r. In same angle charts Gaussian center is a0+log|sin u|=|Imθ|+O(1) at large imaginary part, giving integral M_w against absolute shifted Gaussian ≤C e^{γ|y|}(1+|y|)^r. Combining slit bound yields entire Ψ growth C(1+|y|)^r e^{(2+γ)|y|}. Fourier shift eliminates |m|>2+γ. For γ<2 all nonzero quarter-turn harmonics disappear. For γ=2, only m=0,±4 survive; signed-permutation reflection removes sine, so real plane angular restrictions A(radius,z)+B(radius,z) cos4θ. Gaussian narrowing yields this form for C itself (coefficients from θ=0,π/4). Improvement C(p)=o(|p|²) uniformly at large |p| similarly gives o(e^{4|y|}) and excludes m4, but generic p² log p does not. No general proof that borderline m4 is absent.

One finite ansatz obstruction: hypercubic P4(p)/(p²+M) with P4=A Σp_i⁴+B(p²)²+C1 p²+D, M≥0. For each line, subtractions don't change spectral residue at pole Z=−(|k|²+M). Radial polynomial part constant there. Axial with transverse v gives Σp_i⁴ at pole 2v⁴+2Mv²+M², forcing A≥0 from nonnegative residue at large v. Diagonal normal and transverse v(e1+e2)/√2 gives Σp_i⁴=(Z²+6Zv²+v⁴)/2, residue polynomial −2v⁴−2Mv²+M²/2 forcing A≤0. Thus A=0, no anisotropic noncontact in this simple single-relativistic-pole class. NOT proof for general subtracted spectra. Potential next: classify pair harmonic restrictions in squared variables on fixed radial shells and constrain spectral discontinuities; not proved.

## Prior auxiliary product Gaussian fails diagonal RP exactly

See rp_angular_nonimplication.md. For periodic one-dimensional massive G(j)=c(r^j+r^{N−j}), 0<r<1, all even N with 1≤h<d and d+h<N/2. Diagonal reflection swaps 1,2. Strict half points x=(d,0,0,0), y=(d+h,h,0,0) produce equal reflected diagonal entries G(d)²G(0)²; offdiag G(d−h)G(d+h)G(0)². Difference G(d−h)G(d+h)−G(d)²=c²r^N(r^{2h}+r^{-2h}−2)>0. Negative (1,−1) reflected Gram, also for q=s+ε sin X because centered covariance is strictly increasing e^-v sinh C. Exact rational finite controls in verifier. Thus earlier RP negative control is explicitly missing donor diagonal site mirror, not contradiction to Qiu.

## Actual D06 application remains open

Qiu Theorem B assumes a fixed scalar nonnegative normalized kernel on Z³ with PSD and axial AND diagonal site-mirror RP; even if uniform constants extend to a triangular sequence, original finite P torus with R~N/P is not large torus relative to test scale. Physical H3 a²Σ translates to a^-2 χ_R times susceptibility-normalized angular difference. Donor qualitative o(1) only pays physical if a^-2 χ_R bounded or significantly faster quantitative angular convergence; neither shown. Actual centered q covariance pointwise nonnegativity not proved, and rational tagged q not automatically native scalar RP even after collar localization. Diagonal positivity separate. Native local reflected mass marks, loss of contacts and spectral integrability need independent proofs; full source/volume and tuned trajectory absent. Qiu d4 conditional theorem or auxiliary finite control is no D06 closure or score.

