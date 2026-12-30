# Exact axial tensor divergence, same-profile physical g_F readout, and transverse NLO indeterminacy
Independent OpenAI Dot GPT-6 /root/944_ward_math, 27 December 2026 UTC. No repository or grade edits. Uses the actual common ordinary local fields, not a new bare scheme or a claim of full anomaly-density matching.

Pins: [Running](overlap_running_witness_dec25.md) blob fc25eb5e0e1942bc56f8295f3e91f6762e24fed1, (18)–(23), especially (19)–(21); [Algebra](overlap_supercharge_algebra_dec25.md) 5d6e73239bb2937d3225e85794f27910c7446791 (17)–(18); #955 Older 9619a59c52f07cfea9d24405b46bfa1a675e0575 and #971 Operators 5fdc4007b02847b5bae766d53876d553a19fee4e, singleton covariant ordinary physical fields; exact relative reader `np-exact-positive-anomaly-curvature-reader-dec27.md` §§2–5; operational g_F `np-fixed-physical-scheme-absolute-obstruction-dec27.md` §1; npcoef axial bare loop `np-literal-overlap-axial-mixing-bare-loop-dec27.md`, independent audit `np-literal-overlap-axial-mixing-independent-audit-dec27.md`. The physical R current versus Running's neutral axial bilinear A is the unique vector line on the matched lower six bilinears, fixed nonzero constant conversion and phase, not a claim that the independent original raw lattice Noether current has already been matched to that line.

## 1. Exact two-point divergence in the native tensor sign
For the separated continuum axial-vector two-point G_{μν}(x), translation and Spin(4) covariance force the tensor form
```
r=|x|, n=x/r, t=log(1/r),
G_{μν}(x)=r^-6[a(t)(2n_μn_ν−δ_μν)+b(t)n_μn_ν].
```
O(4) axial parity gives the same structure: two pseudovector signs cancel. Even proper rotations alone suffice for this rank-two form, by the little group of a nonzero vector. The notation uses a separate t-dependent a(t), not the supercharge translation normalization or lattice spacing. It has the exact native sign of Running(21): a positive free normalization, b=0. If one instead writes r^-6[Aδ+Bnn], then A=−a, B=2a+b, C=B+2A=b. Derivatives may be read distributionally away from r=0, or as ordinary derivatives when the separated kernels are smooth.

Computing ∂_μδ_μν, ∂_μ(n_μn_ν)=3 n_ν/r, dt/dr=−1/r gives
```
∂_μ G_{μν}(x) = r^-7 n_ν H(t),
H(t)=−a'(t)−b'(t)−3b(t).
```
The second divergence acts on the field at origin, so translation invariance supplies a **minus** on the second derivative:
```
D(x):=⟨(∂·A)(x)(∂·A)(0)⟩ = −∂_ν∂_μG_{μν}(x)
     = r^-8 d(t),    d(t)=H'(t)+4H(t).
```
Equivalently d=−a''−4a'−b''−7b'−12b, or d=4A'+A''−12C−7C'−C'' in npcoef's δ-sign convention. These are separated distribution identities. Diagonal contact additions do not affect them. If the independently normalized physical donor index density q_D is matched to divergence with a declared fixed factor, D is that factor squared times its separated self-correlation (with same phase convention, not an absolute-value square of a signed Euclidean correlator). Existing exact lattice Ward and bare mixing do not alone supply that separate matching.

## 2. A finite-profile version directly for Running g_F (no pointwise UV limit needed)
Use exactly the smooth nonnegative separated joint test F of Running (18)–(23), I(F)=∫F(u,v)|u−v|^-6>0, F_r(x,y)=F(x/r,y/r) up to translation. Denote d_{uv}=|u−v|, n_{uv}=(u−v)/d_{uv}; all derivatives of these angular functions bounded on support because of separation. Define
```
⟨h⟩_F(t)=I(F)^−1∫du dv F(u,v)d_uv^-6 h(t−log d_uv).
a_F=⟨a⟩_F, b_F=⟨b⟩_F, H_F=⟨H⟩_F, d_F=⟨d⟩_F.
```
This is convolution with one compact normalized positive log-radius measure. From trace and rank-three transverse projector,
```
A_F(t):=−r^-2 W_a(r)/(2 I(F)) = a_F(t)− b_F(t)/2,
a_F(t)= −r^-2/(3 I(F)) Σ_{μν} ω(A_μ A_ν; [F(δ_μν−n_μn_ν)]_r).
d_F(t)= I(F)^−1 ω((∂·A)(∂·A); [F d_uv²]_r).
```
Check scaling: r^8 from dxdy, r^-6 from vector G gives r², whereas divergence pair r^-8 cancels integration factor; multiplying divergence profile by d_uv² produces the **same** weight d_uv^-6. Thus there is no unknown change in radial profile between the two probes. All tests are admitted smooth compact separated joint profiles on the actual lower field hierarchy. In particular this definition uses actual source distributions, not a restriction to value at some separation or a model fit. Differentiation in t commutes with the convolution, so exactly
```
H_F=−a_F'−b_F'−3b_F,  d_F=H_F'+4H_F.
```

The physical divergence smallness d_F=O(t^-2) follows in the matched physical R line from the already existing positive spectral anomaly relation, rather than requiring separate bare q_D matching. On the physical reflected scalar profiles,
dμ_{∂R}=(4/9) s(|bar r_A|² dμ_φ+|r_A|² dμ_barφ), s=E²−|p|², by exact double descendant and opposite-branch orthogonality. With a fixed real Euclidean reflection convention this is the associated signed separated derivative of the scalar two-point distribution. The Fourier multiplier s is the Euclidean Laplacian away from contacts, as on e^{-Ex4+i p·x}. Running(19) gives scalar pair two-point size O(r² t^-2) on each fixed separated smooth profile, including derivative profiles. Applying the Laplacian to that profile costs r^-2 and hence gives O(t^-2). For arbitrary F separated, finitely cover support by position boxes whose two members are separable by a coordinate plane (every pair has one differing coordinate, and separation is compact); use singleton rotations/translations and joint smooth Fourier expansion with a summable C^k bound from Running/Operators. Polarizing the reflection measure identities then applies on each such test. Multiply by d_uv², still compact smooth, to conclude magnitude O(t^-2). No claim of a pointwise UV estimate for a general unsmeared kernel or raw microscopic density. If q_D is later independently matched, its self-correlation provides an alternative measurement of the same d_F; the above uses normalized physical divergence itself. The constant R-to-A conversion affects d_F by a fixed square but not its rate.

## 3. Volterra inversion: what the anomaly and the transverse measurement determine
For fixed t0 the exact smeared ODE solves
```
H_F(t)=e^{-4(t−t0)}H_F(t0)+∫_{t0}^t e^{-4(t−s)}d_F(s) ds,
b_F(t)=e^{-3(t−t0)}[b_F(t0)+a_F(t0)]
       −a_F(t)+3∫_{t0}^t e^{-3(t−s)}a_F(s)ds
       −∫_{t0}^t e^{-3(t−s)}H_F(s)ds.
```
The integration by parts is exact, or weakly distributional after smooth convolution. Thus if complete transverse amplitude a_F and physical divergence d_F are measured, they determine the trace normalization A_F up to homogeneous terms e^-3t,e^-4t. The ambiguity is flat in g²∼1/t; not a finite renormalization uncertainty at O(g²). No boundary condition at infinite t or assumption of mass gap. A homogeneous power tail could matter for genuinely flat corrections.

In particular if an independent absolute transverse measurement proves
```
a_F(t)=a0+a1/t+o(1/t),   a0=𝔞>0,
d_F(t)=O(t^-2),
```
then H_F(t)=O(t^-2). The exponential convolution of a0+a1/t+o(1/t) equals a0+a1/t+o(1/t) after multiplying by 3: split s∈[t0,t/2] (exp small) and s≥t/2 (uniform small relative remainder, 1/(t−u)−1/t=O(u/t²) for u≤t/2). Hence b_F=o(1/t), so
```
A_F(t)=a0+a1/t+o(1/t).
```
No differentiation of the asymptotic error has been assumed. This also proves that same F normalized by trace or by transverse projection gives the same NLO coupling under that amplitude hypothesis. If actual a_F only known to tend to a0, H_F still O(t^-2), but b_F only o(1), not an amplitude through 1/t. Existing leading Running(19) gives a0. Leading relative shape at any fixed dilation does not determine a1: for a0+a1/t the dilation difference is O(t^-2), below an O(g²)=O(t^-1) comparison. The full physical next-order transverse amplitude is therefore the substantive missing measurement.

## 4. Positive conserved transverse counterexample to the inference from anomaly alone
At the level of covariant two-point constraints, the unknown transverse term is real, not just an algebraic formal freedom. A positive-spin-one spectral addition may be made independently of any longitudinal/anomaly measure. Use a generalized-free conserved (pseudo)vector with Minkowski spectral tensor (using η=diag(+,-,-,-) in this spectral-model sentence; equivalently pμpν+sημν in the user's −+++ convention) ρ_T(s)(pμpν−sημν) on the positive mass shell; it is positive on the three spatial spin-one components in the rest frame and has zero p contraction. Choose the same Euclidean current phase/reflection as native A (multiplying by the required phase with conjugate involution does not change positivity of the reflected form). Its separated Euclidean kernel, up to that fixed phase, is
```
C^T_{μν}(x)=(δ_μν Δ−∂_μ∂_ν)∫_0^∞ ρ_T(s) Δ_s(x) ds,
Δ_s(r)=√s K_1(√s r)/(4π²r).
```
Every s term has exact divergence zero away from x=0 because ΔΔ_s=sΔ_s; Wightman divergence is exactly zero as distribution, and Euclidean transverse extensions can preserve the zero by local subtraction. It is polynomial-bounded positive spectral data, no new physical pure SYM construction. Take ρ_T(s)=c/[log(e+s/Λ²)], c>0. At x on time axis the transverse diagonal coefficient has magnitude
```
r^6 C^T_{ii}(x) = (1/(2π²)) ∫_0^∞ du
  [u^4 K_1(u)+u^3 K_0(u)+2u² K_1(u)] ρ_T(u²/r²).
```
The kernel is strictly positive, integrable at zero and exponential at infinity. With t=log1/r, tρ_T(u²/r²)→c/2 for every u>0. Justify dominated limit by splitting u<e^-t/2 (power-small mass even after t factor; K_1~1/u), and u≥e^-t/2 (tρ bounded uniformly), then dominated convergence. The three integrals are 16,4,4 respectively from elementary Gamma-Bessel moments, giving
```
r^6 |C^T_{ii}| = 6c/(π² t)+o(1/t).
```
Thus adding this positive conserved component changes the native transverse a1 and the trace a1 by a nonzero amount while preserving divergence self-correlation exactly and the tree leading value a0. To realize arbitrary small signed shifts in a family choose positive ρ(s)=c0+c1/log(e+s/Λ²), fixed c0>0, |c1|<c0, with a fixed identical longitudinal spectral measure. The leading constant is 12c0/π² and the tunable term is 6c1/(π²t). This is a counterexample only to the inference from separated two-point tensor, positivity, divergence identity and leading transverse normalization, not a second solution of the microscopic SYM generator/algebra constraints. In actual pure SYM the transverse spectral function is dynamical data, not freely adjustable once all source limits are fixed.

## 5. Exact physical g_F and finite scheme comparison
Running(23) defines mathsf g(r)=sqrt(−4W_+-/W_a): with B_F=r^-2 W_+-/I, g_F²=c_F sqrt(2B_F/A_F), fixed c_F=(4π²/3)sqrt(𝔞/(2𝔟)), has g_F²~(4π²/3)/t. The profile F, field normalization and asymptotic constants are part of this exact measurable prescription; an already fixed exact g_F has no freely selectable analytic or flat redefinition. To extract its first finite relative coefficient, if B_F=𝔟 t^-2(1+b1/t+o(1/t)) and a_F=𝔞+a1/t+o(1/t), then
```
g_F²=(4π²/3)t^-1 [1+(b1−a1/𝔞)/(2t)+o(1/t)].
```
The anomaly d_F data cannot supply a1. Even exact matched q_D self-correlation leaves arbitrary positive transverse spectral modifications in the kinematic test. Measuring transverse a_F only at tree/leading scale or measuring only its leading dilation slope is insufficient. A transverse *absolute* same-profile NLO amplitude from actual same-history current renormalization is required; then formulas above remove the nonlongitudinal ambiguity at this perturbative order, but still require b1. A finite change J→(1+c g²)J, q_D→q_D+c g²∂J at fixed renormalization scale preserves local unit-charge Ward and integrated index, and shifts transverse squared amplitude at order g² while leaving leading q_D² of order g⁴ unchanged. Once literal donor q_D and physical current matching are separately fixed that change is not permitted in the same prescription, but comparing schemes without that identification is ambiguous. This is logically distinct from the generalized-free transverse counterexample, which preserves full separated divergence data.

No additional BRST/holomorphic theorem, κ/g² correction, or actual g_F NLO value inferred. The exact smeared ODE provides a direct target that uses the original physical profiles and anomaly normalization, and can be checked without reconstructing unsmeared correlators. Signed /root/944_ward_math.