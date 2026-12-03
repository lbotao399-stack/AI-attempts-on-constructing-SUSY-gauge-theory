# Actual ordered thermal gap-spectrum suppression on complete physical source words

D10 Issue #301 / PR #304, input a1ef3ea4512f167b05bc24b0a8a600f69c6eee53, [thermal_time_tube.md](thermal_time_tube.md) (T1–T3). Human Renko6626; native ChatGPT Astra (fresh_scope_audit); independent native review (proof_audit). No Codex. Original AP/P Wilson–Majorana signed physical trace, complete grouped-source contacts and saturation retained.

## Actual finite ordered spectral distribution

Fix n≥2 complete time-translation-identical gauge-invariant bounded slice groups as in T1, including the frozen nonseparable spatial kernel with projective price B=A_G c^r p_s of joint_tests (2),(4),(8). Let d=n−1 and express the previous holomorphic function in independent complex gaps w_j (j≤d), with closing gap P−Σw (P=Na). Its domain is Re w_j>0, ΣRe w_j<P, and |A_{a,P}(w)|≤B. For x in the real simplex and Schwartz test φ in R^d, set
```
S_{a,P,x}(φ)=(2π)^−d∫ A_{a,P}(x+iτ) hatφ(τ)dτ,
hatφ(τ)=∫ e^{iτ·ω} φ(ω)dω.
```
This is a tempered distribution in frequency with |S_x(φ)|≤B(2π)^−d||hatφ||_1; no positivity claimed. Use the previous finite positive spectral truncation T_M keeping true Z. Its cyclic matrix expansion equals Σ_i c_i exp(−Σ_{j≤d} w_j ω_{i,j}), where c_i=Z^-1 λ_{i_n}^N ∏_{k=1}^n (O_k)_{i_{k−1},i_k}, i_0=i_n, E_i=−log λ_i/a and ω_{i,j}=E_{i_j}−E_{i_n}. Positive λ only; zero eigenvalues excluded by positive real gaps. Common rescaling cancels differences and Z. Fourier inversion gives S_{M,x}(φ)=Σ_i c_i exp(−x·ω_i)φ(ω_i). Terms need not be real or nonnegative, and their infinite absolute sum is NOT assumed. For arbitrary x,y in simplex and compact smooth φ, the finite formula implies
```
S_x(φ)=S_y(e^{(y−x)·ω}φ).                              (G1)
```
Pass to T by dominated Fourier integration: T2 gives pointwise convergence for each τ, uniform B applies to every truncated trace with unchanged denominator, and both compact φ and exponentially weighted compact φ have integrable Fourier transforms. The prior nonseparable spatial Fourier sum may be interchanged by its absolute summed B price. No cutoff/volume bound on spectral truncation is needed to establish this exact identity.

## Quantitative finite-period negative gap suppression

Let φ have fixed compact support K⊂{ω:ω_j≤−ε}, ε>0. Fix integer q>d/2. For 0<t<P−Σx use y=x+t e_j in G1. Writing ψ=e^{tω_j}φ, integration by parts gives (1+|τ|²)^q hatψ=hat[(1−Δ)^qψ]. Thus ||hatψ||_1≤C_{d,q}|K|e^{−tε}(1+t)^{2q}||φ||_{C^{2q}}: the product rule costs t per derivative, the multiplier (1+|τ|²)^−q is integrable, and derivatives are supported in K. Consequently
```
|S_{a,P,x}(φ)|≤C_{d,q,K} B e^{−tε}(1+t)^{2q}||φ||_{C^{2q}}.   (G2)
```
Choose t=(P−Σx)/2, uniformly in cutoff, spatial volume and inverse eigenvalue scales. For compact tests outside [0,∞)^d, compactness gives ε>0 such that each support point has some gap ≤−2ε. A fixed smooth partition subordinate to {ω_j<−ε} splits φ into d such tests, with constants independent of period. This is actual signed finite-temperature distributional suppression, NOT total variation of signed spectral coefficients or a positive measure. The finite checker exhibits negative coefficients.

## Conditional common hierarchy limit and boundary

At fixed P, if the common D04 real distribution exists for this frozen spatial kernel, T3's local analytic uniqueness supplies A_P(w) from that hierarchy; no new source-specific diagonal. Dominated Fourier pairing with uniform B transfers G1/G2. If the common D10 outer P→∞ distribution also exists, the prior normal-family theorem yields A∞ on Re w_j>0 and the same B. Dominated Fourier integration gives S∞,x and G1 on all positive x,y. For fixed x and compact φ outside orthant, G2 with growing t gives S∞,x(φ)=0. Hence ordered gap frequencies have distributional support in [0,∞)^d. No positive multiword measure premise is needed.

Fix x0>0. For compact φ, G1 gives S∞,x(φ)=S∞,x0(e^{(x0−x)·ω}φ), which as x→0 in all positive coordinates converges in the test topology to S∞,x0(e^{x0·ω}φ). Since |S∞,x(φ)|≤B(2π)^−d||hatφ||_1 uniformly on Schwartz tests, approximate any Schwartz φ by compact cutoffs in Schwartz topology. There is a unique tempered limit S∞,0 on Schwartz tests, still supported on [0,∞)^d. The imaginary-gap inverse Fourier boundary is represented by a bounded L∞ function of norm ≤B: the induced functional on Schwartz τ tests is bounded by B||g||_1, extends to L1 and yields the unique L∞ representative, with weak-* convergence by density (no sequence dependence). This does not assert pointwise imaginary-time limits, continuation across collapsed gaps, identification of different orderings at equal time, or deletion of intra-group contacts. Tied original Euclidean lattice values use the complete joint map from T1. No arbitrary time-varying shape, local spatial delta, physically divergent composite, or full source radius is added.

## Scope

Original signed physical trace and exact grouped source bound: joint_tests.md (1)–(8); T1–T3 supply actual complex gaps and truncation. PR #289 at 2dd91e60a287d2b99a0e5566d4e98fb16c908545 D08 treats reflected two-block autocorrelation with positive scalar spectral measure, detailed balance and conditional OS contraction; #288 is charge infrared. Here arbitrary ordered complete bounded slots, no B*=B positivity or reflected norm assumption. November QCD donor 53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7, MassiveBridge/Tubular.lean analytic_interior and lens_support require completed continuum cone/cap; Euclidean.lean 110–160 supplies continuum assumptions. This proof gives temporal gap frequency support conditional on common limits plus unconditional finite-P suppression, not spatial momentum support, full relativistic spectrum, locality, D08/D10 closure, tuned mass or continuum existence. No changes to AP or signed normalization. Finite exact checker: Gaussian integer four-state spectrum and 3–5 operators, not proof of infinite-dimensional analysis.

