# Volume suppression of the harmonic neutral Fierz coefficient and ordinary logarithmic Gaussian growth
26 December 2026 UTC. Fixed-β-first finite coefficient from overlap_np_toron_neutral_fierz_harmonic_response_dec26.md. Isotropic even N^4, V=N^4, all-axis AP fermions, periodic gauge, separation x−y=−d e4 with integer 1≤d≤N/2. This analysis concerns the explicit free finite coefficient functions after the β-first theorem, not the actual joint β~log N continuum limit. No repo/score edits.

## 1. Discrete Fourier estimates with AP shift
For periodic smooth-off-zero symbol f(p) on 4-torus with |∂^j f|≤C_j |p|^{−s−j} near zero, 0<s<4, use smooth dyadic shells of radius λ≥c/N. AP grid p=(2π/N)(m+1/2) has no zero and O((Nλ)^4) points on the shell. Discrete Fourier coefficient shell satisfies
 |f̂_{N,λ}(d)| ≤ C λ^(4−s) min(1,(dλ)^−M).
Indeed repeated finite differences in p4 have norm O(N^-M λ^(-s-M)); summation by parts factor |e^{2π i d/N}−1|^-M≤C(N/d)^M for d≤N/2. Smooth cutoffs extend by zero away singularity; lowest λ∼1/N allowed. Sum shells for bound C d^(s−4).

For precise comparison to infinite-volume Fourier coefficient, Poisson on each smooth shell gives aliases at de4+Nn with sign (−1)^{Σnμ}. Integrals of smooth shell at alias bounded C_M λ^(4−s)(1+Nλ |n|)^−M for n≠0, d≤N/2. Sum over n using M>4 and M>4−s, and over shells λ≥1/N; result O(N^(s−4)). Smaller continuum shells total same order and no AP samples. Hence f̂_N(d)−f̂∞(d)=O(N^(s−4)) uniformly in specified d. This proof avoids conditionally convergent absolute direct image sums.

## 2. Harmonic coefficient asymptotics
General time displacement extends H-response by parity exactly:
 L_N(d)=N^-4Σ_AP c1 c2 sin p4 sin(dp4)/(ω h²),
 P_N(d)=P0,03(−de4)=−N^-4Σ_AP sin p4 sin(dp4)/h,
 with m=Σ(1−cos p)−1, ω=√(m²+Σsin²p), h=ω+m.
At p→0, ω=1+O(|p|⁴), h=|p|²/2+O(|p|⁴). L symbol c1c2 sin p4/(ω h²)=4p4/|p|⁴ + symbol remainder order−1, all derivatives with corresponding bounds; P symbol sin p4/h=2p4/|p|²+remainder order+1. Continuum inverse Fourier of 1/p⁴ at nonzero x is −log|x|/(8π²), as checked by Laplacian against −1/(4π²|x|²). Thus sine transform 4p4/p⁴ at positive d gives 1/(2π² d). Likewise P gives −1/(π² d³). Smooth low-momentum cutoff contributes only rapidly decreasing error to nonlocal leading homogeneous Fourier transforms; dyadic remainder estimates yield
 L_N(d)=1/(2π² d)+O(d^-3+N^-1),
 P_N(d)=−1/(π² d³)+O(d^-5+N^-3).
For d→∞, d/N→0 the denominator 3 P_N² positive and nonzero. Exact harmonic β-scaled raw Fierz discrepancy contribution as prior note is 48 L_N(d)²/N^4, and dimensionless protected ratio coefficient magnitude is
 4 L_N(d)²/(N⁴ P_N(d)²)=(d/N)^4 [1+O(d^-2+d/N)].
Thus harmonic effect volume-dilutes even at growing separation, with exact free coefficient power.

## 3. Ordinary nonzero-momentum Gaussian uniform bound
Use exact finite wσμ(p,q) vertex and bσμ,N(k;d) in prior note §4. D0^-1(p) singular order−1 at p0, sign Fréchet derivative smooth in p,q from uniform free H gap, so
 |∂p^a ∂q^b w(p,q)|≤C_ab |p|^(-1-a)|q|^(-1-b)
using torus distances to zero and bounded constants away from zero. Constant-link first variation merely differentiates pure-vector D0^-1(p) in momentum, so w(q,q)=0 exactly. For κ=|k| (periodic torus distance), in bulk |q|>Cκ this implies |∂q^j w(q+k,q)|≤C_j κ |q|^(-3-j), via mean value and simultaneous q derivatives preserving zero at k=0.

Partition q into neighborhoods of 0 and −k with radius cκ (smooth cutoffs) plus bulk. Near either singularity shell λ≤cκ has derivative bound C κ^-1 λ^-1-j; dyadic discrete summation gives Fourier coefficient C κ^-1 λ³ min(1,(dλ)^−M). Bulk λ≥cκ uses order−2 bound, or improved κ λ^-3 if λ≫κ, and comparable shell counts. Summing yields uniformly for periodic nonzero k
 |b_N(k;d)|≤C κ/d if κd≤1,
 |b_N(k;d)|≤C/(κ d³) if κd≥1.
Here q,p lie AP grids and minimum λ~1/N, κ≥2π/N, so no hidden zero-mode assumption. Exact transverse covariance G(k)≤C/κ²; thus C_norm=(192/V) Σ b G b* ≤ C d^-6(1+log d). For κ≤1/d summands ≤C/d², grid fraction O(d^-4); larger κ yields C d^-6 κ^-4, radial logarithm. This is a rigorous uniform bound on the finite Gaussian coefficient.

For lower bound, scale k=K/d with K in nonzero compact region, q=u/d. Leading vertex from D0^-1≈−2iγp/p² and D1≈γμ/2 gives d² b→
 2 ε_{ρμτσ}Kρ ∫ d⁴u/(2π)^4 e^-iu4 uτ/[u²(u+K)²].
Uniform convergence on compact K away zero follows by bounded-region Riemann sums (grid spacing d/N→0), integrable order−1 endpoint singularities controlled by dyadic shell counts, and oscillatory high-u tail via same summation by parts. Choose K along e1, μ=2,σ=3,τ=4: transverse component nonzero. Feynman parameter shift is only spatial; ∫e^-iu4 u4/(u²+M²)^2=i derivative of strictly positive radial Schwinger kernel (16π²)^−1∫_0∞ ds s^-1 exp(−M²s−r²/(4s)) at r=1, strictly negative derivative, integrable uniformly in Feynman t including M=0 derivative. This gives nonzero open K-neighborhood and thus C_norm≥c d^-6 in the regime d→∞,d/N→0. These upper/lower bounds alone suffice for harmonic term negligible relative to ordinary one-loop Gaussian coefficient.

## 4. Sharper leading ordinary coefficient (endpoint pole analysis)
The logarithmic coefficient can be evaluated, not just bounded, in mesoscopic momentum window 1/d≤κ≤δ (fixed small δ>0). Around q=0 (|q|≤κ/4), exact R1 spin vertex factors as smooth prefactor of norm O(κ^-1) times D0^-1(q)=−2iγq/q²+I+O(q). Freeze prefactor at q=0, p=k; derivatives of this prefactor ≤C κ^-2 for first derivative and analogous higher. The resulting difference from frozen pole has symbol bounds C_j κ^-2 |q|^-j (order0), so its Fourier coefficient ≤C κ^-2 d^-4 by dyadic bound. Frozen prefactor approximates continuum D0^-1(k)≈−2iγk/κ²+I+O(κ) and D1(k,0)=γμ/2+O(κ), giving pseudovector pole 2 ε_{ρμτσ} kρ qτ/(κ² q²) with prefactor error ≤C |q|^-1. That latter error contributes O(d^-3). Smooth cutoff on the pole radius κ leaves transform of full qτ/q² at nonzero d with error O(κ^-1 d^-4) by dyadic high-shell integration by parts; Poisson AP sampling error O(N^-3). Multiply frozen 1/κ coefficient. Around q≈−k use p=q+k and get same pole sign (−pρ kτ antisymmetry swaps ρ,τ), multiplied by e^{+ik4d}. Bulk with both ≥cκ has order−2 dyadic error O(d^-4 κ^-2), using four differences. These derivations give uniform mesoscopic approximation
 bσμ,N(k;d)=−i ε_{ρμ4σ} kρ/(π² d³ κ²) (1+e^{ik4d})
                + O(d^-3 + κ^-2 d^-4 + κ^-1 N^-3).
All constants fixed independent of d,N window. In particular relative error against scale κ^-1 d^-3 is bounded C[κ+(κd)^-1+(d/N)^3]. No need to divide by actual leading oscillating factor which may vanish; use this scale in squared-product error estimate.

Actual G(k) differs from continuum transverse projector/κ² by O(κ^-1), harmless at leading logarithm. The leading b is already transverse; sum over σ,μ of epsilon contractions gives 2 |k_spatial|². Hence leading term in 192/V sum is
 (384/(π⁴ d⁶)) V^-1 Σ_{1/d≤κ≤δ} [|k_spatial|²/κ⁶] |1+e^{ik4d}|².
The oscillatory cos part contributes O(d^-6) after dyadic discrete summation by parts for shells λ≥1/d (bound (dλ)^-M for order−4 symbol). Constant part factor2; nonoscillatory lattice sum has angular mean 3/4 and sphere area 2π², so equals (3/(32π²)) log d+O(1) (use Poisson/dyadic smooth partition; sharp endpoint shells cost O(1)). Error products bounded by d^-6 times radial log-weight integral of κ+(κd)^-1+(d/N)^3 and squares, i.e. O(d^-6 [1+(d/N)^3 log d]); hence o(d^-6 log d). k≤1/d and κ≥δ regions contribute O(d^-6) by §3. Result:
 C_norm,N(d)=(72/π⁶) d^-6 log d + o(d^-6 log d),  d→∞, d/N→0.
This coefficient is for SU2, exact finite Fierz source and g=2/√β convention; color and field-order factors are those in 192 normal formula. Accordingly normalized raw ratio β correction magnitude C_norm/(12 P_N²)∼(6/π²) log d, or coefficient (3/(2π²)) log d multiplying g². This is consistent with a relative anomalous scalar-vs-current normalization logarithm but is derived here entirely from the free endpoint vertex, not assumed from anomaly literature.

Together harmonic correction divided by normal coefficient ∼ (π²/6)(d/N)^4/log d→0 for this explicit iterated-limit Gaussian response. This does NOT license removing torons in actual scaling β=β_N~log N: the leading-log saddle proof constants, remainder after multiplying β, and finite source transport were fixed N; normal calculation has a large ordinary log, and when log d comparable to β, higher weak orders/resummation are necessary. Actual physical neutral ratio uses matched operator normalization, no bare Fierz relation alone. Spin2 KJ/qO coefficient requires independent same-history transverse current/curvature matching and o(g²) error. No physical r, κ or nonperturbative correction determined.