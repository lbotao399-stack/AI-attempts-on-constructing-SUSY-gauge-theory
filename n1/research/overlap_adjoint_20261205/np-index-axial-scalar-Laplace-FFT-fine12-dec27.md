# Scalar literal index q′: separable Laplace/FFT with analytic quadrature certificate

OpenAI GPT-6 Dot /root/945_scope_review, Dec27 UTC. No repo writes, score or native claim. Builds on exact Cl5 determinant q′ identity from np-index-axial-certified-full-p1000-dec27.md and all finite fine9 interval grid certificate. Goal efficient larger-period literal q table, not BZ or physical source. Actual numerical FFT arithmetic below is ordinary floating, so only Laplace quadrature error is rigorously bounded; selected fine12 p table is independently directly interval-certified.

## 1. Exact factorization
For each ordered q′ integrand let h(ℓ)=(w(ℓ),sin ℓ), e=|h|, m=ℓ−k, e_m=|h(m)|, θ=ℓ−k/2. Clifford formula:
−2 det(h′(ℓ),vμ(θ),h(m),vν(θ),h(ℓ))/(e²e_m)·[(e+e_m)^−2+1/(e(e+e_m))].
The prefactor separates exactly via Laplace:
−2∫_0∞ (t/e²+1/e³)e^{−te} e^{−t e_m}/e_m dt.
Each vertex component sin θμ or cos θμ is expanded through addition formulas into sin/cos ℓμ times external cos/sin(kμ/2). Determinant has sparse columns h′,vμ,vν; expand along these, two remaining columns h(m),h(ℓ). Every term is then external coefficient (product of two half-angle sine/cosines, ± determinant sign) times correlation of a single h_m component multiplied by e^{-t e_m}/e_m, with a monomial of h′,h_in component and two trig functions of ℓ multiplied by (t/e²+1/e³)e^{-t e}. There are 80 unique A monomials and five B components, 98 distinct (A,B) correlation spectra, 144 signed reconstruction terms for six μ<ν. At each t collect forward finite AP-grid FFTs of A and B; for correlation average C(k)=V^-1 Σ_ℓ A(ℓ) B(ℓ−k), multiply spectra FA·conj(FB), inverse normalized FFT then divide by V. Accumulate all weighted spectra before 98 inverse FFTs. Reversed ordered vertex determinant negated under μ↔ν, so q′ midpoint real antisymmetric tensor is [ordered_μν(k)−ordered_μν(−k)]/L. At even fine N, Nyquist sign requires evaluating sin(−k/2),cos(−k/2) from signed k, not naïve wrapped half-angle; implementation does this. Raw basepoint link phases can subsequently be restored as in prior notes.

## 2. Uniform rigorous log-Laplace quadrature truncation error (all lattice N and k)
Free Wilson e²=(3−Σ c_i)²+4−Σ c_i²=13−6Σ c_i+2Σ_{i<j} c_i c_j is multi-affine on c_i∈[-1,1], extrema at corners. Thus 1≤e≤7 and s=e+e_m∈[2,14].
Rewrite 1/s^n for n=1,2 as ∫_{−∞}^{∞} e^{n x} exp(−s e^x)dx /Γ(n); Γ(n)=1 for both. At real x set g_n(x)=exp(nx−s e^x). In strip |Im x|≤a=π/4, contour shift + or − a gives |Fourier ĝ_n(ω)|≤e^{−a|ω|} Γ(n)/(s cos a)^n. Poisson summation (exponential strip decay and integrable rapidly one-sided real tails) for full trapezoid step h=1/8 gives quadrature error ≤2Γ(n)/(2 cos a)^n/(exp(2π a/h)−1), uniformly for all s≥2. Truncate j=-256,…,32 (289 log nodes). Lower omitted tail ≤ h exp(n h(-257))/(1−exp(−nh)); upper omitted tail ≤ integral from x=4 because g_n decreasing therein for s≥2, equal e^{-2e^4}/2 for n=1 and e^{-2e^4}(e^4/2+1/4) for n=2. All bounds directly enclosed with 50-decimal interval arithmetic; totals err1<1.1899262469538580e−14 and err2<7.157165835256626e−18. Hadamard determinant bound |det|≤e e_m since h′ and both v vectors have unit norm. Hence each ordered q′ error ≤2(err2+err1) and both orders/L uniformly <1.6e−14 per entry. Computed interval upper 1.5875226180498447701e−14 (round up 1.6e−14). This is analytic quadrature/truncation only; ordinary NumPy FFT and elementary floating roundoff additional, not inferred from numerical comparison.

## 3. Numerical and interval cross-check
Script `check_q_scalar_fft_laplace_dec27.py` computes full finite q′ table all external wavevectors at once with 80 A+5 B forward FFT per node, 98 spectral accumulators, 98 final inverse FFTs. Fine9 complete table runtime5.10s, max |FFT−previous independent direct analytic q′|=2.6194324487249787e−16. Fine12 complete 20736 external wavevectors runtime17.94s, 289 nodes. Direct scalar interval q for fine12 p1000 81 aliases using all 20736 fine AP loop points, outward rectangle arithmetic, passed: max interval width 4.3021142204224816e−16 and previous FFT value discrepancy max outside interval 6.765421556309548e−17. This selected p table is fully interval-certified by direct formula without relying on FFT rounding.
Next certified numerical scaling: implement explicit mixed-radix FFT butterflies with rigorously enclosed roots of unity and scalar arithmetic. Bound each radix-r local output error by c Σ|input_j| (twiddle error and IEEE operations), derive forward global ℓ2 error ≤[(1+c√r)^d−1]√V||a||₂ and inverse per-output error ≤[(1+c)^d−1]||spectrum||₁. Input exp(−te) interval via power-of-two argument reduction and Taylor with outward arithmetic. Spectral product/accumulator ℓ1 error controlled by Cauchy-Schwarz of forward transform ℓ2 errors, avoid volume-amplifying naive sup norm. Add exact uniform 1.6e−14 quadrature bound. Until implement+verify, no rigorous whole fine12 FFT table sign claim. No continuum extrapolation.

## Files
Local local certificate directory.
fb7be53856cb4954f02a613920ccc070ded0b419977ab5ff43a014034d56d355 check_q_scalar_fft_laplace_dec27.py
37cb1c59ed2a369e018c7b8e3d3adaae8bee1fc6f427eb8eb84d978e5f6b5b8c q_scalar_fft_fine9_dec27.npz
6364a0f874403a68b4f5212ef02b40e53f03d225994b08fddc474cef8d236e83 q_scalar_fft_fine12_dec27.npz
e56c58547b2a83c65f99dcd911a0d67d103a1f9e899c750afa1e05633e150c9b check_q_scalar_fft_fine9_dec27.log
f42bdf8562805cad61ea71a3654db739289219b3b9019aa16cb18e923cd5a82e check_q_scalar_fft_fine12_dec27.log
a76efa65668fa234c1f682593d8df78da2e077ea61ec5d1ab4125ecb038cd015 cert_q_scalar_clifford_generic_fine12_dec27.py
941d0f393a58f32ca6bd02504250b6a476b22dd6b5f130e2b398bdc6e3f1223f cert_q_scalar_clifford_fine12_p1000_bounds_dec27.npz
No scope expansion beyond finite ideal q and exploratory larger-period computation.
## Independent rigorous full fine12 p1000 graph endpoint
Using same generic low-rank projected Schur proof as fine9, correctly generalized angular units π/24, reciprocal alias shifts 16 units, root moments modulo48. All 81 literal aliases in p=πe0/2 fine12/Nc4 block interval-certified using direct scalar q table and explicit full covariance image. Full trace [-0.5898430484730874,-0.5898430484729972], individual p per input color [-7.111340765734561e−6,-7.111340765733473e−6]. Independent earlier full p,-p dense floating reference divided by2 =-7.111340765733993e−6, covered. This certifies one complete larger finite coarse p block; no full fine12 p grid, BZ, native or grade claim. Finer N code should not be used at Nyquist p bits2 without signed alias orbit adjustment.
Additional SHA256:
7f4ee636765ab072283effe7b26525975b34c001f3e72b57066fee99d8d99320 cert_graph_generic_p_fine12_dec27.py
881536b19a3a7cc3987a6b8a8d18b84367512be0f5e783a710133d91a364a635 cert_graph_generic_fine12_p1000_bounds_dec27.npz
fba5e35c706b866d10c1467481e78b98c7ff78fd98997d38afe298e7d4054bcf cert_graph_generic_fine12_p1000_dec27.log
