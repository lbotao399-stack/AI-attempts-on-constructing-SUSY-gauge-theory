# Original Wilson physical transition tests from a finite matrix with its own mass tangent

Issue #300, D06, Wilson–Majorana only. Human operator Renko6626; native Dot Astra finite-referee derivation (weighted endpoint interpolation also obtained independently by root; sharp pointwise Peter–Weyl kernel comparison supplied independently by the physical-transfer lane, spectral ordering by the finite-algebra lane and lifted tangent simplification by root). Submitted for a distinct review. No Codex. Original R97 PR #303 input c03e89f741c884536a8ded7adde2dd4b97a318fc; R90 actual_mass_slice_residual.md blob 820096e05e7f4f20cba46107a693140e44e1b0e2; parent all-AP/native source pins in the finite-cut review. Conditioning and gauge-law positivity are not presumed here.

**Setting.** On the original fixed finite spatial lattice, on the physical Gauss subspace with all fermion occupations and the original all-AP spin convention, X is the positive, injective, trace-class midpoint transfer at a strict-subpole real mass on the compatible even logarithmic calendar. Original normalization in transfer units is Z=Tr X^N>0. Let P be the projection at an electric midpoint onto every link spin j≤J/2, tensored with the full Fock identity, Q=I−P. P commutes with Gauss, NOT generally with X. The original one-cut theorem (original_electric_slice_tail.md, blob bb5b154421d97e7c542fb6d7441a7f34e2e0a731) gives ε=Tr(Q X^N)/Z ≤ C N³ (2eβ/(J+1))^(J+1) for J+1>2eβ. For J=ceil(β log(2+β)), ε is superpolynomial in N. Use λ_i, p_i=λ_i^N/Z for the original positive spectrum; original X has no kernel. Constants below are absolute unless otherwise stated. The notation P here means the projection, not the physical size Na.

Use the actual additive mass tangent ∂X=X^(1/2) A X^(1/2) at the chosen mass, without differentiating X's eigenvectors. In R90 §1, A is unitarily conjugate to the true full-hole second quantization of (B^(-1/2) f B^(-1/2))^T, B=(1+m)I+W_s≥cI. For the real spatial cosine/sine source with amplitude V_s^(-1/2), ||A||≤C sqrt(V_s). For true two-distinct-slice connected mass readings, center in the corresponding thermal state; equal-time contacts require their original separate term. No assertion about arbitrary unbounded reconstructed fields.

## 1. All pairs in an interior time slice, using the original spectrum

For 0<θ<1 and any subset of eigenpairs, put W_θ(D)=Σ p_i^(1−θ) p_j^θ |D_ji|² over that subset. The full sum at θ=0 is a weighted column square and at θ=1 a weighted row square. Hölder over ordered pairs gives W_θ(D)≤W_0(D)^(1−θ)W_1(D)^θ. Each endpoint ≤||D||²; in particular W_1(QA)≤||A||² ε by the row bound and W_0(PAQ)≤||A||² ε by the column bound. This gives
```
 W_θ(A−PAP) ≤ 2 ||A||² [ε^θ+ε^(1−θ)].
```
It bounds the error of replacing the centered A by the compression of the same centered A, with unchanged *original* spectral weights, even without a pair-ratio cap. A difference of the two weighted squares costs at most 2||A|| sqrt(W_θ(A−PAP)) by Cauchy–Schwarz. For distinct slices with θ=t/N bounded away from both ends, these weights are exactly the physical two-time weights in the positive original mass trace and the comparison pays all fixed polynomial prices. For θ approaching 0 or 1 the displayed exponent must be priced; a fixed physical time separation at growing physical volume does not ensure θ is fixed. This is a truncation estimate, not a bound on the retained transitions. Here and below polynomially many profiles/correlators are permitted only when their stated parameter and norm prices are paid.

## 2. The finite matrix really is a truncation of this transfer

Write Y=PXP on the physical space (extend by zero off P), Z_Y=Tr Y^N. At each mass the projection is the same. If k(U)=exp(β Tr_F(U)/2), its sharp Peter–Weyl truncation k_P is the sum through j≤J/2. Every coefficient of E_J of the companion finite-cut proof is nonnegative, supported on those j, and coefficientwise at most k. By |χ_j(U)|≤2j+1, the sup norm of k−k_P is bounded by k(1)−E_J(1). Since k≥e^(-β),
```
 sup |k_P/k−1| ≤ exp(2β) [1−E_J(1)/k(1)].
```
This is superpolynomial in N for J above. In particular k_P is eventually positive pointwise; positivity as an electric convolution holds for every J. Its convolution operator is the one-link sharp truncation, and over the spatial links K_P=P K P on the physical subspace. With C=vF_m unchanged, Y=K_P^(1/2) C K_P^(1/2). The new finite law truncates only temporal plaquette convolutions *in the chosen transfer direction*. It keeps the actual spatial, Fock, Gauss and mass source factors. This differs from replacing all six plaquette orientations in the companion proof. A pointwise all-time product relative error is still superpolynomial after the O(N^4) price; it controls bounded signed path readings in that axis formulation. This does not directly prove anything about resolved transfer energies. Y is strictly positive on ran P (X injective, P finite rank); for large N, Z_Y>0.

## 3. Collective Gibbs convergence without comparing individual eigenvectors

This argument needs only ε and the positive original transfer. Let h=X^(N/2)/sqrt Z and k=Y^(N/2)/sqrt Z. For nonnegative x,y and integer N≥2,
```
 (x^(N/2)−y^(N/2))² ≤ y^N+(N−1)x^N−N x^(N−1)y.
```
At x=0 equality holds; elsewhere this is the supporting line for u↦u^(N/2) at u=1. Sum against |<u_i,v_j>|² for separate orthonormal spectral bases of X and Y, including the entire kernel of Y. All pure powers sum to their traces; the mixed terms converge by trace Hölder and boundedness. Alternatively take the sums of the nonnegative scalar differences first and then expand. The min-max principle gives the ordered eigenvalues of Y bounded above by those of X and hence Tr Y^N≤Z. By cyclicity and positivity,
```
 0 ≤ Tr X^(N−1)(X−Y)
   = 2 Tr Q X^N − Tr X^(N−1) Q X Q ≤ 2ε Z.
```
Nonnegativity of the left side also follows by trace Hölder and Tr Y^N≤Z. Consequently
```
 δ² := ||h−k||_HS² ≤ 2Nε,       0 ≤ 1−Z_Y/Z ≤ 2Nε.
```
The second follows from nonnegativity of the same scalar Bregman sum. In particular the original Gibbs density differs from Y^N/Z in trace norm by ≤2δ (factor h²−k²=h(h−k)+(h−k)k). The normalized state comparison has an additional normalization error ≤2Nε. This is a collective statement, not a uniform individual eigenvalue relative error, eigenspace or gap estimate.

## 4. Matching the genuine mass derivatives, not putting an arbitrary source in the finite model

For the mass-independent P, write the polar decomposition X^(1/2)P=VY^(1/2), V*V=P. The *true* normalized finite mass derivative on ran P is A_Y=V* A V there:
```
 ∂Y=P(∂X)P=Y^(1/2) A_Y Y^(1/2).
```
Computationally A_Y is obtained on this finite space as Y^(-1/2)(∂Y)Y^(-1/2), with the true complementary Fock derivative; no inversion off its support. It need not equal PAP. For the lifted positive operator
```
 L=VYV*=X^(1/2) P X^(1/2) ≤ X,
```
its positive spectrum is exactly that of Y. Apply the scalar two-basis inequality of §3 directly to X,L. By the min-max principle Tr L^N=Z_Y≤Z. Here the tangent term is exactly Tr X^(N−1)(X−L)=Tr QX^N=εZ. Consequently
```
 ||h−VkV*||_HS² ≤ Nε,       0 ≤ 1−Z_Y/Z ≤ Nε.
```
Also the sorted unnormalized thermal eigenweights of Y (padded by zeros and divided by the common Z) are termwise dominated by those of X, and their total difference is at most Nε. This pairs sorted numbers, not physical eigenvectors. Writing k_1=k/sqrt(Z_Y/Z), the rescaling costs ||k−k_1||_HS=|1−||k||_HS|≤sqrt(Nε) by the previous lifted norm inequality. Thus h and l=V k_1 V* are nonnegative unit-HS square roots within 2sqrt(Nε); ||h²−l²||_1≤4sqrt(Nε). Centering the two genuine mass sources by their own thermal means changes the scalar centering constant by ≤4||A||sqrt(Nε), since Tr(A l²)=Tr(A_Y k_1²).

## 5. An energy-resolved, finite-matrix upper test, with explicit spectral resolution cost

Fix the convention ω_ij=log(p_i/p_j)=N log(λ_i/λ_j) and for a real Hermitian mass insertion A define the positive transition measure
```
 μ_X = Σ_(i,j) sqrt(p_i p_j) |A_ji|² δ_(ω_ij).
```
Define μ_Y by the same formula with the *finite matrix's own* normalized eigenweights and its *own* mass derivative A_Y above (positive eigenvalues of Y only). The kernel at zero is defined by continuity in what follows, and places no mass on excluded zero eigenvectors. For F_s(x)=x^(1+2is), x>0, F_s(0)=0, integration of the derivative along a positive real interval gives |F_s(x)−F_s(y)|≤sqrt(1+4s²)|x−y|, including zero. Although a scalar Lipschitz estimate need not be operator-norm Lipschitz, here the Hilbert–Schmidt double-basis identity gives exactly
```
 ||F_s(h)−F_s(l)||_HS ≤ sqrt(1+4s²)||h−l||_HS .
```
This identity holds also with a zero kernel by completeness and square summability. The characteristic function of μ_X is Tr[F_s(h) A F_(−s)(h) A*]; that of μ_Y is the same expression with h replaced by l because F_s(l)=V F_s(k_1)V* and A_Y=V* A V on ran P. Both factors have unit HS norm. Two-term subtraction, trace Cauchy–Schwarz, and the preceding bound give
```
 | ∫e^(isω) (dμ_X−dμ_Y) | ≤ 4 ||A||² sqrt(Nε) sqrt(1+4s²).
```
The same estimate holds with an absolute constant rather than 4 when centering each source at its own thermal mean: compress an originally centered source first, then use the O(||A|| sqrt(Nε)) scalar difference and the uniform norm bound. For a test g with inversion g(ω)=∫ĝ(s) e^(isω) ds, one obtains the bound C||A||² sqrt(Nε) ∫(1+|s|)|ĝ(s)|ds. In particular for a smooth test ψ(ω) on the **oriented p_i-weighted transition measure**, use g(ω)=exp(ω/2)ψ(ω). This compares separately diagonalized original and finite *physical* mass spectra; neither one-body Dirac eigenvalues nor a generic projected occupation source is substituted. The centered equal-energy contribution is kept.

For a compact interval I contained in [−G_N,G_N] and 0<η≤1, use a smooth majorant of 1_I, equal to one on I, between zero and one, supported on I+[-η,η], with k-th derivatives bounded by C_k η^(-k), k≤3 (plateau cutoff or convolution of a slightly enlarged interval). The Fourier cost of the tilted test is bounded by C(1+G_N) exp((G_N+1)/2)(1+η^(-3)): bound the transform by its L¹ norm near the origin and by |s|^(-3) times its third derivative L¹ norm in the tail. Thus the **sharp original p_i-weighted mass on I is bounded by the true finite-model p_i-weighted mass on I+[-η,η] plus the stated error**; also conversely on interchanging the measures. This does not bound the exact difference of sharp window masses with no information on their spectral edges. For fixed I, or G_N=O(log N) and inverse-polynomial η, the usual J gives superpolynomial error. For wider ranges, explicitly enlarge the electric cutoff so sqrt(Nε) times the displayed test and source prices is still superpolynomial: for polynomial G_N,η^(-1) one may take J≥C(β log(2+β)+G_N) at large β. In physical units ω=(Na) ΔE_phys; at increasing physical circumference a fixed physical energy band need not remain at bounded ω. No unpriced use of the smaller cap in that case.

This yields a finite-dimensional sufficient test for source mass on a true physical energy interval, including the finite model's response to the actual mass change. It does not establish that the test is small at H3's normalization, that sharp spectral projectors are close, or that a physical gap exists. The dimension of the cutoff space remains exponential in the slice volume. The full continuum source hierarchy, contact terms, tuned trajectory and D10 volume passage are not proved.
