# B02: separated variations factorize the massive reference Pfaffian

**Result.** A gapped local reference separates perturbations across a mesoscopic strip for the literal adjoint overlap action. The exact massless Pfaffian is the product of this reference and an explicit retained soft determinant ratio. This is a fixed-history estimate, uniform in volume and valid for arbitrary spatial gauge disorder within the Wilson-kernel gap. It is not reflection positivity or a continuum bound on the integrated form.

## Setup and statement

Write K = γ5 X and D = (I + γ5 sgn K)/2 with the original M = 1, adjoint links and antiperiodic temporal fermions. Take a two-parameter rectangle of actual gauge fields U(s,t), 0 ≤ s,t ≤ 1. The s and t variations modify disjoint link sets whose incident site sets A and B have periodic graph distance r. Require a common gap |K| ≥ g > 0 on the rectangle. The paths on the two sets are independent; in particular ∂s∂t K = 0. Let a and b bound the norms of K_s and K_t there. Constants below depend only on g and the uniform nearest-neighbor Wilson coefficients, not on the sizes of A and B or on N. Let n be the complex dimension of D and 0 < μ ≤ 1.

Set Fμ(U) = ¼ log det(D†D + μ² I). Then

|Fμ(U11) − Fμ(U10) − Fμ(U01) + Fμ(U00)|
≤ C n a b [ μ⁻² exp(−c μ r) + μ⁻¹ exp(−c r) ].

Equivalently this bounds the logarithmic four-corner cross ratio of the massive reference Pμ = exp(Fμ). On an isotropic N⁴ lattice with r ≥ δN, μ = (log N)²/N gives decay faster than any inverse power of N (δ fixed). With the unnormalized n factor included, for any prescribed polynomial rate one can also use a sufficiently large constant times (log N)/N. The bound does not require replacing, averaging, or resampling the gauge histories.

## Proof

1. For every real 1-Lipschitz graph distance f, nearest-neighbor range and bounded hopping imply
   ‖e^(αf) K e^(−αf) − K‖ ≤ C₀ |α| for |α| ≤ 1.
   Choose a fixed α₀ > 0 with C₀ α₀ ≤ g/2. For the Wilson resolvent Rξ = (K−iξ)⁻¹, Neumann inversion gives conjugated norm ≤ 2 (g²+ξ²)⁻¹/² for |α| ≤ α₀. In particular ‖P_A Rξ P_B‖ ≤ 2 (g²+ξ²)⁻¹/² exp(−α₀ r). The temporal AP signs do not change these norm estimates. Graph distance uses the fine periodic lattice, including the actual fermionic cut.
2. Use the symmetric real-ξ resolvent formula sgn K = π⁻¹∫ Rξ dξ. On differentiating, the integrals are absolutely convergent: the first derivative is the integral of −Rξ K_s Rξ, and the mixed derivative sums Rξ K_s Rξ K_t Rξ and its reverse. With E_A = exp(−α₀ dist(·,A)), the first derivative admits D_s = E_A M_s E_A and ‖M_s‖ ≤ C a. Likewise D_t = E_B M_t E_B with ‖M_t‖ ≤ C b. Indeed each exterior resolvent multiplied by the inverse weight and incident projection is bounded by the conjugated estimate. For the mixed derivative use the cross resolvent estimate from step 1 for the middle factor; both terms give ‖D_st‖ ≤ C a b exp(−α₀ r). The same resolvent product and conjugation give a uniform weighted first moment for D: ‖e^(αf) D e^(−αf) − D‖ ≤ C₁ |α| for |α| ≤ α₀. To see this last assertion directly, subtract the two sgn resolvent integrands by the resolvent identity; their product is integrable against the conjugated K difference.
3. Hermitize H = [[0,D],[D†,0]], with original site weights acting diagonally on the two copies. Then Fμ = ¼ Re log det(H−iμ) in the sense of log modulus: its singular-value eigenpairs give |det(H−iμ)| = det(D†D+μ²). Denote G = (H−iμ)⁻¹. Its conjugated norm is ≤ 2/μ for α = c₀ μ, choosing c₀ sufficiently small from step 2. With weights E_A and E_B, the triangle inequality dist(x,A)+dist(x,B) ≥ r implies ‖E_A G E_B‖ and ‖E_B G E_A‖ ≤ (2/μ) exp(−α r). For example conjugate by f = dist(·,A) with the sign making the first exterior weight E_A exp(α f) bounded and the other exp(−α f) E_B exponentially small. All these weights apply unchanged to H_s,H_t and H_st.
4. The mixed derivative of Fμ is ¼ Re Tr(G H_st − G H_t G H_s). The first term costs 2n × C ab μ⁻¹ exp(−α₀ r). In the second, cyclicity and the two anchored weights bound the trace by 2n × C ab μ⁻² exp(−2α r). Integrate over the rectangle. Reflection faces, Haar measures, and Pfaffian phase were not changed.

## How to use it without weakening the problem

The original Pfaffian magnitude satisfies the exact identity |Pf(CD)| = Pμ × Sμ with Sμ = ∏_j [σ_j²/(σ_j²+μ²)]^(1/4), including its exact zeros. Retain the original Pfaffian orientation separately; replacing it by a positive square root is not part of the result. This decomposition leaves the signed soft factor in the original gauge integral. At fixed gauge seam, if r exceeds a plaquette diameter, Wilson and the product collar have no mixed rectangle dependence when the four fields have positive collar weight: each plaquette depends on one variation or neither. After integration, correlated reference factors can still interact through the common seam. The actual B02 target requires controlling the soft factor AND the seam integration on the original normalized measure at β = 4 log N, with full source weights on fermionic tests. A sign or estimate for an independent normalized seam average cannot be inferred from this fixed-seam cross ratio.

The decoupling addresses deep-half interactions only: r is the distance between the two varied supports, not the full extent of the lattice. It gives no suppression for variations adjacent across the cut, precisely where the finite-spacing counterexample can concentrate. The intended next test is an exact conditional reconstruction on slices of width ≫ μ⁻¹, taking their full original boundary fields as data, then a native estimate of the retained determinant and contracted source forms.

## Higher-order reference: restrict the unresolved factor to a soft window

One massive reference leaves a large aggregate correction even for eigenvalues far above μ. A finite-difference combination removes this hard tail without weakening the spatial estimate. For a fixed integer k ≥ 1 define
\[
L_{k,\mu}=\sum_{j=1}^k(-1)^{j+1}\binom{k}{j}F_{\sqrt j\,\mu}.
\]
Here assume √k μ ≤ 1. The four-corner bound above remains valid with a constant depending on k (bounded by the base constant times 2^k), since each reference mass is at least μ.

For x > 0 and h = μ² the correction at one squared singular value obeys the exact identity
\[
\sum_{j=1}^k(-1)^{j+1}\binom{k}{j}\log(x+jh)-\log x
=(k-1)!\int_{[0,h]^k}\frac{d^k u}{(x+u_1+\cdots+u_k)^k}.
\]
This follows by applying k successive forward differences to log x, including the j = 0 term. It is positive and bounded by (k−1)!(h/x)^k. Consequently, in the exact Pfaffian factorization with positive reference exp(L_{k,μ}), all singular values σ ≥ τ contribute a factor between exp[−n(k−1)!(μ/τ)^(2k)/4] and 1. Keep σ < τ and all zero and orientation information exactly. The bound holds pointwise on the original histories and does not take a resolvent of the massless operator. On N⁴, take μ = (log N)²/N, τ = N^(−a) for any 0 < a < 1, and k > 2/(1−a); then the hard-tail relative error is o(1) uniformly in the gauge history. Choosing k larger gives any fixed polynomial rate. Deep-half gapped decoupling and uniformly negligible above-window correction therefore hold simultaneously. Control of the below-window signed Pfaffian against the original seam law, of near-cut variations, and of graded insertions still remains.
