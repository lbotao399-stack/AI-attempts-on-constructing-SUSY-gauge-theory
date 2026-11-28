# An explicit physical Peter–Weyl approximant for G^-1 u
Native N36 positive mass 1/2592 at the pinned e06af0b4 fixed small-K0 family. Input u is the actual polynomial K-preimage of the original magnetic F^a c_a† Ω test in #166 Eq12/13, and G=vFκ with native complete Fκ of blob 75324f1cb1179284b54652d2eb2dc8f16e2087a5. This certifies one of the two required range vectors in EFFECTIVE.md, not the other or A. All approximate vectors are Gauss-invariant.

Write V_s=36³, L=3V_s (number of positive spatial links and spatial plaquettes), q=6V_s. Use normalized Wilson K_n=(k0^-L) K for the preimage; its u_n=k0^L u. Restore u=k0^-L u_n and scale all following amplitudes/types by this same known positive scalar if using raw K/T. Previous exact finite preimage bound is ||u_n||₂≤192000. In every link representation its tensor support is j∈{0,1/2}, since each literal leaf uses four distinct links and each fundamental link or inverse is linear quaternion. K_n inversion on this roster preserves it. Tensor projection kernel gives sup||u_n||≤U=3^L·192000: for one link sum d_j²=5<9, then Cauchy. A unit-speed full max-link geodesic derivative is ≤2L U: each coordinate separately is a vector-valued Laurent polynomial of degree1 along its unit quaternion great circle; each of its ±1 Fourier coefficients has norm bounded by global U. Sum derivative bounds over the moving coordinates.

Set H=G^-1 u_n. A directed bound for ||G^-1|| is
 C_G = exp(2βL+3q²) 32^q.
Indeed v^-1≤exp(2βL) covers raw or shifted spatial Wilson weights, ||B^-1||≤4, ||J^-1||≤8 for J=2κB^-1, and the two Fock pairing exponents each have CAR triangle bound (3/2)q². Derivatives along the same simultaneous path: |(log v)'|≤4βL; |(log det B)'|≤6q; ||(Γ(J^-1))'||≤6q 8^q by product rule on all exterior powers; each pairing exponent derivative norm ≤3q²; Duhamel derivative bound ||(e^Z)'||≤e^||Z|| ||Z'||. Inserting these in the exact original inverse Gaussian product gives ||(G^-1)'||≤C_G(4βL+12q+6q²), where each derivative relative to the quoted envelope, not an asserted relative bound to the actual local Fock norm. Therefore
 ||H||₂≤C_G·192000, and Lip_max(H)≤ B_H=C_G U(2L+4βL+12q+6q²).

For any desired directed error d>0 choose the explicit integer k=max(1,ceil(15 L(B_H/d)²)). Define J_k(W)=(1+Tr(W)/2)^k / ∫(1+Tr(W)/2)^k dHaar(W). Define the actual approximant
 p_k(U) = ∫ [∏_{e=1}^L J_k(W_e)] H((W_e^-1 U_e)_e) dW.
The definition is an explicit constructive convolution, NOT a request to find some polynomial satisfying a tolerance. Central convolution preserves physical gauge covariance: under U_e→g_x U_e g_y^-1 substitute W_e→g_x W_e g_x^-1, then the output carries exactly the physical Fock gauge action. It maps each link to degrees j≤k/2 because (1+Tr/2)^k is a polynomial in the fundamental character. No gauge projection changes the error.

For one independent factor W, let θ be its quaternion angular distance and x=cosθ. Under J_k, (1+x)/2 has Beta(k+3/2,3/2) and E(1−x)=3/(k+3). Also θ²≤(π²/2)(1−x), giving Eθ²≤15/(k+3). Jensen and max θ≤sqrt(Σ θ²) give
 ||p_{k}−H||₂≤||p_{k}−H||∞≤B_H sqrt(15L/(k+3))≤d.
In particular ||p_{k}||₂≤C_G·192000 by Jensen or L² contraction. These are actual directed bounds with algebraically specified degree (enormous).

Explicit finite inverse norm: on one link write r=2j≤k. The unshifted SU2 central convolution coefficient is a_j=(r+1)^-1∫exp(βx)χ_j dH. In the Taylor expansion x^n=2^-n χ_{1/2}^n and the tensor-product multiplicities are nonnegative; χ_{r/2} appears once at n=r. Therefore a_j/k0 ≥ exp(-β)(β/2)^r/((r+1) r!). For β≥2 and r≤k this implies the uniform bound λ_min ≥exp(-β)/((k+1) k!) (also true at r=0). Tensoring yields
 ||K_n^-1 p_{k}||₂ ≤ [exp(β) (k+1)k!]^{L} C_G·192000.
The inverse uses only this finite physical roster; product coefficients are valid with physical projection because the vector is already Gauss invariant. To use raw K inverse multiply by the known k0^-L, and to approximate raw G^-1u multiply both p and d by the matching preimage factor. This is an analytic certificate with no practical CPU cost claim: the coefficient vector was not expanded or evaluated and the estimate is far from a useful numerical Eq27 margin.
