# B02: local spurion pressure across the entire flat temporal toron

This result integrates through the AP resonance in one exactly solvable gauge subfamily. It uses the actual half-normalized overlap covariance and normalized positive massless Pfaffian on that subfamily. The ensemble in this note is not the four-dimensional gauge integral.

## Setup

Take the flat family with every link the identity except one temporal seam, where every spatial position has the same SU(2) matrix H. Integrate H with group Haar, and include the actual massless adjoint AP Pfaffian. The Wilson and collar factors are constant there. A change of color frame diagonalizes the charged pair into two opposite twists; denote by r in [0,π] their angular distance to cancellation of the AP seam phase. The neutral color stays AP. On the charged pair the two momentum grids are (2πk ± r e₄)/N after integer relabeling. In a seam-distributed gauge any local compression transforms by a sitewise unitary. P includes all spin and color at each of a fixed number of sites.

Write σ(p) for the scalar singular value of the free overlap block. For the physical Wilson kernel in the single-species branch, σ is bounded away from zero off the origin, is comparable to |p| at the origin, and h(p)=log σ²(p) has derivative bounds |∂^j h|≤C_j |p|^(-j) there for j≥1. These follow by expanding the analytic free overlap numerator and its gapped Wilson square root at p=0. We compare to the free AP field so all neutral factors cancel.

## Uniform toron weight via a periodic Fourier patch

Patch h only inside the ball of radius π/(2N), smoothly interpolating to a constant of the form −2 log N+O(1) inside the ball of half that radius. Denote this periodic smooth function by h_N. For each coordinate i, ||∂ᵢ⁵h_N||₁≤CN: outside the patch integrate r^(-5) in four dimensions, and inside the patch the interpolation relative to −2 log N has fifth derivative O(N⁵) on volume O(N^-4). Thus for every nonzero k in Z⁴, the absolute value of its aliased coefficient N⁴ ĥ_N(Nk) is at most C |k|^-5, choosing the largest coordinate of k. These coefficients have bounded l¹ norm. The exact grid sum of h_N differs from its zero Fourier term by O(1), uniformly in the temporal twist and N. There is at most one unmatched momentum per charged color, and it is the spatial-zero p₄=±r/N. Its correction h−h_N equals 2 log r+O(1) when r is small and is bounded on r away from zero. Each free spin block gives |detD(p)|=σ(p)^4. Taking the positive Pfaffian square root of the determinant, the two closest charged blocks therefore supply a factor comparable to min(1,r)^4, with total ratio
  c min(1,r)^4 ≤ p₀(H)/p₀(I) ≤ C min(1,r)^4.
The upper and lower constants do not depend on N. Normalization against Haar changes them by fixed finite factors: the Weyl Haar law is a bounded density on the angle and gives positive mass away from resonance. The singular seam is Haar-null. A separate one-dimensional route, suggested by the RP lane, factors the spatial-zero temporal product through 1+exp(iθ), with the same fourth-order zero.

## Absolute local pressure estimate

Use the same rounded filter and insertion as in the preceding B02 notes:
  F_s(u)=s²(1−u)/(u+s²(1−u)), B=D⁻¹−I,
  K_s=P F_s B F_s P, T=F_s P F_s,  D_{m,T}=(I−mT)^(1/2) D (I−mT)^(1/2)+mT.
For 0<s≤1/2, split K_s into R from the two nearest charged blocks and A from all other momenta. The plane wave normalization gives ||R||≤C_P/(N³r), rank R≤8, and charge and chirality operations preserve the pair. Each nonclosest Fourier block contributes at most C_P/N⁴ times min(σ⁻¹,s⁴σ⁻⁵). For radii t≥c/N, dyadic grid counting gives ≤CN⁴t⁴ per ball of radius t; the AP neutral closest blocks also satisfy σ≥c/N. Summing the bound t³ for shells t≤s and s⁴/t for t≥s yields ||A||≤C_P s³ uniformly, including when s<c/N. This uses F_s², not a single F_s bound.

At fixed rank, the coefficient of m^d in the positive regular Pfaffian ratio is a linear combination of degree-d skew minors of the compressed K_s. This follows by expanding the skew form corresponding to I+mK_s in its Pfaffian. Each monomial containing more than four R factors vanishes under exterior antisymmetrization (rank≤8). The full polynomial is even by quartet pairing, so the first nonconstant degree is two. For m∈[0,1/2] it follows that
  0 ≤ p_{m,T}(H)/p₀(H)−1 ≤ C_P m² Σ_{d=2}^{d_P} Σ_{j=0}^{min(d,4)} (s³)^(d−j) (N^-3/r)^j.
The weight min(1,r)^4 absorbs every r^-j in this finite sum, and its normalized Haar moments are bounded uniformly. Therefore
  **0 ≤ Z_{m,T}^{toron}/Z₀^{toron}−1 ≤ C_P m²(s^6+N^-6)**.
All constants are for fixed support size. This uses no excision at r=0 and no cutoff-dependent lower bound on r.

## Interpretation and open gate

An individual tuned flat toron, for example r=N^-3, can have a site-compressed pole of order one while all plaquettes are exactly flat. Thus uniform pointwise suppression based on the Wilson curvature alone is impossible. On the full flat-Haar family the original Pfaffian itself regularizes those poles strongly enough for the six-row sufficient condition at s=β^-b, β=4 log N, 0<b<1/4. This calculation does not assert what happens under the native conditional law of a genuine thermal exterior. The open step is an analogue of the uniform toron weight and local eigenvector control when thermal fields mix the low eigenspaces into the four-dimensional spectrum. The score and rubric are unchanged.
