# Explicit algebraic strictly unital A∞ normal-form example for the single NP pair (Dec29)

On the four-line scalar effective complex from the prior conditional physical HPL theorem, let 1,S,Y even and X odd, with qX=κY and κ≠0. The established strict associative cochain product obstruction and forced possible m3 coefficient are realized by the following concrete **algebraic** A∞ model. This demonstrates internal algebraic consistency of a sparse higher-product description of the NP pair; it is not a proof that the actual physical BM products transfer to precisely this model, and no high-n or nonscalar products are represented.

Use the standard unshifted cohomological convention, m_k degree 2−k and q=m1. Thus shifted n-degree is (k−2)/2 and charge degree k−2 mod4. Input basis n=(0,0,2,5/2), c=(0,2,2,3). Specify:
- m1(X)=κY, other m1 zero.
- m2 has strict unit 1, m2(S,S)=ξ1, and every other product of two nonunit fields zero (in particular S with the acyclic pair and all pairs of X,Y).
- m3(S,S,Y)=−ξ/κ X, m3(Y,S,S)=+ξ/κ X. Every other m3 is zero.
- m_k=0 for k≥4.

The n=3 identity on closed S,S,Y reads q m3(S,S,Y)=m2(S,m2(S,Y))−m2(m2(S,S),Y)=−ξY. The identity on S,S,X instead uses the m3 term with qX=κY. The reversed left/right triples have opposite sign, as displayed. The m2 Leibniz identity follows from the square-zero acyclic ideal and q1=qS=0. The higher identities can be understood via the contracting homotopy h(Y)=X/κ,h(X)=0: the m3 actions correct failures of the left/right S action squaring to ξ on the acyclic ideal. Four-input compositions either involve the zero S action on the ideal, replace S,S by ξ1 (strict-unital m3 vanishes on 1), or cancel the standard unit terms. Compositions of two m3 vanish since the image is X and m3 requires Y. There are no nonzero nested compositions beyond total arity5.

The accompanying deterministic symbolic checker does not rely on this informal explanation. It tests all basis tensor identities n=1..5 over the Laurent polynomial ring Z[ξ,κ,κ^{-1}], using signed sum
  Σ_{r+s+t=j} (−1)^{r+s t +(2−s)Σ_{i≤r}|a_i|}
       m_{r+1+t}(a_1,...,m_s(a_{r+1},...,a_{r+s}),...,a_j)=0.
All 1364 identities pass exactly, with strict unit, shifted n/charge and parity compatibility. No identities at j>5 can have nonzero nested terms because only m1,m2,m3 exist. Cohomology is the two-dimensional chiral algebra C[S]/(S²−ξ) when κ≠0, matching the conditional physical scalar cohomology theorem. This example does not establish the actual physical transfer or permit inferring κ from ξ; actual m3 still unmeasured.
