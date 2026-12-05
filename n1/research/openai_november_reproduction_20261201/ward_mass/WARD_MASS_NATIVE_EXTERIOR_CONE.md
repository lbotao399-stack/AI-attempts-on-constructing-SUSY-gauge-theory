# Heavy Ward physical-scale exterior-cone criterion

Scope: the unrestricted heavy endpoint m=-1/2, beta=4 log N. This is an exact criterion for a future certificate, not a verification of the endpoint or a score increase. It uses the independent-history quadratic and never equates it with the same-exterior quadratic.

Let W be the true normalized Wilson law. Let F_j be the complete signed raw Ward rows (all Pfaffian, contact and transport factors), M_j=E_W F_j, and let r_j(E)=E_W[F_j | E] after genuine conditional Haar integration with the local Wilson tilt. Then M=E_W r(E). One may use unnormalized W instead, since the positive denominator is common. If using an absolute mark A and r/A, the exterior law must be tilted by the conditional mark E_W[A | E]; the following proof uses raw conditional rows and W so no such convention is implicit.

Define p=(r1+r2,r0-r3) and z=(r1-r2,r0+r3). With bars denoting the true exterior mean,
2 P = ||p̄||²-||z̄||², for P=2(M1 M2-M0 M3).
For any fixed nonzero real n, n·z̄>0 and (n·z̄)^2>||n||²||p̄||² imply P<0. Conversely, when P<0 the choice n=z̄ works, and because the inequalities are strict some rational n works too. Thus a rational search over frozen negative axes loses no cases provided the four global means can be certified increasingly sharply. Individual exterior P<0 is insufficient: p=(2,0), z=(4,0) and p=(2,0), z=(-4,0), equally weighted, have negative local P and positive ambient P.

## Explicit complement control at native row scale

Partition exterior space into G and C=Gᶜ, and fix a deterministic axis n0=n/||n|| (a chart data choice, not a pointwise orientation). Use raw unnormalized integrals over each set. Suppose s_G lower-bounds ∫G n0·z and t_G upper-bounds ||∫G p||. Suppose likewise L_C lower-bounds ∫C n0·z and R_C upper-bounds ||∫C p||. Then
Δ=s_G-t_G+L_C-R_C>0
implies P≤-Δ²/2. In fact n0·z̄≥||p̄||+Δ, so P≤-Δ(||p̄||+Δ/2). This keeps directional cancellation within C when estimates on its signed integrals are available. If only exposure is available, one sufficient replacement is ∫G g>∫C e, where n0·z-||p||≥g on G and (||p||-n0·z)_+≤e on C. A useful hybrid certificate bounds the adverse part by chartwise first or second moments: ∫C e≤√(W(C)∫C e²), or separate this over disjoint complement tiles. Neither W(C) nor a local sign is meaningful without the row-scale exposure.

For a concrete calculation, integrate the signed functions n·z, p1, p2 shell-by-shell on the same Wilson history. Certified total intervals [L,U] for n·z̄ and [a_i,b_i] for p̄_i suffice if L>0 and L²>(n·n)∑max(a_i²,b_i²). This test is exact rational even for nonunit n and includes boundary/complement leakage. Rectangular interval loss can be reduced by integrating support directions for p: for a finite symmetric set V of rational unit directions with covering cosine ≥κ>0, ||p̄||≤κ⁻¹max_{v∈V} v·p̄; one can choose V to exploit tilted signed error regions. The exposure and all shell error terms must be certified in the original integrated Ward units, not relative to bare reference currents. No control on C or verified input at the unrestricted scale is presently available; fixed five-link integrations do not instantiate this certificate.

Optional determinant check: for δ̂=-2(M4 M1+M5 M0), use q_-=(r4-r1,r5-r0), q_+=(r4+r1,r5+r0). Then 2δ̂=||q̄_-||²-||q̄_+||² and the same one-axis criterion gives δ̂>0. A distinct fixed axis and native complement bounds are needed; P<0 alone says nothing about δ̂. The two tests together are sufficient for a shared-mass signed margin if both sets of input intervals are certified at that mass. Uniformity for all admissible N still requires explicit N-dependence at beta=4 log N.
