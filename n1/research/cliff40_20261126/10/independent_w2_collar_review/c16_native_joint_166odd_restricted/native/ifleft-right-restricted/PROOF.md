# Native C16 joint left/right integration with two true separators free

At k=1,s=0, for every fixed p1,p2 in the prior certified wide product (u1∈[-3/5,3/5], u2∈[-4/5,-5/13], both p2 hemispheres and any common source axis), integrate **all 74 native left odds, all 90 native right odds, and p3,p4**. Restrict six left variables to chord caps of radius 1/25000 about +e0, and three right variables to caps of radius 1/120 about +e0. The other coordinates have their full SU(2) Haar support, with all original Gibbs weighting, not a product approximation to the posterior. All original left/right even integration variables are included. The resulting mixed log derivative is at most **-.365229111931** (right radius 1/130 gives **-1.520515756311**). This integrates 166 of the original 168 odd variables on a genuine restricted support. It is NOT the unrestricted 168 integral; p1/p2 remain conditioned, there are nine genuine coordinate support cuts, no complement sign or dominance, and no physical acceptance tier claim.

The known full-right pointwise separator chart near all +e0 is disjoint from the left broad p1/p2 chart: p2 has u2≤-5/13 on the latter, but the former has ||p2-e0||≤1/575. The result here neither uses nor needs an overlap. Instead exact native marked incidence frees the right source-free bulk without approximating its thermal correlation.

## Literal right source reduction

Keep left source reduction and six-cap pointwise lemma unchanged. On the right the three marked even spins have tuples (h,d,e)=(8,1,3),(8,-1,3),(8,-1,1), up to the immaterial common d sign in first-source formulas. Each has precisely one right odd neighbor, an unmarked unit coefficient. The other three unit positive marked primitive edges each have exactly one right odd endpoint (their other endpoints are native fixed +e0). The union of all these true supporting right odds is exactly {(3,6,5,5),(5,4,3,3),(5,6,3,3)}; no marked right factor touches any separator. When these three are conditioned, all other **87 right odds**, and all **326 right C1 evens**, enter a source-independent weight after pulling out the exact nonconstant-in-s marked factors. Integrate this weight simultaneously with the entire left exterior and the genuine p3,p4; do not assert any independence. Native incidence also proves p3/p4 do not share a left even or primitive with an active 18 odd, and have no left source mark. Thus changing them introduces only source-free factors in the original left anchor and collar.

For a marked right even write V(s)=v+sum of seven fixed coefficient unit phases, Y(s)=||V(s)||², h=8, d signed phase sum, e unsigned phase count. At anchor v=e0: Y=64, Y_s=0, Y_ss=2(d²-8e), summing to -106. Its log partition is phi(k²Y) with phi=log F. Three primitive edges each contribute exact log-kss -1 at anchor. Thus right anchor J=-3-212 [phi'(64)+64 phi''(64)] in exact interval [-9.572956705283,-9.572956705282]. This is a conditional marked factor result, not the much smaller full-right all-odds free pointwise estimate.

Now allow these three right coordinates in simultaneous chord caps of radius t. For each true marked even, |Y-64|≤7t², |Y_s|≤2t, |Y_ss-Y_ss(anchor)|≤3t², and |Y_ss|≤46, Y in [36,64]. Use 0≤phi'+Y phi''≤phi'≤1/8 (power-series variance plus concavity), |phi''|≤7/864 and |phi'''|≤31/20736 from spherical tilted t-moment bounds (exact formula in prior if90-separator proof). At k=1,
    A_R=phi'Y_s,
    D_R=2(phi'+Y phi'')Y_s,
    C_R=phi''Y_s²+phi'Y_ss,
    J_R=(4phi''+2Y phi''')Y_s²+2(phi'+Y phi'')Y_ss.
For the three marked primitive dot products, the unique variable endpoint gives first/first-thermal deviations <=t and second/second-thermal deviations <=t²/2 from center, since the second s derivative is minus the zero-phase dot and the other endpoint is +e0. Combining all terms gives right deviations |A_R|≤15t/4, |D_R|≤9t/2, |C_R-C_R0|≤(1519/144)t² and |J_R-J_R0|≤(6010/27)t².

## Same posterior covariance for every integrated source

Condition on both capped rosters, the fifty unrestricted left exterior odds, p3/p4 (and equivalently the source-free right odds before integrating them). Exact conditional log partition factorizes in left and right given the actual p. Its derivatives A,C,D,J are sums over both actual source factors, with derivatives of the conditioned source-free weights entering B (the common conditional log thermal score) rather than disappearing. With the normalized native posterior mu for these external variables, the exact response is
    J_joint=E_mu J + Cov_mu(C,B)+2 Cov_mu(A,D)+Cov_mu((A-E_mu A)^2,B).
This retains all mixed left/right source and thermal covariances. Conditioning on all source-free right odds before their integration bounds B by the original finite factor counts: all 592 C1 Haar scores in [0,8], 528 dot scores in [-1,1], hence common centered |B|≤4*592+528=2896 (dropping a fixed scalar shift or using a normalized conditional expectation cannot worsen this bound). These counts are checked against 5264 native primitive edges before the even integrations.

Sum the left collar deviations around its common original source anchors with the specified right deviations. If these scores then have absolute deviations δA, δC, δD from their respective constants, all three covariance terms have total absolute upper (δC+2δA²)*2896+2δAδD by Cauchy. At left r=1/25000 and right t=1/120 this bound is at most 9.226699165652 and strict pointwise reference J≤-9.591928277582. Their outward sum is -.365229111931. Widening right t to 1/100 is unresolved by this bound, not a sign obstruction. Caps are open in the native measures with positive Haar/Gibbs mass, and no k/s-dependent support.

## Replay

    cd the native replay root
    python3 ifleft-right-restricted/check.py

The rational checks recover native mark, separator and factor incidence and use the pinned left collar certificate. No radial reruns, samples, Git or production.
