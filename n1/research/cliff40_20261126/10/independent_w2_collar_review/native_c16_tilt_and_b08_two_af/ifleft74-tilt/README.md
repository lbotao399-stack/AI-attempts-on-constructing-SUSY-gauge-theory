# C16 native tilted source, jointly over all previously released p2 angles

At the actual restricted 8-odd closed left cycle, with 66 other left odds and the original outside fixed, keep pin radials (+.6,−.6,+.6,−.6) and let p2 have arbitrary imaginary axis, both polar and azimuthal. Write z for p1's imaginary unit axis. The original five marked phase edges use one common unit source n, which can now be anywhere in the cone about z with sin(angle(n,z))≤1/100 and angle≤pi/2. At k=1,s=0, the true mixed derivative is uniformly **≤−.029650432121** by self-contained generic angular bounds; radius 1/105 gives ≤−.141586578550. With the independently validated sharper native h6 modal radii the accepted cone is sin(angle)≤1/44, upper **−.019440541670** (radius 1/46 upper −.141490130757). This is an exact continuous cap via thermal/source envelopes, not a numerically sampled tilted response. No full left74 or 168.

## Exact source tensor and physical mark norms
At s=0 the normalized positive law does not depend on source axis. First source log derivatives are rank-one in n, and second log derivatives are scalar plus symmetric rank-two. This follows directly from the native phases exp(±s n); all k derivatives preserve these degrees. Relative to z, the only source azimuth modes are m=0,±1,±2. In particular off-diagonal z–horizontal entries require m=±1, so replacing p2 by its monopole cannot be used as an equality for tilted n.

Extract the single fixed p1 marked F3 factor; its kss changes under tilt by at most (352/75)sin²(theta) = 4.693333...sin²(theta), derived below. The other two marked C1s both have exact field 5e0+exp(−sn)+x+y, with respective actual endpoints. At s=0 r=sqrt(g)=|6e0+x+y|∈[4,8], ||grad_n g_s||≤4; g_ss=2−2(6+x0+y0) is scalar for unit n. Let f(r)=log Haar E exp(rt), t∈[−1,1]. Then 0≤f'≤1, 0≤f''≤1, |f'''|≤2 from the centered third moment. Put R=F'/F = f'/(2r) with argument g=r². At k=1:
    2R+2gR' = (f''+f'/r)/2;
    4R'+2gR'' = (f'''/r + f''/r²−f'/r³)/4.
Also |R'|≤1/(4r²), since f'' and f'/r are nonnegative. The two marked fields thus have total first source vector A with ||A||≤1, ||A_k||≤5, and second-source nonscalar log tensor D=∑R' v vᵀ with ||D||≤1/2, ||D_k||≤37/8, where v produces g_s. Fixed p1 factor has g=13.6 and ||v||=4.8; using r≥3 in the same second identity gives its axial tensor bound 352/75. There are no other variable marked fields in this actual left cut.

With all even factors integrated, normalized positive law μ has a centered physical thermal score X with |X|≤217 =4·45+37: each even Haar score is in [0,8], so recenter by4; all 37 ordinary primitive terms have absolute score at most1. The orientation-dependent part of the mixed derivative outside the fixed unary is nᵀ M n. Differentiating E(log_ss)+Var(log_s) gives
    M = E D_k + Cov(D,X) + 2 Sym Cov(A,A_k)
        + Cov((A−E A)(A−E A)ᵀ, X).
The first three operator bounds are 37/8, (1/2)217, and 10. The last ≤2·217 for every direction since its positive square has expectation at most1. Thus ||M||≤557.125 on all p2 angles. This alone would yield a small cone; the actual p2-arm geometry permits more.

## Uniform off-diagonal bound on the two free angles of p2
Hold chosen active e=(5,2,6,3) even spin explicitly and integrate the unmarked p2→w→e arm. Its real positive monopole B0 leaves axial symmetry about z in the reference law μ0. The true law reweights by 1+d with
    d = sum_{l≥1} (2l+1)(B_l/B0) P_l(p2_hat·e_hat).
This is pointwise on e and radial inputs, **not** an azimuth average of the new tilted response. Since the arm is actual h6 + primitive, |(2l+1)B_l/B0|≤b_l with generic b_l=(2l+1)/(2l+1)!!³; optional sharper h6 bound substitutes .043356 and .0009452 for its l=1 and 2 h6 amplitudes before multiplying by the primitive bound. From actual h6, primitive and bridge-positive radial profile, raw coefficients have score ≤42+3l, and B0 score ≤42. Thus |d|≤α=∑b_l, |d_k|≤α_k=∑(84+3l)b_l. Tails beyond l=6 bounded by twice first omitted, also k weighted. Put ε=α/(1−α), G=α_k/(1−α). The normalized true μ uses d, score change from baseline is g_k=d_k/(1+d), |g_k|≤G.

The centered thermal score X0 of μ0 can be bounded by 219 (use 230): 39 residual integrated C1, 42 primitive scores after exposing e and absorbing arm w, and B0 score in [−3,39] so recentered cap21. The count comes from removing one explicit midpoint and five w-arm C1 factors (the four unaries and h6), adding eight midpoint spokes then removing w's two direct and one e–w primitive. Source tensors are unchanged by opening e and integrating the source-free w arm. When bounding their true covariances with X, conditional expectation of the more detailed score recovers the fully even-integrated X, so 217 still applies where stated.

For any unit horizontal h, let off=hz, V=D+A Aᵀ. At μ0, the mean of V_off, its k derivative, A_h, A_k,h and their products with the invariant centered X0 vanish by SO(2). Pointwise |V_off|≤3/4 (each vvᵀ has |off|≤||v||²/2), and |V_k,off|≤117/16 from the two marked terms and the cross between A,A_k. For any zero-mean phase-one observable f, |E_μ f|≤ε||f||. Applying this also to f(X0−E0X0) yields |Cov_μ(f,X0)|≤||f||·230 ε(1+ε); use E0|X0−E0X0|≤230. Further |Cov_μ(f,g_k)|≤||f||G by Cauchy. Differentiating the uncentered raw form E V−E A(E A)ᵀ, the off block is
    M_off = E V_k,off + Cov(V_off,X)
           −(E A_z)(∂_k E A_h) −(E A_h)(∂_k E A_z).
Use |E A_z|≤1, |∂_k E A_z|≤5+217, the previous phase-one bounds for all h terms, and the score perturbation G. This proves |M_off|≤106.610 generic or ≤36.880 with the sharper native h6. Holds simultaneously for every horizontal h and every p2 azimuth.

At n=cos(theta)z+sin(theta)h the extra mixed response relative to z is bounded by
    2 |M_off| sin(theta) + (2·557.125+352/75)sin²(theta).
Add to the strict true aligned upper −2.273743475384 already certified on the whole p2 continuum. verify.py performs all inequalities in exact fractions with outward printed upper. Failure of the sufficient bound at 1/98 generic or 1/43 sharper is not an observed positive response. Further tilt could use actual m=±1,±2 bank values rather than these uniform envelopes.

## Replay
From /tmp/c16-six.pPUqrn, run python3 ifleft74-tilt/verify.py. It SHA-binds the native 8-odd topology and the complete aligned/noncollinear coefficient result. No sampling, GPU, Git or altered pins outside this cone.
