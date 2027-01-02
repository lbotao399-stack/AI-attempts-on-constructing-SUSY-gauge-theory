# Actual positive scalar terminal curvature moments at the original ultraweak family

This supplies a sharper source for the remaining curvature-weighted comparison. It is a theorem about the **actual original scalar positive density** dim of Graph.Easel on the same terminal GramM used by Graph and RoeWL; not a different pure Wilson measure, not an assertion that the Grassmann-weighted physical measure is positive, and not yet the separated-point gauge scaling limit. It retains the actual fitted PathData rows. No uniform mass gap. Source mathematical proof, no native compilation or full score claim.

## 1. A global exponential moment with the actual pivot cost

Use original n=CSide m B, N=More n (physical field side), t=I.p.threshold=temp(x), b=I.beta, f=I.funds, d=f.direct>0, and fixed PathData.Bounds constants C,L. The original matchedX gives x/2<=b<=2x. Set

    r_p(U)=group.chord(faceValue U p),
    H(U)= (b*d/4) sum_{p:Face(Per N)} r_p(U)^2,
    S(U)=I.path.inChannels f I.p b U,
    A=angle I >0,
    nu(dU)=1_{flags(t) U=empty} exp(-S(U)) prior(group,N)(dU) / A.

The exact gauge projection of dim/city is this nu by Toron.Margin.angle_eq. On Lace, every signed pull also has flags(t)=empty. Therefore in each orientation the clipped direct term is d*r_p^2/2, each kept ell term is nonnegative, and the chord-square sum is invariant under the actual signed face bijection (orientation inversions and conjugations preserve chord). The actual higher terms are bounded by Graph.Dash.oath, so

    S(U) >= 2 H(U) - taxY(N,b,t,C,L)           on Lace.

The same inequality follows directly from the literal PathData.principal and inChannels. There is no replacement of a signed actual row or deletion of its positive square.

Use the original hemp u=1/(4 sqrt x), original salt k=w/64 with fixed 0<w<=f.linear, and original salt constant T>=1 in RoeWL.WidthK. By LargeClock.weather,
    k <= b*d*u^2/4
and 0<u<=1, 4u<=t. For every real r>=0,

    (b*d/4) r^2 >= k*(r/u)-k.

For r<=u the right side is nonpositive; for r>u, the left is at least (b*d*u^2/4)*(r/u), which is at least k*(r/u). Summing over the true face roster gives

    H >= k*totals(group,U,u)-#Face*k.

Thus on Lace, exp(H-S) <= exp(taxY + #Face*k) * diminish(u,k,U), since the original pivot face map is injective, the full nonnegative chord sum dominates the pivot sum, and diminish is the product of exactly the corresponding exp(-k*r_p/u) weights. This is precisely the `PastBound.select_log/dim_title` argument, here applied to S-H. The numerator is zero off Lace. The original `mass_dim` integrates the independent pivot Haar factors without asserting independent all-face curvature. Consequently

    E_nu exp(H) <= upperBook(n,u,T,taxY+#Face*k)/angle I.

The original `Fixed.MatchAngle.shell_angle` gives angle I >= lowerBook(n,u,stoutY,0). Apply the original `Fixed.Leak.comparison` to get the exact bound

    log E_nu exp(H)
      <= 4*N^4 log T + taxY(N,b,t,C,L) + #Face(N)*k
         + stoutY(N,b,4u,h,t,C,L) - 4 log shellMass(group,u)      (1)

where h is the same fixed direct cap used by RoeWL. The last term is exactly the original allowance for at most four unpriced fundamental generators; no replacement by an extensive log-coupling loss. All measures and both denominator/numerator here are scalar gauge only.

At the original terminal n=Theta(log^2 x), the explicit taxY=b*N^4*(C*t^3+C*t^4)+N^4*L*t^2 tends to zero, and original measuredGold/weather give stoutY<=N^4*(12*(h/2+C^2/2)+1) eventually. #Face=6*N^4, and original compareShell bounds -4 log shellMass by 4*finrank_R(MAT)*(log x/2+log4+log4). Therefore for one fixed C_0 and all sufficiently large x, (1) gives

    log E_nu exp(H) <= P_x=C_0*(N^4+log x+1).                     (2)

In the actual terminal n=Theta(log^2 x), P_x<=C_1*N^4. The logarithm was not multiplied by the number of faces.

## 2. All moments of total energy and local scalar moments

The probability estimate P_nu(H>y)<=min(1,exp(P_x-y)) follows from (2). Hence for any fixed positive integer m,

    E_nu H^m <= 2^(m-1) [P_x^m + m!].

Indeed H has the tail of at most P_x+E where E is a unit exponential; equivalently integrate the displayed tail and use (P_x+z)^m<=2^(m-1)(P_x^m+z^m). This proof does not assume each plaquette is independently Gaussian.

In particular Jensen yields E_nu H<=P_x. Convert using the fixed d>0 and b/x in [1/2,2]; for each fixed m,

    E_nu ( sum_p b*r_p^2 )^m <= C_m*N^(4m).                        (3)

The actual positive scalar nu is translation invariant. On Lace every term's mask is identically one, every kept test passes, and ell at a translated face and atom at a translated site are identical to the original based expression on the translated configuration, by the `Slot.atSite/expandAt` definitions. Therefore the complete sums over faces and sites commute with translations. For any signed orientation pull, a translation is transformed to a translation of that signed coordinate, so inChannels preserves this invariance. Product Haar is translation invariant, and the flags-empty condition is translation invariant. No invariance of a chosen toron selector is asserted.

For one fixed plaquette orientation and any p0 of that orientation, translation invariance gives the same expectation at all N^4 roots. Since sum_p (b*r_p^2)^m <= (sum_p b*r_p^2)^m pointwise, (3) yields

    E_nu (sqrt(b)*r_p0)^(2m) <= C_m*N^(4(m-1)).
    
In particular the m=1 local scalar second moment is uniformly bounded, independent of side and x. For fixed k>=2 (including odd k) interpolation of the second moment and a sufficiently high even moment gives

    E_nu (sqrt(b)*r_p0)^k <= C_k*N^(2k-4).

For odd k between two adjacent even exponents use log-convexity of the norm moments by Holder; for k=1 use Cauchy--Schwarz. This is not claimed to be a volume-independent bound for all local high moments; the displayed polynomial power records exactly the loss of using the global energy estimate.

## 3. Application to the actual toron-weighted finite comparison

For literal SU(2) curvature, |curvature|<=r_p, also after any based transport and any root Haar rotation. The actual g(x)=(x+fixed)^(-1/2) satisfies (sqrt b*g)^(-1)<=constant on the matched family. Hence for a product W of s>=1 such actual canonically weighted components, with (R^2/g)^s and other fixed bounded coefficients, Holder on the same scalar nu gives

    E_nu integral_h |W(U,h)|
      <= C_s R^(2s) * N^max(0,2s-4).                          (4)

For s=1,2 the local moments on the right have no side loss besides the engineering factors R^(2s); for any s this is polynomial in n since Yard gives R<=n. Repeated faces are permitted; no independence or disjointness needed.

In the finite Wick mixture from previous commit c00bb59527e643cea8012caeaf87edef351f6a2f, the coefficient absolute sum of b_j S_j is bounded by C*angel, uniformly on every original selected toron. Therefore (4), rather than the earlier sup exp(s*(log log x)^2), is now available when bounding the **unnormalized principal signed mixture** against any uniform toron pairing error. After division by the actual global vacuum one still has the original c_N^{-1} (the polynomial goodShare loss), not a pointwise positivity argument. For example a uniform pair/k-list error delta_{N,R} can safely be multiplied by at most C c_N^{-1} R^(2s) N^max(0,2s-4), provided other finite pairing factors are uniformly bounded (and for differences of products apply the usual telescoping). The bound cannot by itself prove its vanishing for the continuum scaling R<=n; the exact finite lattice Wick mixture may be retained instead. No separated gauge curvature correlation or all-depth normalized marked-history bound follows from absolute energy moments alone.

This is a genuine local scalar L2 normalization estimate for the exact retained actual path law, with higher moments explicit, and a much smaller price for weighted comparison. The remaining physical marked limit needs signed gauge correlations at separated points (or suitable smeared bounds), stronger vacuum comparison or actual local cancellation, and genuine microscopic -> retained source transfer. It does not justify replacing the selected GammaM or changing the regulator.

## Original source pins (SHA-256 local author overlay)

- YM/RG/PathActions.lean 21db63532bea3b8910722447910c3084354ab9a843420b80f165d49b97dec9d7
- YM/CF/Graph/Dash.lean 398df98adc5114925b7922279f86e6a5366c8f2e5c0650389361632cf425c49f
- YM/CF/Graph/Sage.lean 7891b59e5dedf038d0c1da5aa5d0515a3b8311f432acb2a5c36bcfcd50a9fe0a
- YM/CF/Fixed/PastBound.lean 2d53b981c1b61eacc981f0e8fadcf97a9971abffc18745e8d97673150b03d38e
- YM/CF/Fixed/MatchAngle.lean 14fd5d48dbaedef4fda8d4b7a04814b16552ab306e11d6b50eccf8105f925690
- YM/CF/Fixed/Leak.lean 23b4ee02706faba55ea2a3bcddb11a5a84e49825d20867766ac8d275419e50d2
- YM/CF/Fixed/LargeClock.lean 16e59543103bbaf84727236ee723dadaf10a84e5cefd25416255335d858df13c
- YM/CF/Toron/Margin.lean 708ecddf63d6b0c3cf3bcc7fb6ae88d583d3547afb7bfee102e7c38cc3efc2d4
