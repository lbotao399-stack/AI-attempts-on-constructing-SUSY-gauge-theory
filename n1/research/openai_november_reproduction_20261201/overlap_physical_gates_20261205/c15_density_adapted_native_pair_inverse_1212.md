# Frozen native adjacent pair: density-adapted paths and polynomial bounded-reader inverse form

This controls all frozen exteriors with nonempty admitted pair interior for bounded, conditionally centered readers. It proves the L-infinity to H-minus-one bound for the original fixed-positive-width terminal-Pfaffian pair conditional. It is not a uniform L² gap, not a claim about a different massless terminal law, and not a score by itself. Let β≥0, physical support angle ρ=4 arcsin(1/480)<.009, s=s(ξ)>0 the largest common angular margin at the frozen exterior, δ the current minimum margin, X,Y the fixed private cap intersections, and d(x,y)<ρ the one shared face in the quaternion coordinates after its isometry. Work first with the scalar joint law, normalized touched factors in [0,1], density W(X,Y)/Zξ in absolute product Haar. The actual positive terminal-Pf pair conditional has density ratios bounded by a fixed factor to this law, and one-coordinate forms compare by the conditional variance infimum by the endpoint trace-norm Pfaffian comparison: the difference of the two-link Wilson stencil is bounded in rank and trace norm; the positive-gap endpoint sign resolvents preserve the trace-norm bound, and the positive fixed-width terminal matrix and its inverse have the same endpoint bounds. The resulting density comparison transfers one-coordinate variances by their conditional infimum formula.

## The exact smooth collar has only a fixed-factor distortion from an affine-slack log-concave density

Write r_f=2 arcsin(1/480)=ρ/2, A=115200 and u=ρ−r. The generating factor is positive exactly for fundamental chord <1/240, i.e. angle <r_f. The two-support intersection in the convolution has positive Haar measure exactly for r<2r_f, by the geodesic triangle inequality and the midpoint. Thus ρ is the exact convolution radius; 2 arcsin(1/240) is only the larger angular bound implied by the loose hard chord cap 1/120. On S³ the radial angular Haar formula for f*f at angle r close to ρ is a fixed constant times
  1/sin r ∫_{a,b≤r_f; |a−b|≤r≤a+b} f(a) f(b) sin a sin b da db .
Indeed cos b=cos r cos a+sin r sin a k for uniform k in [−1,1] (axis scalar product under S² Haar); the first Haar factor is sin²a da, so change variables k→b. Near r=ρ, set x=r_f−a, y=r_f−b. The domain is exactly x,y>0 and x+y≤u and the sine factor is comparable to a positive constant. For c0=1/(A sin r_f),
  −log f(r_f−x)=c0/x+O(1)
uniformly as x→0. With m=u−x−y≥0 and l=x−y,
  1/x+1/y = 4/(u−m) · [1−l²/(u−m)²]^-1
            ≥4/u+4m/u²+4l²/u³.
An upper bound on the integral follows by Gaussian-exponential integration, and a matching lower follows on 0≤m≤c u², |l|≤c u^(3/2), where the excess over 4/u is bounded. The Jacobian is constant. Thus exactly up to fixed factors,
  w(ρ−u)/w(0) ≍ u^(7/2) exp(−c*/u),  c*=4c0.
For v=cos r−cosρ, one has v=sinρ·u+O(u²), hence 1/u=(sinρ)/v+O(1). By positivity and continuity away from the endpoint, the actual factor on the whole cap is comparable within fixed positive factors to
  ψ(v)=v^(7/2) exp(−K/v),    K=c* sinρ.
Its log is concave and increasing. The ordinary Wilson factor at each touched face is exp[−β(1−cos r)] and hence log affine in v. Therefore the finite product actual W is comparable, by a constant uniform in β and exterior, to W_ref formed from ψ(v) and the exact Wilson factors. For v≥cε>0, its log varies Lipschitzly in the site quaternion distances with constant C(β+ε^-2). This uses bounded angular derivatives of cos, not a derivative of a two-sided estimated density.

## Every individual dot slack interpolates affinely in the corrected path

For core endpoint pairs, form normalizations of u_t=(1−t)x0+t x1 and analogous v_t for y. Each private face dot before normalization is exactly affine, and division by ||u_t||≤1 increases all private dots since they are close to one. For the x displacement angle a this additional gain is at least .48 τ a², τ=t(1−t); similarly for y. Let A=max(a,b)≤2ρ. The target shared angle θ* is defined by its dot equal to the affine interpolation of the two endpoint shared dots. Its chord is the square-root of the affine interpolation of endpoint squared chords. Since ||u_t−v_t||² is convex and
  ||u−v||²=(||u||−||v||)²+||u||||v||·||û−v̂||²,
the shared angular overshoot above θ* is at most Cρ τ A² (one may use a fixed absolute constant from the exact normalized chord identity; retaining the RMS target chord changes no estimate). Move the larger-travel coordinate along the shortest geodesic toward the other by exactly this positive overshoot. It loses at most Cρ² τ A² in every private dot (during the short move private angles ≤2ρ); this is smaller than that coordinate's extra margin. The other private dots are unchanged. The target may be zero; the correction is continuous even at a coincident pair because its displacement then tends to zero. If both endpoint shared chords are zero then the interpolants already coincide. Hence every private and shared v along the corrected path is at least the affine interpolation of its endpoints. The actual path lies in the smaller endpoint core, and log-concavity in the scalar slacks yields
  W(path_t) ≥ c W(endpoint_0)^(1−t) W(endpoint_1)^t
with c uniform in exterior and β. No assumption of a common private center or ambient convexity on SU(2) × SU(2).

## Core variance via an exact Haar-Metropolis comparison

The Gibbs single-coordinate form is conditional variance. On each frozen-other-coordinate fiber compare to one Metropolis rejection update with proposal *uniform full SU(2) Haar*, accepting by min(1,W(new)/W(old)); the fiber stationary law is unchanged and any invariant reversible Markov form is at most twice its variance. Thus global Metropolis form ≤2 times Gibbs form. Importantly its exact non-diagonal raw two-draw coefficient is min(W(old),W(new))/(2 Zξ), with **no conditional partition denominator** and no extra small density factor. This comparison is a proof device, not a change in the physical dynamics.

Let z_* maximize W on the compact closure of the pair domain; W positive for some interior pair and vanishes at its boundary so z_* is interior. Write S=1+β+s^-1. Testing a feasible point with margin ≥s/2 in the exact collar asymptotic gives Wmax≥exp(−C S). Conversely at any point with δ the upper collar of a tight face yields W≤C exp(−c*/δ). The maximizer therefore has δ(z_*)≥c/S. Fix ε0=c0'/S small and one reference product Haar box B_* of radius r_*=c ε0²/(1+β) centered at z_*; let a_*=mean of h in B_* under normalized Haar. On any core Kε, 0<ε≤ε0, set r=c ε²/(1+β). The actual/reference comparability and log-reference Lipschitz imply W comparable to its center uniformly throughout each radius-r box centered in Kε. Boxes lie inside K_{ε/2}.

Cover Kε using O(r^-6) radius-r boxes with centers in that core. Join each center z to z_* by the corrected path. Every point of its path has W≥c W(z), so every radius-r box centered along it has W≥c' W(z). A finite r/4-net of the compact continuous path has O(r^-6) centers and a connected chain graph of nearby boxes, since the open enlargement of the net covers the connected path; simple paths then use at most O(r^-6) boxes. Use radius r boxes around centers, ensuring overlaps comparable to r^6 by choosing the net scale a sufficiently small multiple of r. No path differentiability estimate is needed.

For each such product box B, the normalized product-Haar variance is bounded by C Zξ/[W(z) r^9] times the true pair Gibbs form: restrict both endpoints of each exact single-coordinate Metropolis draw to B; the Haar factors for two x coordinates and one y, or vice versa, contribute r^9, and the min density costs only W(z). Use the elementary product Haar conditional-variance inequality. Successive box means differ in square by C times the sum of these normalized variances using common-overlap Haar, and telescope with the polynomial number of boxes. For the last radius-r box at z_*, compare its mean to a_* using B_* variance and the Haar-volume quotient ≤C(r_*/r)^6, also polynomial; Wmax≥W(z) in that estimate. Finally integrate over the initial box with W≤C W(z), volume O(r^6), and divide by Zξ. Its W(z) and Zξ exactly cancel the preceding variance factor. Sum the polynomial cover:
  ∫_{Kε} |h−a_*|² dμξ ≤ C (1+β)^P ε^(-P) E_pair^ξ(h)
with fixed finite P and exterior-uniform constants. This is true even for nearly pinched exteriors; no exp(C/ε) remains.

## Actual boundary dyadic sum for bounded centered readers

The reference maximizer ball supplies Zξ≥c r_*^6 Wmax≥c r_*^6 exp(−CS). At current δ≤ε, W≤C exp(−c*/ε), thus
  μξ(δ≤ε) ≤ C poly(S) exp(−c*/ε+C S).
Native density comparison transfers this tail and the core form estimate to the actual terminal-Pfaffian law. For ε_j=2^-j ε0, take ε0=c0'/S with c0' small enough that CS≤c*/(2ε0). Decompose the full support into K_{ε0} and shells K_{ε_j} minus K_{ε_{j-1}} (j≥1). For a bounded reader f centered in the actual conditional probability, subtract the same a_* from h. The pairing on shell j is bounded by ||f||∞ times the square root of its probability times the square root of the core bound at ε_j. The exponential in 2^j dominates every polynomial in 2^j, while the initial core has probability ≤1. Hence
  |⟨f,h⟩_{μξ}| ≤ C S^P ||f||∞ sqrt(E_pair^ξ(h)),
with another fixed P, or the square of this for the conventional inverse-generator quadratic form. This closes a bounded-reader conditional estimate, not an L² spectral gap for arbitrarily concentrated f. For a full exterior-averaged pairing, Cauchy–Schwarz in ξ gives the integral of S^(2P)||f||∞² as the cost, if finite. The established native optimal-margin tail gives polynomial inverse-margin moments at each finite cutoff, indeed polynomial in the known log normalizer loss, not a cutoff-uniform constant. No claim that the bound meets the physical residual scale or closes C15; next compare the precise required source norm/scaling rather than replacing it by an unbounded reader or reporting a grade.

### Lᵖ rather than just bounded readers

For any fixed p>2, Hölder on each dyadic shell instead gives ||f||_{Lᵖ(μξ)} μξ(shell)^(1/2−1/p) times the local L² norm of h−a_*. The strictly positive probability power still absorbs every polynomial cover cost, so the same conditional estimate holds with ||f||_{Lᵖ(μξ)} and a constant depending on p. Averaging in the original exterior law and using Hölder once more, a sufficient ambient cost bound is C_p ||S^P||_{L^{2p/(p−2)}(ξ)} ||f||_{Lᵖ(joint)} sqrt(E_pair(free test)). The old original collar tail supplies the required finite polynomial moments of S at every cutoff, not a volume-uniform rate. The argument fails at p=2, where the shell probability power is zero.

### Finite-volume ambient cost stated explicitly

Let Z be the original full normalized-collar Wilson and terminal-Pf partition with all common identity factors removed, and suppose its normalized integrand is bounded by one in that convention, as in the original two-face collar tail. The latter gives P(s^{-1}>L)≤min(1,C exp(-2c_* L)/Z) for large L. Splitting at L₀=(log_+(C/Z)+1)/(2c_*) and integrating the exponential excess shows that for every fixed finite r,

    ||S||_{L^r(exterior)}≤C_r [1+β+log_+(C/Z)].

This gives an explicit ambient Hölder cost in terms of the true bulk log normalizer, not a uniform-in-volume estimate. It is therefore necessary to compare the actual physical reader norm and cutoff scaling separately before using this result for a gate. No change to the physical stochastic generator, running law, source, or grading.
