# Actual compact weak stationary scalar: absolute remainder by exact-edge interpolation and dilation within its sector

Research-only continuation of e1a833 classical relative force, fae324 loop/Haar relative force, and 467655 fixed smooth-bundle scalar calibration. Unlike a path to the identity, the path below preserves the underlying smooth bundle and dilates the actual compact curvature. It fixes the stationary additive constant for a true compact raw WEAK input on a growing native halo with an explicit radius factor. It does not supply an arbitrary nonflat exterior comparator, a rank-changing physical repair, or a normalized charged scalar. Original L,J, stiffness, actual complete stationary metric/C3,C4 and loop data fixed. Use the actual fundamental SU2 convention and true full compact flat-exterior lift, with enough margin to embed in arbitrarily large periodic boxes. No scalar from generated connected integration is included.

## 1. Actual compact exact-edge interpolation and genuine dilation path

Let V be a genuine native coarse configuration on the lift with all curvature contained in a ball/cube of radius R≥1, flat exterior in the complete relevant margin, fundamental cap δ sufficiently small, E=Σ_p r_p(V)². View this as an isolated compact proof field, not a claim about the original physical exterior. Use the same external primary exact-edge local interpolation as NP acb215ba §1 (Yuan arXiv:2612.01398v1 §4.2 Eq4.2, original corner construction in the fundamental quaternionic SU2 fiber; all cells glued by their actual face construction). It produces a smooth connection A on the reconstructed bundle over the lift with EXACT original vertex-to-vertex edge holonomies in the supplied site frames. For each unit cube C its actual local curvature satisfies
   sup_C |F_A| ≤ C e_C,
where e_C is the maximal actual fundamental chord among the finite active corner paths/faces in that fixed neighborhood. This local version is precisely the original active-cell proof cited in acb215ba; no global sup derivative of an arbitrary critical gauge is used. The genuine finite incidence gives
   sup |F_A|≤Cδ,  Σ_C e_C²≤C E.
Also F_A vanishes on every cube whose complete active face neighborhood is flat. Hence its curvature has compact support within R+C. On the simply connected flat exterior of the compact set one can choose its actual parallel frame, and extend through the outer flat region to a sufficiently large physical torus. This is an extension of the bundle/connection with its actual clutching; no global trivialization at infinity is claimed. The exact edge interpolation may be read on the lift as a fixed smooth connection in this bundle regardless of topological sector.

For t≥1 use the pulled-back connection by dilation φ_t(x)=x/t on the lift. Define V_t as its true unit-edge holonomies. Choose the site frame at x initially equal to the original vertex frame for t=1, and along t transport it using A along the actual curve x/t. This is defined at every original native lattice site and needs no global gauge trivialization. Thus V_1=V exactly, up to the innocuous exterior parallel framing. The continuous t path preserves the pulled-back smooth bundle; it never claims that a nontrivial sector is weakly connected to flat.

For a unit face at x, its image in the original A coordinates has area t^-2. The exact holonomy bound by curvature on the small rectangle gives
    r_p(V_t) ≤ C t^-2 sup_{image patch}|F_A| .
This bound follows by differentiating parallel transport around the rectangle in one transverse coordinate, with unitary end factors, and does not need abelian Stokes. Each such patch meets a bounded number of original cubes, and each original cube can be read by at most C t⁴ faces of the rescaled unit lattice. Hence the true uniform weak cap, energy and compact support satisfy
    δ_t ≤ Cδ t^-2,   Σ_p r_p(V_t)² ≤ C E,   support radius ≤C t R. (1)
The constants are absolute for the fixed local interpolation. In particular the actual uniform weak stationary chart of e1a833 applies at every t if δ small enough after the original step constants.

The exact moving-link derivative is also controlled by curvature, without a derivative of the interpolated potential. A link at x is the A holonomy along s↦(x+s e_i)/t, s∈[0,1]. Its site frames move by parallel transport in t, so the endpoint connection terms cancel in its t derivative. The remaining integral is the actual curvature insertion (the usual differentiated parallel-transport equation): its operator norm is bounded by
    ∫_0^1 |F_A| · |∂_t((x+s e_i)/t)| · |∂_s((x+s e_i)/t)| ds
      ≤ C (|x|+1)t^-3 sup_{image patch}|F_A|.
For links whose strip reads compact curvature, |x|≤C t R, and all other link derivatives vanish in the moving parallel frames (flat exterior). The same original-cube incidence gives the global invariant link velocity bound
    ||dot V_t||₂ ≤ C R √E.                                      (2)
Thus no C^1 bound on a critical global interpolating gauge is used. The factor R is explicit and important.

## 2. Actual finite period and relative scalar at infinite volume

For any fixed dilation range 1≤t≤T, embed these compact curvature fields in the same sufficiently large periodic native torus with flat exterior. The actual bundle/clutching may be retained in that compact region; the exterior parallel frames can be chosen to be trivial on the additional empty collars, so matching interior link coordinates and all complete rooted paths remain exact. Frame changes at sites have no effect on the gauge-invariant scalar. Choose the torus large enough for the injective weak-force comparison patches and all intended supports; then take its size to infinity at this FIXED T.

For either stationary discrepancy R_cl=F−A_out or R_loop=L−L_out, define its compact relative scalar by
   Rbar(V)=lim_{period→∞}[R(V_embedded)−R(1)].
This limit exists for fixed compact V. Indeed the actual classical rooted densities and actual log-H diagonal/Haar densities of 467655 have exponentially localized dependence by the endpoint stationarity and resolvent bounds. At any root in the exterior, compare to flat on a true neighborhood of radius proportional to its distance from the actual curvature support (and within the finite period); the local density difference is Ce^{-c distance}, plus the genuine winding term Ce^{-c period}. Only absolutely weighted finite row tails are used, so summing outside growing compact collars converges. On common compact inside neighborhoods, the two finite-period actual stationary solutions and determinant densities agree to exponential error in the empty outer margin by the same endpoint/contour resolvent argument; exact finite-period Fourier kernels are their common absolute periodizations. Hence increasing the period gives a Cauchy relative sum, not a difference of uncontrolled extensive constants. The same argument is uniform for t in each fixed [1,T] with common compact support bound. For the path derivative, the e1a833/fae finite-size local force error can be integrated over that common finite interval and then its exponentially small period factor tends to zero. In particular we do NOT integrate a growing T in a fixed period, or drop flat holonomy winding before taking this limit.

Apply the actual classical fourth-order and loop second-order force discrepancy to this genuine weak path. Using (1),(2),
 |Rbar_cl(V_T)−Rbar_cl(V_1)|
   ≤ C ∫_1^T δ_t³ ||r(V_t)||₂||dot V_t||₂ dt
   ≤ C R δ³ E ∫_1^T t^-6 dt
   ≤ C R δ³ E,
 |Rbar_loop(V_T)−Rbar_loop(V_1)|
   ≤ C ∫_1^T δ_t ||r(V_t)||₂||dot V_t||₂ dt
   ≤ C R δ E ∫_1^T t^-2 dt
   ≤ C R δ E.                                                  (3)

These are true relative stationary classical and loop scalar actions along the same actual compact weak bundle path; all fixed-step loop constants included. We have not concluded the crude force bound determines a sector constant until the next reference limit.

## 3. The actual smooth-bundle calibration fixes the endpoint T→∞

Choose a fixed physical torus containing the original A's compact curvature support in its interior with a fixed positive flat exterior margin. Its pulled-back exact holonomy sample at mesh h=1/T is precisely V_T on a native torus of size T times that fixed physical side, up to the harmless transported site frames. Choose T along a sequence satisfying the actual integer and spacing-ratio period divisibility (e.g. suitable integers); the path estimate holds for every finite T in a sufficiently larger torus independently. At this finite sampled torus the absolute smooth-bundle scalar calibration of 467655 applies to the FIXED smooth interpolated A, proving R_cl(V_T)−R_cl(1) and R_loop(V_T)−R_loop(1) both tend to zero. Its constants can depend on the fixed starting V and A; no uniform smooth higher derivative estimate in the original growing family is needed to take this reference limit for each V.

The compact relative stationary scalar at infinite volume differs from this finite-period relative scalar by an error tending to zero with T: the true flat exterior margin in native units is ≥c T, and both centered density sums agree there up to exponential locality and the actual winding bound. The number of native roots in the containing region is polynomial T⁴ (for fixed starting R); the tails over larger empty regions are summable in distance. This justifies taking the smooth reference limit of Rbar(V_T) after the fixed-T period limit. No exchange of a growing physical volume with a weak-field expansion is made.

Let T→∞ in (3). Since the two smooth endpoint discrepancies tend to zero even in this fixed smooth bundle, we obtain the genuine absolute compact-sector stationary remainder
       |Rbar_cl(V)| ≤ C R δ³ E,
       |Rbar_loop(V)| ≤ C R δ E.                                (4)
In particular, for the combined original weak scalar after dividing by β, the remainder is bounded by
       C R (δ³+β^-1 δ) E .
This fixes the sector-additive ambiguity for these actual compact WEAK raw fields by dilating within their interpolated bundle, not by assuming a weak path to the trivial configuration or deleting a possible topological constant. The result is uniform in starting R,δ,E for the stated actual local interpolation bounds and fixed step, since only the estimates (1),(2) enter its quantitative constant; the merely pointwise smooth endpoint calibration is used just to identify the zero limit. Finite large physical period versions retain their explicit exponential empty-margin error.

## 4. Scale and physical limitations

For genuine compact halos whose native radius R is a power of the bare inverse coupling, at δ=β^-1/2+o(1), the right factor in (4) after β normalization is R β^-3/2+o(1). It vanishes for R≤β^q with q<3/2, subject to the true original step constants. This is a significant wider compact receiver than a fixed microscopic radius, but not at a fixed physical radius R~1/a or arbitrary exponential growth. The noise-free/native chart and compact exterior are not automatically true of later raw fields; any local surgery embedding must be established with its real shell action and no active repair in the used weak input. The stationary classical minimum compares to fine actual unmasked Htilde+C3+C4+α noise, and the loop remainder uses its actual stationary Hessian+Haar; neither is the clipped effective action or the numerical connected fermion/gauge pressure. Actual normalized generator including these, and the occurrence of the compact domain under the original charged law, remain independent. No score.
