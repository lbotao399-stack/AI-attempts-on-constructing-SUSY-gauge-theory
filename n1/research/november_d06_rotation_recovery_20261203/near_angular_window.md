# D06 scalar relative-angle window on the native selected-mass history

Issue #300 D06 / PR #303 input ec93a09b34e41199524b9fe4feb09776cec2ae84, human Renko6626, native ChatGPT Astra astra_measure, independent fresh_scope_audit and parent math/replay. Wilson–Majorana only; no Codex. Same original strict-subpole calendar and common selected masses (or historical normalized mass average) as [mass_selected_variance.md](mass_selected_variance.md). Fixed physical P=Na, beta=4log N/K, fixed chart with relative support |z|<R<P/2, fixed smooth compact scalar two-slot test F. Not a tuned mass, general hierarchy, or volume theorem.

## 1. Actual larger near window

By the original H3 decomposition of frozen_loop_rotation.md, the complete physical two-mass angular defect equals, up to O_F,P(a² beta^8)+O(a^p) for every p, the qpoly covariance contribution
```
a^-2 sum_h C_N(h) psi(ah),
phi(z)=int F(x,x+z) dx, psi(z)=phi(z)-phi(Q^-1 z).
```
Here Q is any fixed proper rotation and the relative test is periodically extended inside the guard. Exact anchor cubature (rp_angular_nonimplication.md) gives O(a^{j-6} poly(beta)) for arbitrary order j, hence paid. We can work with the proper-hypercubic invariant all-AP tagged lift's centered q covariance (including between-tag means), or with the complete qpoly original signed law: mass_selected_variance.md §§2–3 transfers their pair readings, including thermal seam restoration, with a superpolynomial error per pair. All polynomial N weights used below are paid. In the invariant lift the unnormalized DFT C_hat(k)=sum_h C_N(h) exp(-2pi i k.h/N) of the covariance is nonnegative and
```
sup_k |C_hat(k)| <= M_N = C beta^(15/16)
```
on the common selected good masses, using (2),(5) there and absorbing lower log terms. The same bound holds after normalized mass averaging, since the estimate is for the same fixed profile family and the original bounded mass average of covariance, not covariance of a newly mixed mass law.

Replace psi by its finite proper signed-permutation group average psi_bar. The sum is unchanged. Its constant is zero, odd jets through cubic vanish by -I in the group, and the Hessian average is a multiple of I (paired sign flips kill off-diagonals and signed permutations equalize the diagonal). Its trace is zero because rotation preserves the original trace. Thus all derivatives through order 3 vanish at 0. The spherical average of psi_bar is zero at every radius by SO(4) invariance of spherical surface measure.

Fix a smooth radial cutoff chi supported in |u|<2 and equal to one for |u|<=1. Let T>=1, 2T<N/2, aT<=1. Define f_h=chi(h/T) psi_bar(ah) using the guarded centered lift. Then f_h=(aT)^4 g(h/T) with g(u)=chi(u)psi_bar(aT u)/(aT)^4. Taylor with vanishing jets proves uniform compact C^s bounds of g for every fixed integer s; for derivatives j<=4 use the Taylor remainder of derivative j, and for j>4 use aT<=1. Integration by parts gives |g_hat(xi)| <= C_s(1+|xi|)^-s. With normalized DFT f_hat(k)=N^-4 sum_h f_h exp(-2pi i k.h/N), Poisson summation gives
```
f_hat(k)=(aT)^4 (T/N)^4 sum_{m in Z^4} g_hat(2pi T(k/N+m)).
sum_{k mod N}|f_hat(k)| <= C (aT)^4 (T/N)^4
                  * sum_{j in Z^4}(1+(T/N)|j|)^-s
                         <= C (aT)^4,       s>4.
```
The last bound is shell summation (T/N<=1). Exact Fourier pairing now gives
```
|a^-2 sum_h C_N(h) f_h| <= a^-2 M_N sum_k |f_hat(k)|
                          <= C a² T^4 beta^(15/16).           (1)
```
Choose T=floor(a^-1/2 beta^(-15/64-eta)), any eta>0. Eventually T grows faster than every fixed power of beta, 2T<N/2 and aT->0. The near angular contribution is O(beta^(-4eta)). Unlike the axial fourth-time moment in scalar_time_moment.md, (1) holds for arbitrary smooth relative angular tests on a *radial* window and needs neither positive time weights nor pointwise covariance decay. It extends the previously paid polylogarithmic relative window in disjoint_collar_covariance.md to mesoscopic fine-unit separation. It remains a shrinking physical radius at fixed P. Neither selected mass nor this bound extends to an unrelated Ward root.

## 2. Far target reduced to anisotropic covariances

Split 1-chi(h/T) into smooth radial dyadic annular cutoffs chi_r(h), with bounded overlap, r comparable to T,2T,..., R/a (enlarge constant support in the last annulus to include the test). Let B_N(r) be the supremum of
```
|sum_h chi_r(h) C_N(h) u(h/r)|
```
over smooth u supported in a fixed annulus enclosing the support of chi_r(h) after rescaling, ||u||_{C^s}<=1, with zero spherical average on each radius (proper hypercubic invariant u sufficient). A cutoff equal to one on the support of chi_r and radial leaves this constraint intact. As in §1, u proportional to psi_bar(ar u)/(ar)^4 times that cutoff has uniformly bounded fixed C^s norm for ar<=C R. Consequently the full defect is bounded by the paid near/contact errors plus
```
C_F,P a² sum_{dyadic r>=cT} r^4 B_N(r).                  (2)
```
The genuine sufficient supplier B_N(r)<=C beta^p r^(-2-epsilon), epsilon>0, has precisely the same summation exponent as the absolute shell criterion of physical_exterior_handoff.md, but need only hold in these anisotropic signed pairings. An isotropic *continuum* long contribution need not vanish. More generally (2) itself may tend to zero, or have a separately paid finite-volume remainder in the specified outer P->infinity exhaustion on fixed compact supports. This is not an estimate of B_N. In the distributional dual of any rotation-invariant guarded ball test norm, the anisotropic component (I-P_rad)K of K=a^-2 sum_h C_N(h)delta_(ah) has norm between one half and one times sup_Q ||K-Q_*K|| by triangle inequality and Haar averaging. This identifies the entire target, not just a finite harmonic. No arithmetic equality of Fourier radii is presumed.

Midpoint subtraction was exact for the axial positive fourth-time reader, not for this general angular test. In direction i its contribution would additionally require
```
a^-2 sum_{h_perp} C_N(N/2,h_perp) sum_{h_i} psi_bar(ah).
```
Zero spherical average does not imply zero axial marginal. Averaging over four directions preserves hypercubic symmetry, not full rotational invariance. We use the full centered C in (2), so do not discard this term or implicitly require zero midpoint. Original finite physical torus may have anisotropic images even from isotropic infinite-volume dynamics. D10 outer volume remains essential.

## 3. Discrete radial Fourier equality is insufficient even in an exhaustion

An auxiliary positive-type periodic covariance K(z)=sum_{i=1}^4 cos(2pi z_i/P) has Fourier coefficients exactly constant on each integer norm shell. Along a coordinate axis and four-coordinate diagonal at equal distance, for x=2pi r/P, their difference is cos x+3-4cos(x/2)=2(1-cos(x/2))², nonzero generically. Thus no fixed-torus angular theorem from shell equality alone.

Even along P_m=2pi*2^m, m>=1, let the Fourier measure have total mass one, equally supported on |k|²=4^m with physical momentum k/2^m. For m>=2 the squared norm is divisible by 8, forcing all four coordinates even (odd square=1 mod8, even square=0 or4). Iterate to |j|²=4, with exactly 24 solutions: eight ±2e_i and sixteen (±1)^4. Hence every m has exactly the same physical directions S={±e_i} union { (±1)^4/2 }. The physical covariance K_m(z)=1/24 sum_{s in S} cos(s.z) is independent of m, smooth, positive type, proper hypercubic invariant, and has exact integer-shell equality. Along e1 versus (e1+e2)/sqrt2 the unnormalized moments at degree 2 and 4 agree (6 and 3 respectively), but at degree 6 differ (9/4 versus 3/2). The difference of unnormalized cosine kernels is -r^6/960+O(r^8), hence nonzero at sufficiently small r even as P grows. Broad radial momentum regularity or control of continuous angular distribution would be additional hypotheses. This example is not an actual Wilson–Majorana measure or a D06 counterexample; it merely disqualifies the discrete-shell inference. It need not satisfy all-axis reflection positivity; none is used in this inference.

## Remaining task

On the actual current history the far anisotropic shell bound (2), full tuned mass/contact/source mixing, graded Spin(4) family, and D10 exhaustion are unpaid. Owner PR268 at 4c7d8861b71383f8a5ae09bc475ffb0ece46d0d6 concerns overlap Fisher reference mixing and nodal charts, not this actual Wilson scalar angular control. Existing local force Ward identities do not pay exterior neutral scalar connected moments. No score or milestone claim. 
