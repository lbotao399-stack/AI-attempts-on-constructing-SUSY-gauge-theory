# Native seam-flat four-soft swap does not automatically suppress

Fix \(m=c/N>0\), strict positive-type collar and original Wilson \(\beta=4\log N\), periodic gauge fields and exactly the original AP spin boundary condition (not changed by replacing the holonomy), both cuts. Take A and B to be the temporal links on two whole spatial layers at fixed physical separation, each deep in an opposite half, and condition the exterior flat. At each layer choose either identity or a spatially constant commuting SU(2) Cartan matrix whose **adjoint** charged eigenangles are \(\pm\pi\). Every plaquette is exactly identity at all four corners, so the collars and Wilson total action agree. The sum of adjoint holonomy angles for \(00,10,01,11\) is \(0,\pi,\pi,2\pi\) respectively. An exact gauge change can relocate these phase factors to the seam, but AP is present in every corner. Let \(p_m(\theta)\) be the original positive Pf at total adjoint holonomy angle \(\theta\); then \(p_{00}=p_{11}=p_m(0)\), \(p_{01}=p_{10}=p_m(\pi)\).

The determinant ratio obeys
\[
 \lim_{N\to\infty} \log \frac{p_m(\theta)}{p_m(0)}
   =2\sum_{\vec n\in\mathbb Z^3}
     \log\frac{\cosh(2\sqrt{c^2+\pi^2|\vec n|^2})+\cos\theta}
                    {\cosh(2\sqrt{c^2+\pi^2|\vec n|^2})+1}.
\]
This is finite at each fixed c>0; at \(\theta=\pi\) it is strictly negative since every summand is negative (the zero spatial mode suffices). Thus the actual saturated native four-corner score satisfies
\[
 \chi_N=\frac{p_m(0)^2-p_m(\pi)^2}{p_m(0)^2+p_m(\pi)^2}\ \longrightarrow\ \chi_\infty(c)>0.
\]
Exchanging the two B choices flips its sign. All four full gaps are \(O(1/N)\) by the free lowest spatial and temporal momenta, hence belong to the same original four-soft window. These are exact native allowed configurations and true determinant odds, not independently prescribed soft matrices or a deleted Pf reference.

## Proof of the holonomy limit

For spatial Fourier k write \(w=\sum_{i=1}^3(1-\cos k_i)\), \(u=\sum_i\sin^2 k_i\), and \(x=\cos t\) for time. At Wilson kernel mass one the scalar \(c_{\rm W}=w-x\) and \(h^2=1+u+w^2-2wx\). The massless overlap has real scalar part \((1+c_{\rm W}/h)/2=|D_0|^2\); massive singular square is
\[
 a_m(t,k)=\frac{1+m^2}{2h}(h+\kappa(w-x)),\qquad
 \kappa=(1-m^2)/(1+m^2).
\]
The determinant of the spin block is \(a_m^2\) because there are conjugate spin eigenvalues with degeneracy two; the positive Majorana Pf contributes \(a_m\) per color Fourier label. The neutral adjoint color cancels in the ratio. The two charged colors have the same AP determinant product with opposite \(\theta\); hence the overall factor 2 in the displayed limit.

When w is smaller than a fixed sufficiently small w0 and m is small, define \(x_+>1\) as the positive root of
\[
 h^2-\kappa^2(w-x)^2=1+u+(1-\kappa^2)w^2-2(1-\kappa^2)wx-\kappa^2x^2=0 .
\]
At x=x_+, \(w-x_+<0\), so \(h_+=h(x_+)=\kappa(x_+-w)>0\). The exact factorization
\[
 h+\kappa(w-x)=(x_+-x)\big[\kappa+2w/(h+h_+)\big]
\]
follows by the difference of square roots. The log of the prefactor in \(a_m/(x_+-\cos t)\) is uniformly analytic/bounded in a fixed strip in complex t, including the limit m=0,w=0: choose w0 ensuring h close to 1 throughout the strip and the bracket separated from zero. For w≥w0, the free overlap scalar itself is uniformly separated from zero on the real time circle (its only massless zero requires the full four-momentum zero), and compactness of spatial BZ then gives a uniformly analytic/bounded log \(a_m\) in a fixed complex strip. All such analytic log functions have Fourier tails \(\le Ce^{-c|\ell|}\). Evaluating the difference between their sums on two shifted N-point time grids only uses Fourier modes at nonzero multiples of N, giving \(O(N e^{-cN})\) per spatial k, hence still exponentially small after all \(N^3\) k. This controls the potentially signed hard contribution, rather than assuming its sign.

For the isolated scalar pole factor, Chebyshev gives the exact AP product
\[
 \prod_{j=0}^{N-1}\left[x_+-\cos\frac{2\pi(j+1/2)+\theta}{N}\right]
   =2^{1-N}[\cosh(N\operatorname{arcosh}x_+)+\cos\theta].
\]
The AP plus sign before \(\cos\theta\) is necessary. \(x_+-1\asymp m^2+u\) uniformly in the small-w sector by evaluating the quadratic at 1 and using its derivative bounded away from zero near that root: value at 1 is \(u+(1-\kappa^2)(w-1)^2\). At fixed \(k=2\pi \vec n/N\), the expansion yields \(N\operatorname{arcosh}x_+\to 2\sqrt{c^2+\pi^2|\vec n|^2}\). In the small-w sector \(u\asymp |k|^2\), so \(N\operatorname{arcosh}x_+\ge C_c(1+|\vec n|)\) for principal \(\vec n\). Each log ratio is dominated by \(C_c e^{-c_0|\vec n|}\), even at \(\theta=\pi\), since \(m=c/N\) with fixed positive c. Thus dominated convergence gives the stated spatial sum with no continuum analytic assumption.

## Scope relative to native marked problem

This rules out vanishing swap odds uniformly on native four-soft rectangles or solely from geometric separation, equal Wilson action, admissibility, or a low energy cutoff. There are open finite-N four-corner neighborhoods preserving the nonzero sign by continuity, with positive conditional Haar measure for all exterior configurations in a sufficiently small neighborhood of the prescribed exterior. One may take sup-link perturbations O(N^-7): uniform gapped overlap Lipschitz gives O(N^-7) operator change, full mass resolvent m^-1 and dimension O(N^4) give O(N^-2) changes in each corner log Pf, and the strict plaquette collar persists. This makes the obstruction robust as a pointwise regulator statement, not a claim of thermal prevalence. On exactly flat histories native plaquette-gradient marks vanish; also a strictly local gauge-invariant half probe sees no difference between pure gauges on its contractible open temporal half solely from these uniform temporal layers. Different native marked behavior in nearby histories requires a weighted calculation and cannot be inferred from this unmarked counterexample. No claim of ambient RP failure or of closing the exterior odd Fisher criterion.