# Center-paired terminal localization and its mixed response

The fixed positive cap suppresses the wrong sign of the fundamental
heat predictor near its antipode, even for a center-even adjoint mark.
One can localize the **quotient** chart instead, retaining the center
fiber and its normalized contacts. This repairs the antipodal fixture
without assuming the original Wilson history is center-even linkwise.

Freeze the exterior and a cap center \(C\) independent of the marked
parameters. Use \(r<\pi/2\), and restrict the terminal heat with density
proportional to \(\exp(\kappa\langle V,Q\rangle)\) to the disjoint union
\[
 {\cal D}=\{Cw:\theta(w)\le r\}\sqcup\{-Cw:\theta(w)\le r\}.
\]
In folded coordinates retain \(\sigma\in\{+1,-1\}\), \(V=\sigma Cw\),
and \(T=C^{-1}Q\). Exact cap-normalized density is proportional to
\(\exp(\sigma\kappa\langle w,T\rangle)\) in the two fibers. Consequently
the folded marginal has density \(2\cosh(\kappa\langle w,T\rangle)\)
up to normalization; the conditional sign weights are
\(e^{\sigma\kappa\langle w,T\rangle}/(2\cosh(\kappa\langle w,T\rangle))\).
Both the sign weights and the normalization are analytic in the
predictor. Under frozen left/right link gauges the set and folded
representation transform covariantly. Replacing \(V\) by \(Cw\) in
a mark is legal only when that mark is even under \(V\mapsto-V\); in
particular one cannot make that replacement throughout the fundamental
Wilson action or a general half-integer marked coefficient.

## Derivatives of the normalized heat

At fixed \(\kappa\), the original unfixed heat and its restriction
to the paired cap have the same *bare* scores
\(s_i=\kappa\langle V,\partial_iQ\rangle\) and
\(s_{12}=\kappa\langle V,\partial_{12}Q\rangle\) in \(V\) coordinates,
but separate normalized centering. In either law,
\[
 \partial_{12}\mathbb E F
  =\mathbb E F_{12}+\operatorname{Cov}(F_1,s_2)
    +\operatorname{Cov}(F_2,s_1)+\operatorname{Cov}(F,s_{12})
    +\operatorname{Cum}(F,s_1,s_2).
\]
The third cumulant is the expected product of the three centered
quantities. Deriving this before folding keeps the sign response
exactly. For example, at fixed \(w\) with \(z=\kappa\langle w,T\rangle\)
the logarithm of the folded unnormalized weight has mixed derivative
\[
 z_{12}\tanh z+z_1z_2\operatorname{sech}^2z.
\]
The last term is the conditional sign covariance; dropping it is
not folding the original derivative.

Let \(\epsilon=\mathbb P_{\rm all}(V\notin{\cal D})\). The unconditional
expectation and the conditional expectation on \({\cal D}\) of any
bounded function differ by at most \(2\epsilon\) times its sup norm.
Expanding the moments in each covariance or cumulant, and applying
that estimate to one factor at a time in the products of expectations,
bounds the two response differences. In particular if \(Q_i,Q_{12}\)
and \(F,F_i,F_{12}\) are bounded by fixed constants, the error of
the value, the first response and the mixed response is respectively
at most \(C\epsilon\), \(C(1+\kappa)\epsilon\), and
\(C(1+\kappa)^2\epsilon\). These are original normalized responses,
not responses of a subnormalized kernel.

If \(d(Q,C)\le r/2\) or \(d(Q,-C)\le r/2\), the cap centered at the
aligned sign contains \(B(Q,r/2)\) by the triangle inequality.
The normalized SU(2) heat radial law about \(Q\) has density
proportional to \(\sin^2\theta\,e^{-\kappa(1-\cos\theta)}\).
Using \(1-\cos\theta\ge 2\theta^2/\pi^2\), \(\sin\theta\le\theta\),
and the lower Gaussian-mass bound from \(0\le\theta\le\kappa^{-1/2}\)
gives
\[
 \epsilon\le C e^{-c\kappa r^2}\qquad(\kappa\ge1).
\]
For \(r^2=A\log(\kappa)/\kappa\) any desired fixed power of
\(\kappa^{-1}\) in the mixed response follows by choosing \(A\)
large enough. This is not uniform at predictors far from both
centers; a quotient chart alone supplies no signed history
estimate there.

## Aligned antipodal fixture, for every growing thermal cap radius

In the original antipodal test \(C=I\), \(Q(u,v)=-\exp((u+v)e_3)\),
\(F=\chi_1\), the favorable branch \(V=-w\) has radial density
\(\sqrt{1-t^2}e^{\kappa t}\) on \(c\le t=w_0\le1\), \(c=\cos r\).
At zero sources the unfavorable branch weight relative to the
favorable branch is at most \(e^{-2\kappa c}\): this holds
pointwise for the unnormalized densities. Its effect on the
normalized mixed response is \(O((1+\kappa)^2e^{-2\kappa c})\)
by the same bounded-moment comparison, with scores still in
the actual \(V\) coordinate.

On the favorable branch put \(Y=\kappa(1-t)\),
\(B=\kappa(1-c)\). Its density is proportional to
\(y^{1/2}e^{-y}\sqrt{1-y/(2\kappa)}1_{[0,B]}(y)\).
As \(r\to0\) and \(\kappa r^2\to\infty\), it converges in all
fixed polynomial moments to the gamma law of shape \(3/2\) and
rate one by dominated convergence. Here both first responses
are zero by angular invariance, the bare mixed score is
\(-\kappa t\), and the normalized mixed response is
\[
 -\kappa\operatorname{Cov}(4t^2-1,t)
   -{4\kappa^2\over3}\operatorname{Var}(1-t^2).
\]
The first term tends to zero. The second tends to
\(-4\cdot4\operatorname{Var}(Y)/3=-8\), which is the full heat
limit. Thus allowing both signs repairs the exact order-one
\(+8/3\) mismatch, including for radii growing thermally too slowly
to use the crude general derivative error bound above.

## Exact retained finite-spin coefficients

For applications requiring exact original coefficients rather than
an exponentially small conditional error, expand and fuse all
coincident link insertions before correcting. On the sign branch
let \(B_{j,\sigma}=\mathbb E_{\sigma}D_j(w)\), where the conditional
expectation is with the normalized branch heat. As before,
\(\|B_{j,\sigma}-I\|\le2jr\); it is invertible for \(2jr<1\),
including half-integer spins. If the full mean is \(a_jD_j(Q)\),
replace its matrix coefficient on branch \(\sigma\) by the
corresponding coefficient of
\[
 D_j(V)\,B_{j,\sigma}^{-1}D_j(\sigma C)^{-1}a_jD_j(Q).
\]
Its mean equals the original on **each** branch, before taking
the analytic branch weights. All derivatives of the conditional
kernel, moving branch weights and insertion then preserve the
same full coefficient. This is a conditioned finite-spin
coefficient identity independent of the original signed fine
weights, not a multiplicative replacement for arbitrary terminal
observables. No same-history prevalence of aligned predictors,
physical stress bound or new rubric credit is established.

## Smooth adaptive hybrid with a uniform conditional error

A smooth switch avoids imposing the expensive quotient chart on rough
predictors. Put \(t=\langle Q,C\rangle\) and \(u=1-t^2\), and take a
fixed smooth \(0\le\chi\le1\) equal to one near zero and zero for
arguments at least \(1/16\). Set \(\eta(Q)=\chi(u/r^2)\) and use the
normalized probability
\[
 \mu_{\rm ad}(Q)=\eta(Q)\mu_{\cal D}(Q)+(1-\eta(Q))\mu_{\rm all}(Q).
\]
It is supported on the quotient chart when \(\eta=1\), and uses
the exact original heat when \(\eta=0\). On the support of \(\eta\)
or its derivatives, \(\sin\min(d(Q,C),d(Q,-C))\le r/4\), hence
the nearest center has distance at most \(r/2\). Here
\(|\partial_i t|\le\sqrt u\|\partial_iQ\|\) by tangency to the
unit sphere. Thus \(|\eta_i|=O(r^{-1})\) and
\(|\eta_{12}|=O(r^{-2})\) for bounded first and mixed predictor
derivatives. Since the expectation difference from the full law
is exactly \(\eta(\mathbb E_{\cal D}F-\mathbb E_{\rm all}F)\),
the product rule gives a uniform conditional mixed error bound
\[
 C(1+\kappa+r^{-1})^2e^{-c\kappa r^2}
\]
for bounded smooth marks and predictor derivatives. This includes
the derivative of the switch. Alternatively applying the fused
correction on the paired-cap component and keeping full marks
on the fallback component makes the conditional fused response
exact, even across the switch.

This construction gives no localization claim on the fallback
component. Also, a small absolute error conditional on frozen
links is not automatically small after signed normalization by the
physical fine partition; that would need a signed remainder estimate.

It is necessary to allow such a fallback if seeking raw fixed-center
cap comparison uniform over every predictor. For example, at \(C=I\)
take an imaginary unit quaternion \(Q\), so \(\chi_1(Q)=-1\).
Throughout the paired cap \(\chi_1(V)\ge3-4r^2\), while the
original heat mean tends to \(-1\). Neither center branch can
repair this rough-predictor value mismatch without a corrected mark
or a genuine relocation of the chart.
