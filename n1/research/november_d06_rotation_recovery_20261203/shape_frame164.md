# R164: stable actual quartic shape coordinates and a paid subtraction from the source

D06 Issue #300, evidence PR #303, Renko6626, native ChatGPT GPT-6 Astra
root with distinct internal review. Original Wilson–Majorana only.
Exact head 092be37df94c2c3f7bfec78738516e8c7c595ac2, frozen acceptance
496b64b7c802cf87e13431a8b22630ea45a352a2. Read R154
mask_gap154.md 199289fca28db4431575d9f1cfdf02c29449ab5c §1–3, R162
shared_tree_masks162.md f94a4b86077f7fdfcfa5b3c94702811c4bdc9fa0,
R163 one_link_jets163.md a65631730c0fe801cf40fe9d367464f24b5775e3,
fiber_quartic163.md 8ebe0d793f209071d8e29fb9494772e25c84c126, and
fiber_quartic_source163.md e1a14e661b5f32ca91235dec05fc3f8d2f77a37d.
Use the actual smooth positive \(\mu_*\) from those notes. Its unmarked
heat already transfers to \(\mu_c\) at full physical time, not via
differentiation of the filter.

## 1. A uniformly conditioned Gram matrix on an extensive true fiber

Fix a strong exterior \(Y\) of a plaquette-separated mask \(S\).
The dense conditional is the genuine \(\mu_*(\cdot\mid Y)\) with
the full fermion interaction. Let \(W_e\) be exactly the R163
*conditionally centered* log-characteristic witness
\[
 W_e=\Re\left(e^{2iX_{e,1}}/\phi_e(2)
                  -4e^{iX_{e,1}}/\phi_e(1)+3\right),
\qquad X_e=\sqrt{\kappa_e}\log(U_e b_e^{-1}),\quad
 3\beta/8\le\kappa_e\le6\beta .
\]
The frame, staple \(b_e\), and both characteristic denominators are held
quantities (after taking the full conditional expectation). Choose
any held unit first tangent direction. Claim the real conditional
Gram matrix \(G_{ef}=\mathbb E[W_e W_f\mid Y]\) satisfies
\(cI\le G\le CI\), uniformly in \(|S|\), exterior and admissible parameters.

For the upper bound use the actual R154 conditional Poincaré inequality
of order \(1/\beta\). Each \(W_e\) depends on only its own active coordinate,
and its actual squared gradient mean is \(O(\kappa_e)\) by the R163
antipodal form estimate; density positive with bounded single-link tilt
relative to the vMF kernel. Therefore the conditional variance of
\(F_{\mathbf c}=\sum_e c_e W_e\) is at most \(C\sum_e|c_e|^2\). Work with real
\(c\) to prove the lower bound, then complexify the real Gram matrix.

For the lower bound fix a nonnegative smooth radial \(\chi\) equal to
one near the staple and supported at angular distance less than a fixed
\(r_0<\pi/2\). Define a smooth product tangent field by its single-link
components
\[
 Z_e=c_e\,\kappa_e^{-1}\chi(\theta_e)\nabla_e W_e,\qquad
 Z=(Z_e)_{e\in S}.
\]
The cutoff makes this smooth through the cut locus. Ordinary geodesic
coordinates on this fixed cap give \(\|\nabla W_e\|_\infty\le
C\sqrt{\kappa_e}\) and \(\|\nabla^2 W_e\|_\infty\le C\kappa_e\)
where the cutoff is supported. Hence \(|Z|^2\le
C\beta^{-1}\|c\|_2^2\) and \(\|\nabla Z\|_{\rm HS}^2\le C\|c\|_2^2\)
pointwise: all cross coordinate derivatives of this chosen vector field
vanish. The full conditional potential \(V_Y\) relative to product Haar
has \(\|\operatorname{Hess}V_Y\|_{\rm op}\le C\beta\), from the diagonal
vMF actions and the **full** \(O((1+\log\beta)^2)\) R134/R163 covariant
fermion Hessian. No convexity of this potential or gap for arbitrary
one-forms is assumed. Product Ricci has bounded operator norm.
For the weighted divergence \(\operatorname{div}_{\mu}Z=
\operatorname{div}Z-\nabla V_Y\cdot Z\), integration by parts and
commuting covariant derivatives on the compact product give
\[
 \int(\operatorname{div}_{\mu}Z)^2d\mu
 =\int\big[\operatorname{tr}((\nabla Z)^2)
          +(\operatorname{Ric}+\operatorname{Hess}V_Y)(Z,Z)\big]d\mu
 \le C\|c\|_2^2 .
\]
Here the trace is \(\sum_{i,j}\nabla_i Z^j\nabla_j Z^i\), bounded
above by the squared Hilbert–Schmidt norm. The identity applies to
this vector field, not just to gradients of an arbitrary global trial.

On a fixed rescaled box near \(X_1=\pi/2\), the limiting witness as a
function of \(x_1\) is \(e^2\cos(2x_1)-4 e^{1/2}\cos(x_1)+3\).
Its derivative at \(\pi/2\) is \(4e^{1/2}>0\). The R163 uniform
characteristic expansion gives the same nonzero derivative after
a small perturbation of the held coefficients \(1/\phi_e(t)\).
The scaled coordinate metric on the box converges uniformly to its
Euclidean value. The actual mass of the box is uniformly positive:
conditionally on any other edits the vMF law has a uniform positive
mass on this box at large \(\beta\), and the one-link determinant
oscillation is bounded, so the same holds for its full marginal.
Consequently \(\mathbb E[\chi\kappa_e^{-1}|\nabla_e W_e|^2\mid Y]\ge c_0\)
uniformly, and
\[
 c_0\|c\|_2^2
 \le\int\langle\nabla F_{\mathbf c},Z\rangle d\mu
 =-\int F_{\mathbf c}\,\operatorname{div}_{\mu}Z\,d\mu
 \le C\|F_{\mathbf c}\|_2\|c\|_2 .
\]
This uses the previously verified Sobolev extension of \(W_e\);
equivalently \(Z_e\) already vanishes near its only chart singularity.
It proves the lower bound. This is an actual stable extensive
shape subspace, not a Gaussian approximation.

## 2. A volume-independent, energy-paid correction; no source invoice for the complement

Take held coefficients \(c_e(Y)\), and set the correction to zero on
nonstrong exteriors (including its coefficients). For a fixed mask/chart
write \(D_\gamma=\sum_{e\in S_\gamma}c_e(Y) W_e\).
Then \(P_\gamma D_\gamma=0\) exactly, and conditional norm square is
bounded by \(C\|c(Y)\|_2^2\). Average charts with exactly the R162 geometry;
the original true dense heat-bath form under \(\mu_*\) dominates the
averaged trimmed form by the same tower argument. Consequently
\[
 |\langle\bar D,u\rangle|
 \le C\big(\mathbb E_\gamma \mathbb E_{\mu_*}\|c_\gamma(Y)\|_2^2\big)^{1/2}
       \sqrt{\mathcal E_{\rm dense,*}(u)},\qquad
 \bar D=\mathbb E_\gamma D_\gamma. \tag{1}
\]
There is no bad-exterior term in (1) because the correction is set to
zero there. This does **not** replace the true dense heat operator by
one conditioned globally on a strong event.

In particular let \(q_p\) be the actual centered normalized mass mode.
For each strong fiber take its conditional least-squares projection onto
the span of these \(W_e\). Its measurable coefficients are \(G^{-1}b\)
(up to the pairing convention), with \(b_e=\mathbb E[W_e q_p\mid Y]\).
The Gram lower bound and projection contraction imply
\[
 \mathbb E_{Y}\|c(Y)\|_2^2
 \le C\mathbb E_Y\|q_p-P_\gamma q_p\|_{2|Y}^2
 \le C\|q_p\|_2^2 .
\]
A dominated bound follows even if one keeps only an arbitrary held
subcollection of links. Where useful the R163 actual mass-tangent bound
controls the individual \(b_e\) for a single-site \(q_x\);
it is not necessary to sum inverse-log bounds over \(x\) here.

Thus for this particular canonical subtraction and all original slow
unit tests, (1) costs \(C\|q_p\|_2\sqrt{\delta}\) at \(\delta=a^{4/3}\).
Both the quadratic self term and its cross term must be priced:
\(\|\Pi_\delta \bar D\|^2\) costs \(O(a^{14/15}\operatorname{poly}\beta)\),
while pairing it with \(\Pi_\delta q_p\) costs
\(O(a^{4/15}\operatorname{poly}\beta)\) after \(a^{-2}K^8\).
Alternatively (1) directly gives
\(\|e^{-t A_*/2}\bar D\|\le C t^{-1/2}\|q_p\|_2\), using
\(\sup_{\lambda\ge0}\sqrt{\lambda}e^{-t\lambda/2}\le C/\sqrt t\);
the full unmarked heat pairing cross term pays
\(O(a^{17/60}\operatorname{poly}\beta)\) at the R157 time.
A held tangent axis in based tree gauge is not necessarily invariant under
the residual simultaneous root conjugation. The form pairing is valid
for physical invariant tests in the based-invariant ambient Hilbert
space. If the corrected source itself must lie in the physical subspace,
average it over residual root conjugation. That is an orthogonal
contraction commuting with the genuine mask projections and heat, so
the same energy price and all physical pairings are preserved.
No assumption about joint stationarity with the comparator is used here.

This isolates one **actual measured** extensive non-Gaussian shape
component and licenses removing it in a source comparison, under the
stated source projection/held-coefficient hypothesis. It does not show
that this family spans the real Wilson–Maxwell discrepancy (4), that the
remaining source is a flat quadratic, or that a stationary/transient
joining preserves it. There is no full first-band result, no change of
D06 acceptance, and no claim about close whole-fiber distributions.

