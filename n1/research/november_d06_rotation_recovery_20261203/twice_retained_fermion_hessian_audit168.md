# R168 independent audit: twice-retained actual fermion Hessian

D06 Issue #300 / PR #303, original Wilson–Majorana. Reviewed exact
twice_retained_fermion_hessian168.md blob
f9cd5eea33e338ded8152cbad29358c09c5a7723. Analytic verdict: PASS on
the stated fixed certified open branch, in the large-beta regime
and for admitted real mass directions. Not a claim on adaptive
selection boundaries or on uncertified fibers.

**Mode and moments.** Factorization is valid because no pure first
factor or surviving face reads two second coordinates. The R167
uniform strict cap concavity yields at most one favorable-cap
maximum; positive inward derivative excludes its boundary, nonzero
polar derivative excludes the annulus, and positive Laplacian
excludes any antipodal-cap interior maximum. The maximum on the
closed complement is therefore on the favorable cap boundary.
Integrating the global Hessian bound along shortest geodesics
shows that the mode is uniformly separated from that boundary.
Within the cap geodesic concavity gives the quadratic drop, and
outside it the uniform boundary loss and bounded diameter give
the same lower quadratic bound with a smaller constant.
The matching upper drop near the stationary mode gives the
beta^(-3/2) normalization lower bound after factoring out the
maximum. This yields the claimed global second moment. The
vMF moment proof uses the Gaussian angular envelope and the
same normalization estimate; the cumulants of order at least
two can be written in the moments of c-1, and each partition
product costs kappa^(-k) for order k. Thus four differentiations
of log Z(beta r)-beta r really cost O(1) for r>=1. No
asymptotic expansion has to be differentiated.

**Derivative accounting.** Uniform inverse Hessian and local
coefficient jets give first and second mode derivatives of size
O(ell_e) and O(ell_e^2) along the held geodesic. Bounded stencil
incidence controls the aligned total velocity in l2 and the
acceleration in l1. Differentiating exact stationarity in held
data gives zero linear w-jet for both held derivatives, including
the mode-acceleration chain terms. The two held plus two fiber
derivatives only need up to order four of the uncomposed gauge
potential and order two of the mode. R165's first quotient
formula in a single held link only hits boundedly many first
factors, with O(beta) concentration derivatives multiplying
O(1/beta) radial mean differences. Together with the original
per-link force this really proves a uniform effective per-link
force, not a global gradient bound. It applies at every point of
the second sphere and provides a bounded one-coordinate tilt;
the actual marginal moment follows by conditioning on all the
other second coordinates. The actual joint gap is a distinct
input from the simultaneous selected-mask Bochner argument,
not inferred from the tilt or an extensive density comparison.

**Hessian and source.** The gap pays the aligned gauge first
score variance with no volume loss, and subtracting each
mode-value of the second score pays the expectation difference
against the same moments. For the fermion score, applying the
complete R165 Hessian to the tangent map and bounding the
block-diagonal Killing-field derivative using the one-link force
gives the l2 gradient bound. The exact two log normalizers then
give the claimed diagonal quadratic-form estimate; uniformity
over unit directions and symmetry give the full operator bound.
In purely mass directions the reference, gauge, and aligning
map really are mass independent, so differentiation gives the
true first mass derivative averaged under the true second
fiber. By the tower property this is the original score
conditioned on the fixed twice-retained variables. This does
not estimate covariance across retained exteriors, general
physical-source derivatives, signed transfer, or H3.

**Independent local replay.** Exact isolated Python, 81 aligned
stationarity fixtures and 625 normalized two-stage derivative
jets: pass (blob e452098296f2dfef824490ac616ae4ad5ae0ad32).
Lean 4.36/mathlib with -t0 -DwarningAsError=true: five algebra
lemmas pass (blob 67cc3c78bcec3ec5cba5b8a5e68843b33f21ff83),
only propext, Classical.choice and Quot.sound. The fixture and
Lean scopes are finite-algebra corroboration; the compact-sphere
analytic argument is independently reviewed, not formalized.

Signed: native Dot independent analytic audit, second_hessian_audit168.
