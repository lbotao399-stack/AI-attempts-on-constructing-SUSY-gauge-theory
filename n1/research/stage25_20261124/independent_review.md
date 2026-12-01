# Independent review of the five frozen construction targets

**24 November 2026.** This is an independent derivation and proof review
within the same research session. It is not external peer review,
machine-checked formalization, or an independent reconstruction of every
analytic theorem cited from main.

## 1. Fixed baseline and decision

The baseline is main at
`f554a6aee0f0eb2e94b859e9d5c4d917a316ff73`, with the prior research
contribution at `11cdc3207decc85fb4fb053057bf122dde6e9be2`.
`stage_targets.md` fixed the five targets before the new proofs and
this review were completed. The weights remain
`(10,10,25,20,20,15)`, and the starting credit remains
`(10,4,4,0,2,0)`.

**Decision: the five stated targets pass at their explicitly restricted
scope.** The resulting credit is

$$
(10,7,6,0,2,0),\qquad 10+7+6+0+2+0=25.
$$

These are declared research-program milestone points. They are not a
fraction of a known total proof length, a success probability, a time
estimate, or a statement that one regulator now possesses both routes'
results. Wilson and native contributions retain their separate labels.

| Frozen target | Reviewed conclusion | Credit |
|---|---|---:|
| Exact Wilson Majorana sources | All local source degrees, odd signs, coincident contacts, and volume-independent bounded-operator estimates; the physical gauge constraint is retained | +1 |
| A physical Wilson quantum system | Positive injective physical transfer, finite-volume selfadjoint Hamiltonian, retained temporal holonomy, and uniform quasilocal source images | +1 |
| A fixed-spacing spacetime limit with fermions | One common spatial subsequence for all integer-time words of the stated bounded physical algebra, with reflection positivity and a positive one-step contraction | +1 |
| The complete native gapped determinant | Existing heat normalization, all four low link degrees, full nonlinear averaging, and a uniform rooted derivative norm through order six | +1 |
| A source-inclusive native fine-integration output | Gaussian coefficient norms, rooted derivatives of source and coarse kernels, and every coarse zero mode retained | +1 |

No credit is added to the continuum or supercharge rows.

## 2. Wilson analytic and algebraic review

### Exact source map

The grading of the coherent outer product is essential. With all
Grassmann coefficients placed on the left, its one-mode coefficient
matrix has a **negative** lower-left entry. A commuting-scalar outer
product gives the wrong sign for an odd barred source. The final proof
uses the correct graded convention, and the resulting source map is
valid for both odd and even insertions.

The local source map is linear and preserves reflected adjoints. It is
not multiplicative for coincident insertions. The one-mode identity
between the mapped barred/unbarred product and the product of the
individual mapped fields has the stated identity-operator contact
term. The final proof retains this term by mapping a coincident source
polynomial as a whole.

`verify_source_signs.py` independently constructs a finite exterior
algebra and graded coherent outer products. It checks all 64 source
monomials on a one-mode three-slice antiperiodic chain and all 256 on a
two-mode two-slice chain with complex nondiagonal spatial matrix and
nonzero pairing. The direct Berezin coefficients equal the ordered
ordinary Fock traces in all 320 cases. This checks odd and contact
signs independently of the author's full-Majorana matrix assembly.

### Uniform source norm

The coefficient matrices of successive canonical-operator conjugations
compose in reverse order. Their complete product is a positive
Hermitian congruence. Both it and its inverse have norm bounded by

$$
16\max\left\{\frac{2\kappa}{1-6\kappa},
                 \frac{1+6\kappa}{2\kappa}\right\}.
$$

Conjugation by the positive Fock density is a positive selfadjoint
operator on the Hilbert--Schmidt operator space. Its invariant
canonical-operator span is reducing, so the stated positive square
root computes the half conjugation. The canonical anticommutation
relations then bound a linear fermion operator by the Euclidean norm
of its coefficient row. These steps establish the source norm without
an exponential Fock-dimension factor.

This argument applies at fixed `0<kappa<1/6`. It supplies no uniform
bound at the upper endpoint or after the field rescaling needed to
remove the lattice cutoff.

### Physical transfer and spacetime limit

The compact-gauge convolution has the stated positive character
eigenvalues and finite trace. With the ordinary Wilson weight and
strictly positive coupling, every character coefficient is positive;
the finite-volume multiplication factors are boundedly invertible.
The physical transfer is therefore positive, trace class, injective,
and nonzero. Its logarithm defines the stated finite-volume
selfadjoint Hamiltonian after subtracting the ground-state energy.

The residual temporal gauge holonomy must be integrated. Character
averaging on the invariant spectral subspaces gives exactly the
physical trace. Ordinary trace means antiperiodic temporal fermions;
periodic temporal fermions require the parity trace and have no
asserted positivity or nonvanishing. The normalized source estimate
uses Schatten Hölder on the same physical Hilbert space in both
numerator and denominator.

The companion spatial-locality proof has two necessary parts: an
exponential kernel bound and an approximation by finite-range
operators depending only on nearby actual gauge links. Both are
present. I checked the inverse perturbation estimates, the positive
square-root resolvent estimate, and the finite-polynomial
approximations. The latter part is what makes the source images
consistent across increasing volumes; a kernel bound at a single
background would not suffice.

The infinite-spacetime argument uses the norm completion of continuous
local spatial-link functions tensored with the full canonical fermion
algebra, followed by its gauge-invariant subalgebra. This is a
separable bounded algebra. Equal-weight finite-volume physical ground
states supply uniformly bounded integer-time words. A single diagonal
subsequence, norm continuity, and the uniform local approximations
give all their limiting correlations. Reflected quadratic forms and
their positive contractive one-step shift pass to this same limit.

This proves the third target on the algebra actually stated. It does
not prove local normality on a larger electric-observable algebra, a
kernel-free infinite-volume transfer, a strongly continuous
infinite-volume real-time evolution, uniqueness, clustering, or a
continuum theory. The final proof explicitly makes these distinctions.

## 3. Native determinant review

The physical admissibility domain remains fixed. The larger domain
provides room for reconstruction and analytic continuation; no global
gap on that larger domain is assumed. The nearby inverse and heat gaps
follow by bounded perturbation around each admissible real background.
The derivatives are commuting coordinates in the exponential link
chart, including repeated-link directions.

The complex family of squared operators is the analytic continuation
of the real adjoint product. It is not treated as a positive
selfadjoint operator at complex parameters. The relative form error
is `17/64`, giving the real-form bound `47/64`. On the indicated complex
time circle the lower bound is

$$
\frac34\frac{47}{64}-\frac14\frac{17}{64}
=\frac{31}{64}.
$$

This justifies the sectorial semigroup and complex-time smoothing
estimates used in the proof.

The short-time local comparison uses the differential heat parametrix
with bounded complex lower coefficients. The smoothing part has no
new divergent heat coefficient. Its relative trace estimate follows
from the localized smoothing trace norm and the Duhamel identity.
Only a fixed thickening of the changed original links contributes to
the local bound. The long-time comparison uses the perturbed gap and
local elliptic smoothing. These steps give a local bound proportional
to the number of changed links, rather than an extensive determinant
bound inserted as an assumption.

For separated links, the two off-diagonal Hilbert--Schmidt inverse
factors make the second response trace class and exponentially small.
Holomorphic Cauchy estimates in the remaining original-link
coordinates yield decay in the length of a tree joining the derivative
labels. The labeled-tree sum gives the rooted norm. I checked the
constants in these reductions and the exact `1/120` fifth-order
remainder and differentiated-remainder factors.

Thus the theorem controls the entire existing heat-renormalized
gapped factor, including every contribution to the first four link
degrees from the nonlinear averaging map. The finite coefficients
are quasilocal vertices; the result does not identify or close their
relevant and marginal evolution under gauge integration.

This review uses the pinned main reconstruction, uniform-gap, heat
prescription, and separated-response theorems as analytic inputs. It
checks their extension in this new module; it is not an independent
reproof of all those inputs. The finite matrix certificate does not
replace any of these analytic arguments.

## 4. Native source module review and corrections

The full fine covariance is bounded, without removal of a spinor,
color, or low-eigenvalue sector. The exterior-power determinant bound
and the square-of-Pfaffian identity give the factorial-free Gaussian
moment estimate, including the stronger square root of the Gram
determinant. Summation over even subsets gives the displayed
hyperbolic-cosine coefficient norm for a bounded weighted source norm.

The all-link derivative identity includes both endpoint averages and
every inverse factor. Labeling repeated derivative positions is
necessary for its combinatorics. Choosing one anchor in each nonempty
internal derivative block gives the stated path/tree estimate;
the remaining derivative labels are confined to fixed neighborhoods.
The assignment count and exponential support-enlargement cost are
valid upper bounds. This proves a rooted local norm for the complete
coarse and mixed source kernels through order six.

Independent review made three precision corrections before freezing:

1. Repeated derivatives are commuting chart derivatives, not ordered
   left-invariant Lie derivatives.
2. Summing over arbitrary additional source endpoints requires bounded
   multiplicity or weighted density per site. A fixed source endpoint
   has no such sum. Arbitrary source counts are instead controlled by
   the explicitly weighted global source norm.
3. The analytic chart uses the perturbative nearby gap, which may be
   taken as `2M`; it does not require a new gap theorem on the larger
   reconstruction domain.

The fine Gaussian completion leaves the full coarse quadratic form,
the mixed source term, and the fluctuation covariance. No inverse of
the coarse operator and no division by its Pfaffian appears.

`verify_native_sources.py` checks six complex Gram inequalities and a
dependent family; all 128 even subsets of an eight-source example;
all 28 nonlinear two-parameter coefficients through total degree six;
and all 64 coefficients of a complete Gaussian source polynomial
whose coarse kernel is identically zero. Its source-free coarse
integral is zero and its saturated two-source coefficient is exactly
`-6`. This independently verifies the completion signs and the
zero-mode interface. It is a finite algebraic example, not evidence
for a dynamical lower bound on a physical near-zero expectation.

## 5. What remains outside the credited result

The new native module integrates gapped fine fermions on controlled
backgrounds. It does not integrate the fluctuating gauge field or the
massless coarse fermions, and it does not close a joint scale
induction. In particular, the latest positive-mass sector comparison
from main and its near-zero chiral products remain separate inputs
and open problems. No lower bound on the unresolved near-zero
expectations has been obtained here.

The Wilson module proves a physical fixed-spacing theory on the
specified bounded algebra, but leaves the interacting critical-mass
trajectory and its chiral control unresolved. Its positivity is not
transferred to the native measure.

A nontrivial joint continuum hierarchy, its reconstructed physical
state, nonperturbative renormalized supersymmetry Ward identities and
contact terms, and operators implementing the complete supercharge
algebra are still missing. These are the reasons the corresponding
continuum and supercharge credits remain zero at this stage.
