# Independent review of the complete regulated Ward functional

**Decision after correction: E06 is complete for `native_original` and
`native_corners`, separately, at its unchanged one-point scope.** The result is
an exact identity on the stated smooth, finite physical source algebra at fixed
cutoff, with the entire defect retained. It does not establish that the defect
vanishes, that a supercurrent is conserved, or that a continuum theory exists.

Reviewed against E06 in `stage25-work/n1/milestones/ledger.json`, the corrected
`regulated_ward_functional.md`, both replay scripts, and the actual source
formulas in the main snapshot `a0807675f124c27be485c4fbb7f84976ba4956c5`.

## 1. A substantive normalization error was caught and corrected

The initial draft copied the two minus signs of an **even** supersymmetry
variation with an anticommuting parameter into an **odd** derivation with a
commuting parameter. That version did not meet E06's first acceptance condition.

With the odd parameter on the left, the corrected convention is

\[
Q_\xi A_\mu=+g\lambda^TC\gamma_\mu\xi,
\qquad Q_\xi\lambda=-g^{-1}\gamma(F)\xi.
\]

Indeed, moving the odd parameter past the gluino reverses the sign in the gauge
variation. For the actual canonical action normalization, the corrected mixed
variations are

\[
Q_\xi\frac{\|F\|_2^2}{2g^2}
=-g^{-1}\int(\nabla^\mu F_{\mu\nu})\lambda^TC\gamma^\nu\xi,
\]

\[
\left.Q_\xi\frac12\int\lambda^TC\not D\lambda\right|_{F\lambda}
=+g^{-1}\int(\nabla^\mu F_{\mu\nu})\lambda^TC\gamma^\nu\xi.
\]

These cancel. The identities used are
\(\gamma(F)^TC=-C\gamma(F)\),
\((C\gamma^\nu)^T=C\gamma^\nu\), periodic integration by parts, and Bianchi.
With the original draft's gauge sign they add. The preexisting algebraic square
in `supercurrent_channels.md` Section 7 at the assessed main snapshot is therefore
not a substitute for this normalization check. Its matching parity erratum is
being included in the publication tree; the new proof uses the directly checked
convention above.

The corrected proof changes the continuum variation, the actual link tangent,
the physical-spacing conversion, and the uncollared comparison consistently.
Its new continuum replay checks all 40 independent potential second-derivative
jets, all spinor matrix entries, all 256 four-spinor Fierz tensor entries, and all
880 cubic coefficients from the complete
twelve-coordinate adjoint Majorana field and four parameter coordinates. I ran
it independently: all pass, and the incorrect relative sign gives an explicit
nonzero residual. This resolves the blocker.

The factors of coupling and spacing also agree: the common-action-normalized
gluino is \(g\lambda\), while
\(\lambda_{\rm cell}=a^{3/2}\lambda_{\rm phys}\) and
\(\xi_{\rm cell}=a^{-1/2}\xi_{\rm phys}\). The gauge tangent has the required
factor \(ag\); the fermion shift has the required physical normalization.

## 2. Complete source algebra and the Ward signs

Equation (1) agrees with `gluino_source_mass_endpoint.md` Section 1 and
`fermion_refinement.md` Section 3. Both the conditional mean
\(2G_mB^\dagger\chi\) and the conditional covariance \(G_mC^{-1}\) are needed.
After the site integral their sum gives the full physical covariance. The
arbitrary-row bordered Pfaffian fixes the orientation and the zero-mode
extension. In particular, equation (13) retains the tangent–source contractions
that a conditional-mean replacement would omit.

The smooth source domain is explicit: a finite ordered polynomial in smooth
complex-linear physical rows, with differentiable gauge coefficients and
bounded row norms and first link derivatives on the fixed-cutoff closure inside
the reconstruction domain. Arbitrary finite degree and overlapping smooth tests
are allowed. No uniform bound in degree or cutoff, and no unsmeared composite
operator theorem, is being claimed.

Starting with the Haar derivative of the **unnormalized** insertion
\(\mathcal I_{m,U}(v\mathcal O)\), the signs in equation (17) are correct:

| Contribution | Sign in the defect |
|---|---|
| Gauge action derivative | \(+XS_g/g^2\) |
| Gapped fine weight derivative | \(-X\log\mathcal W(L+m)\) |
| Site quadratic action derivative | \(+\chi^TC(XD_m)\chi/2\) |
| Complete odd coefficient divergence | \(-\operatorname{Wick}_m[(X^\nabla v)\mathcal O]\) |
| Conditional mean/covariance transport | \(-\operatorname{Wick}'_m[v\mathcal O]\) |
| Fermion translation | The left insertion in equation (14), with a plus sign |

In equation (14), contraction of its left action insertion with the specified
physical row is exactly that row applied to the fermion shift. Passing the
preceding odd fields gives \((-1)^{r-1}\). The positive-mass term in equation
(15) is necessary. The sign of the two-source term in equation (3), and
\(Q_\xi[\eta_r(F_r\lambda)]=-\eta_rQ_\xi(F_r\lambda)\), agree with left
external sources.

Equation (20) has the correct subtraction sign: differentiating the short-time
integrand gives
\(-t\operatorname{Tr}(e^{-tK_m}XK_m)-Xa_4\), multiplied by \(-1/4\).
The long-time derivative has sign \(+1/4\). Massive terms involving only
\(a_0\) have zero link derivative. The combined subtracted short-time integrand
must remain intact, as written. The logarithm divides only by the strictly
positive **gapped** weight, never by a physical vacuum Pfaffian.

## 3. Bundle, averaging, measure, and admissibility terms

The corrected text fixes the existing polar bundle isometry of
`supercurrent_link_variation.md` Section 1. This is the identification for which
the cited reconstruction comparison is established. Frame covariance is a
coordinate check for this fixed identification, not an assumption that arbitrary
horizontal connections give the same variation.

The source-row derivative, both averaging-map derivatives, both covariance
fiber terms, and the derivative of every radial parallel transport are retained
in equations (8)–(13). A trace-zero frame connection does not remove the odd
coefficient divergence: the derivative acting on its fermion-dependent
coefficient remains. The proof explicitly keeps it.

Left Haar derivatives have zero divergence. The collar vanishes before every
admissibility boundary reachable by the varied link, so zero extension gives
equation (16) without an omitted boundary integral. Its derivative and the
uncollared comparison are displayed in equations (18)–(19), not set to zero.
Dirac zeros introduce no internal boundary because the differentiated source is
the gapped finite polynomial. No gauge fixing, unconstructed continuum Berezin
Jacobian, or normalized conditional physical measure is assumed.

## 4. Positive mass, kernel strata, and route applicability

`supercurrent_link_variation.md` Section 1 supplies the fixed-cutoff integrable
first heat derivative and bounded gapped inverse derivatives. The arbitrary
source border in `gluino_source_mass_endpoint.md` Sections 1–2 makes the extension
to every prescribed finite list a finite complementary-minor calculation.
Thus the source coefficients and their derivatives remain bounded as the mass
goes to zero. The extra explicit mass factor in equation (15) tends to zero
after the full unnormalized coefficient is formed. The source-free global
denominator has a positive limit. No estimate for the inverse physical Dirac
operator is needed for this fixed-cutoff passage.

Higher saturated coefficients can survive where the vacuum coefficient
vanishes; their derivatives can involve further complementary minors. The
formula includes them. It does not replace them by an expectation of the
physical inverse under the source-free probability.

The four-corner action has the same pointwise physical source functional and
admissibility domain, and its own differentiable action and positive partition
function; see `plaquette_rotations.md` Section 2. Repeating the Haar calculation
with that action proves its identity separately. No symmetry or normalized
expectation is transferred between the two native measures. There is no Wilson
route result here.

## 5. Executed checks and exact completion scope

I reran `verify_regulated_ward.py`: 80 full-source factorizations, 80 conditional
derivative checks, 320 fermion-translation checks, and 5 frame checks pass. The
examples include a nonzero four-source coefficient at zero vacuum Pfaffian, a
nonzero derivative of a vanishing two-source coefficient, and explicit failures
when the conditional covariance or positive mass term is omitted. I separately
ran the corrected continuum-sign replay described above. These are algebraic
checks; the analytic justification is the cited gap, heat, and source-minor
argument.

The three unchanged E06 acceptance conditions are met after correction: an
explicit supersymmetry-normalized odd change/equivalent exact source identity;
all required regulated terms for arbitrary finite smooth physical insertions;
and one explicit full defect functional. Credit is one point in each native
route, counted separately. E07, E08, continuum reconstruction, contact algebra,
and supercharges remain open. In particular this review supplies no estimate
that the complete defect or its collar/reconstruction terms vanish along the
physical sequence.
