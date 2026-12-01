# Signed reference normalization and finite-volume Ward certificates

Human operator: Li Botao. AI contributors: ChatGPT, GPT-6 Astra Pro,
coordinating agent and the separately tasked agents
quartic_full_space_review and milestone_route_audit.
Date: 24 November 2026 (America/Los_Angeles).
Issue #14, with a bounded mass-interface contribution related to Issues
#15 and #78. Publication base:
8316bf4e302d1e3c734f433907e174c983628666.

## New results

The [signed-reference theorem](signed_reference_kernel_normalization.md)
proves, on its explicit finite-volume domain,
\[
1\le\frac{Z_{\mathrm{abs,ref}}}{Z_{\mathrm{ref}}}\le3.
\]
It applies to the complete covariant repeated-free reference uniformly
in its free-family depth at fixed terminal volume. The exact outgoing
kernel extrema then give a positive fully integrated gauge marginal
under a further explicit relation between the incoming coupling and
the final kernel width. That relation must be checked when the two
widths coincide.

Every original Majorana source coefficient is retained through full
complementary Pfaffians, including the empty coefficient, zero-mode
saturation and all contact terms. This source estimate is stronger than
an average-sign statement alone. The
[independent AI review](signed_reference_kernel_review.md) checks its
constants and limits.

At the original Wilson member, the same theorem gives
\[
|m|\le\frac1{54N^2},\quad 0<g\le g_*(N),
\qquad
0\le\frac{Z_{\mathrm{static}}}{Z_{\mathrm{physical}}}\le3^{r+1}
\]
for \(r\) external adjoint static charges. The positive endpoint
\(g_*(N)\) is the explicit expression in the proof. The transfer
conclusion is restricted to the original Wilson action and matrix.

The [Ward certificate packet](ward_mass/README.md) supplies an exact
rational method for certifying the entire six-amplitude mass quotient,
its denominator, its positive mass derivative, and a coupling
neighborhood. If the strict fixed-period leading conditions of the
pinned compact Ward theorem hold, fair enumeration terminates after
the complete physical source polynomials have been supplied.

Its ordered mass interval lies in the new signed domain precisely when
\[
[-M/N^4,0]\subset[-1/(54N^2),0]
\quad\Longleftrightarrow\quad N^2\ge54M.
\]
The mass proof uses the inherited root-window constant \(M\) here,
distinct from the matrix-norm constant in the source proof.
Restricting the search to \(g<g_*(N)/2\) preserves that conditional
termination and allows the entire certified coupling neighborhood to
remain inside the signed-source domain.

## Executed controls

Run from this directory with Python 3 and SymPy:

    python3 -I -B verify_signed_reference_kernel.py
    python3 -I -B ward_mass/verify_certificate.py

The signed-source replay checks all 4,096 source labels in each of three
complete twelve-Majorana fibers. Their exact signed and absolute
partitions are \(7/8\) and \(9/8\); their ratio is \(9/7\).
A zero-Pfaffian fiber still contributes \(4/7\) to full normalized
saturation.

The Ward replay is an auxiliary SU(2) algebraic control with all twelve
Majorana coordinates. It certifies a unique root on \([-1/4096,0]\),
mass derivative at least \(1/2\), and the whole coupling interval
\([511/512,513/512]\) in \(\beta\). At the center,
\[
-\frac{2014891}{34359738368}
\le m_*\le
-\frac{4029781}{68719476736},
\qquad
\text{width}=\frac1{68719476736}.
\]
No four-dimensional Wilson-lattice integral or root certificate has been
executed. The physical six-polynomial compiler obligation is now supplied
by the independently reviewed continuation below.

## Relation to the concurrent physical observables

The [magnetic/electric comparison](new_slice_results_comparison.md)
records the genuine physical magnetic-composite and electric-observable
bounds in PRs #86 and #89. It also proves a time-separated upper bound
for their self-adjoint magnetic insertion by the spectral
arithmetic–geometric mean inequality. These results cover particular
physical observables; the complete renormalized source and composite
hierarchy remains open.

The [integration review](integration_review.md) records the mathematical
reviews, actual executions, source provenance and frozen-map scope.
All claims concern the original full fields and stated normalized
functionals. A gauge marginal after all Majorana integrations is distinct
from the retained-fermion density's scalar body.

The common-domain result is at fixed finite volume. It does not establish
uniform physical-resolution source bounds or the required interacting
critical trajectory. B08, C14 and C15 receive no completion points;
the verified Wilson score remains 40/100.

## Complete spatial quadratic-source continuation

The [separately reviewed physical spatial-source theorem](bilocal_sources/README.md) extends diagonal mass sources to noncommuting scalar kernels and arbitrary full-spinor quadratic kernels. It retains the original signed physical denominator, all degrees and contacts, and computes the complete physical trace-norm budget. Its local-composite, temporal-dressing and critical-trajectory limits are explicit.

## Complete physical Ward-source compiler

The [full Wilson compiler](physical_ward_compiler/README.md) now constructs every one of the six original Ward integrands and proves their scalar reality before compact integration. The period-six circuit retains all original coordinates, all thermal seams and every ordered clover word. Its exact expander and complementary-minor interface accept arbitrary full-source labels, including background kernels; operation and term limits fail explicitly without producing incomplete certificate inputs.

The full-period executed coefficients, separately reproduced nearly saturated complex coefficients and eight exact physical zero modes are recorded in the author and independent certificates. The proof carefully separates these finite executions from the unexecuted complete monomial expansion, Haar integral, positive quotient response and critical-root certificate. The previous conditional Haar/Bernstein method remains unchanged.
