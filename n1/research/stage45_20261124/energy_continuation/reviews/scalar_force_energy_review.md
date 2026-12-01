# Independent AI review of the actual scalar force and intermediate energy

24 November 2026, Pacific date. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, separate agent curved_step.
Parent: Issue 72; Wilson–Majorana.
Canonical input: 8316bf4e302d1e3c734f433907e174c983628666,
tree 14cf174860b37f6849d2dcc1cd18ddabf35d5ee9.

This is an independent AI calculation and scope review. It is not
external human refereeing or formal verification.

## Reviewed texts and decision

The exact reviewed Git blobs are:

| File | Git blob |
|---|---|
| [actual_scalar_force_and_energy.md](../scalar/actual_scalar_force_and_energy.md) | b95aafeb6cfc017c9dcc8e0485769062a7fb9c4a |
| [actual_second_step_force.md](../scalar/actual_second_step_force.md) | b94b5bbe98f92929a4bdc72cbc2e1ab49f392d5a |
| [verify_actual_second_step_force.py](../scalar/verify_actual_second_step_force.py) | 9bff082e9f6b84a7564a6aeb24332c5606af15aa |
| [actual_second_step_force_certificate.json](../scalar/actual_second_step_force_certificate.json) | 4ca457171b390bcdfd83b9ad4912dafc3f36d56f |

**Decision: approve the bounded statements at their stated scope.**
The proof gives an actual one-step scalar value and force estimate in
an all-link coordinate tube about a flat field; a complete small
linear primitive at the moving radius; an intermediate coordinate
energy envelope; and an exact nonzero second-step force/mean
coefficient. It does not give the full exponential bound for the
generated centered atoms within that note alone. The subsequent
[independent pair-reserve review](pair_reserve_centered_exponential_review.md)
now approves its complete centered exponential on the same flat
intermediate tube. The updated opening and Section 8 were checked
on 25 November 2026 UTC; the earlier scalar computations and exact
force certificate are unchanged. A full curved-background output
theorem, physically normalized rough joining and C15 closure remain open.

## 1. Flat holonomy and the full Hessian cancellation

I independently read
[positive_compact_reference.md](../../../stage40_20261124/reference/positive_compact_reference.md),
Section 3. At every flat background, all original curvatures vanish.
A differentiated connecting transport therefore has no quadratic
contribution. The two complete square-root convolutions compose,
including all winding words. Their multiplier is exactly
\[
 \frac{\alpha}{722}
   +\left(\sqrt{K_{j,\mu\nu}-\alpha/722}\right)^2
       =K_{j,\mu\nu}.
 \tag{1}
\]
Consequently the incoming positive reference has the complete
repeated free Hessian, at arbitrary allowed flat holonomy. The
zero-width averaged-kernel Hessian is the actual full block
quadratic. Its fine Schur complement gives the same outgoing
Hessian. The scalar difference in the reviewed note therefore has
zero value, first derivative and second derivative in the same
complete original link-coordinate chart.

Subtracting those three Taylor degrees separately from each
absolutely summable supported atom is a valid exact reorganization:
their total subtracted polynomial is zero. It preserves every atom's
declared support and cannot increase the absolute coefficient sum.
It is not a physical restriction or an assertion that unrelated
atoms have individually matching Hessians.

This proof concerns the stated coordinate tube about a flat field.
It does not establish a volume-uniform conversion of a small
plaquette condition to that tube. The note states this limitation
explicitly.

## 2. Complete stationary budget and exact finite-width correction

The stationary value bound \(2\mathcal M_S\) is the actual marked
composition estimate of the all-depth reference-budget theorem.
The fine-to-coarse factor 81 gives
\[
 81(2\mathcal M_S)+\mathcal M_S=163\mathcal M_S.
 \tag{2}
\]
The factor in (2) is for the complete scalar difference, including
its constant term before the flat-degree cancellation.

I checked the normalization comparison against
[exact_normalization.md](../../../stage35_followup_20261124/kernel_normalization/exact_normalization.md),
equations (12), (14). The divided finite-width kernel difference
retains
\[
 -\frac32\log a+
 \log[1+\varepsilon(4a/g^2)]-\log[1+\varepsilon(4/g^2)].
 \tag{3}
\]
At \(x=120s_0\), its complete coefficient constant is
\[
 \frac92+\frac{34g^2}{4}
 \le\frac{161}{32}<6\qquad(0<g\le1/4).
 \tag{4}
\]
The exact numerical bound used after composition is
\[
 \frac{162\cdot324\cdot6\cdot2}{128^2}
       =\frac{19683}{512}<40.
 \tag{5}
\]
No finite-width quadratic term was identified with the classical
Hessian or removed.

The interpolation argument is valid: the two complete scalar
actions share the uniform staircase force and admissible positive
Hessian/action bounds. Their convex interpolation has the same
stationary contraction. The derivative of its stationary value
contains only its explicit kernel difference, because the complete
fine derivative vanishes. This justifies the stationary-value
comparison uniformly on the selected common chart; it does not
assume equality of the two means.

## 3. Mean substitution, remote roots and the linear primitive

The two-slot exponential/logarithm composition stays strictly
inside the original radius. In particular
\[
 2[-\log(1-4\tau)]\le9\tau
 \quad\text{for }\tau\le1/48.
 \tag{6}
\]
The minimum total degrees three and two survive this coordinate
change. Full rooted mean composition counts roots both in the
original atom and in a substituted mean coefficient. The elementary
degree inequalities used by the proof are
\[
 n2^{-(n-3)}\le3\quad(n\ge3),\qquad
 n2^{-(n-2)}\le2\quad(n\ge2).
 \tag{7}
\]
They give the stated scalar-value constants \(652=4\cdot163\)
and \(120=3\cdot40\). For the right fine degree-one coefficient,
the remaining mean degrees are at least two and one, respectively.
Its root placements give
\[
 \lambda_{\rm root}
 \le \frac{489\mathcal M_S r^2}{\tau^3}
                          +\frac{80g^2r}{\tau^2}.
 \tag{8}
\]
The coefficients in (8) are for the undivided scalar force; the
linear exponential in the physical exponent has the additional
division by \(g^2\).

The exponential proof correctly groups each original link once,
while all remote background supports stay attached. If
\(x=|v_e|^2/g^2\), its separate ordered-list estimate follows from
\[
 \frac{x^{k/2}}{k!}
 \le\kappa^{-k/2}e^{\sqrt{\kappa x}}
 \le\kappa^{-k/2}e^{\kappa x+1/4}.
 \tag{9}
\]
Each coefficient therefore carries its actual factor
\(\lambda_e/(g\sqrt\kappa)\); none of the odd degrees is erased.
The marked-root geometric derivative gives the denominator squared
in the reviewed equation (17).
The three-dimensional link footprint gives trace \(6\kappa\)
for \(2\kappa I\), and its simultaneous precision cost is
\(2p\kappa\le\delta_0/256\). These counts are independent of
the number of remote coarse arguments.

At \(r=r_cg^{3/4}\), the resulting charged linear activity has
the powers \(g^{1/2}\) and \(g^{7/4}\), exactly as stated.
The completed-square constant is a separate bound and is not used
as a substitute for this coefficientwise activity estimate.

## 4. Intermediate energy and the original exponential-moment gap

The remaining terms have at least two fine factors. Reserving
two of them and using their arithmetic-mean square bound produces
an exact coefficient-energy majorant on the fixed coordinate tube.
The additional mean-root count is paid from the same reserved
radius. The constants
\[
 \frac{163\mathcal M_S(2r+r_{\rm fixed})}{\tau^3}
                              +\frac{60g^2}{\tau^2}
 \tag{10}
\]
are sufficient. The bounds in the reviewed equation (22) put the
first summand at most \(\kappa/2\) and the second at most
\(\kappa/2\).

This ordinary complete rooted budget does not prove
\[
 \sup_x\sum_{i:x\in Y_i}
       e^{2a|Y_i|}\sqrt{M_i}(D_i+1)<\infty.
 \tag{11}
\]
In particular, an absolutely summable family need not remain
summable after coefficientwise square roots. The positive-reference
weak-energy theorem requires precisely such an atom moment, or a
different proved reserve assignment. The original version of this
review stopped at that gap. The subsequent
[pair-reserve theorem](../scalar/pair_reserve_centered_exponential.md)
provides the second alternative using the first two original fine
factors of each monomial, one fixed summable reserve per pair, and
the ordinary complete rooted budget (10). Its separate independent
review approves the complete centered exponential without asserting
(11). This supersedes only the former exponential-assembly gap; it
does not extend the stated flat intermediate domain.

## 5. Exact physical cubic force and displacement

I reran the independently eliminated 18-coordinate first-step
quartic calculation and the simultaneous 24-coordinate linear/cubic
history solve. The full six-variable compensation force is
\[
 \frac{(6636088642,-1007417916,6636088642,
          -6636088642,1007417916,-6636088642)}
             {4679787297325}.
 \tag{12}
\]
The reference-minus-physical cubic mean is
\[
 \frac{(-246035400236,-14529751976,-246035400236,
          246035400236,14529751976,246035400236)}
             {4000991621777307}.
 \tag{13}
\]
The sign in (13) is correct: the scalar compensation is reference
minus physical action, and the mean difference is minus the inverse
common Hessian times its force. The outgoing kernel quartic is
common and cancels in that difference.

The certificate also verifies the entire six-by-six compensation
Hessian, all positive leading principal minors of the free Hessian,
and its exact homogeneity identity with three times (12).
The force is normalized per terminal transverse site. The factor
27 relating it to an individual incoming-link force is stated,
so no coherent profile derivative is mislabeled as a single-link
derivative.

The positive quantity
\[
 \frac{3250787917616428637008}
       {18723789768297192138546803775}
       =\frac12(\text{force})^T H^{-1}(\text{force})
 \tag{14}
\]
is the quadratic displacement cost. It is one controlled sixth-degree
quantity, not a formula for the entire physical sixth-order scalar
action. The note makes no such full-action identification.

The imported physical axial identification is pinned to PR 71,
head ff9f764c10e2c1f52717f777ba68581081936e0e. Its independent
full-coordinate and nonlinear results retain the longitudinal
holonomy. The six-entry algebra is therefore a test of a coefficient
of the original scalar functional. It is not a replacement for
the original four-dimensional gauge field space.

I also checked the explicit canonical-reference stationarity paragraph
before Section 2 of the final reviewed text. At a Cartan field a
non-Cartan variation has zero trace; a Cartan connecting-transport
variation commutes with the curvature. The remaining non-profile
link force is the transverse difference of a slice-constant
curvature derivative and vanishes. The full kernel connector
cancellation and longitudinal polar matching are unchanged.
Together with the complete positive flat Hessian, this identifies
the canonical stationary branch used in (13).

## Verification and retained gaps

Command actually executed by this reviewer:

    python3 -I -B n1/research/stage45_20261124/energy_continuation/scalar/verify_actual_second_step_force.py

It passed under SymPy 1.14.0. The reproduced certificate has the
Git blob recorded above. I additionally checked the rational
constants (4)–(5), the radius inequality, marked-degree counts,
and the analytic source proofs cited in Sections 1–4.

No scientific point is awarded. The alternative complete centered
exponential assembly is now supplied by the separately reviewed
pair-reserve theorem on the stated flat intermediate tube.
Still required are its intrinsic curved-background extension;
full compact rough joining with the physically normalized source
hierarchy; and the actual interacting mass trajectory. The complete scalar reference,
Gaussian determinants, fine Pfaffian, all 68 extraction channels,
and all source-dependent coefficients remain in the exact density.
