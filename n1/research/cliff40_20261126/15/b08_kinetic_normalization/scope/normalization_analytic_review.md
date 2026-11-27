# Independent analytic review of complete kinetic coefficient normalization

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_strategy`.
Input: `2ff35ee69e7c133c65a9efdfd465145e667ff2aa`, PR166,
Issue149, task `cliff40-15`.

**Decision: accept the complete coefficient-positivity theorem, the exact
original-normalization identities and the explicitly auxiliary
counterexample at their stated scope. They do not establish the required
uniform normalization on the actual tuned domain.**

This is internal AI analytic review, not external human refereeing or
formal proof certification. The reviewer authored neither the theorem nor
its twelve-coordinate fixture. The proof attributes the bivariate proposal
and fixture contribution to `/root`, and its derivation to
`/root/normalization_research`. Those contributions are separate from this
review. The exact proof, verifier, certificate and source-registry hashes
are recorded in `normalization_analytic_review_snapshot.json`.

## 1. Full mixed coefficient positivity

The polynomial retains the entire original Wilson matrix and adds the
same full kinetic correction and compatible source Gram as the input
theorem. Its Hermitian part is exactly the sum displayed in equation (3).
Both matrix functions there are positive semidefinite. Thus the two proof
regularizations make the real part strictly positive on the product of
closed right half-planes. The resulting complete charge-skew matrix is
invertible there, so its Pfaffian has no zero there.

Reality and positive orientation are justified at real nonnegative
parameters by the charge and chirality relations, followed by a continuous
deformation in the strictly accretive compatible cone to the identity.
This proves real coefficients of the whole regularized bivariate
polynomial. It is stronger than positivity on a real axis alone.

The extra positive multiple of the kinetic marker fixes its full degree
at \(6N^4\), with a nonzero leading coefficient independent of the source
marker. For any fixed complex source marker in the right half-plane, all
roots in the kinetic marker lie strictly to the left. The logarithmic
derivative in equation (5) has positive real part on the closed right
half-plane; consequently every successive derivative retains zero
exclusion there, through the final constant derivative.

At a fixed positive real value of the kinetic marker, each such derivative
is a real polynomial in the source marker, positive on the nonnegative
real axis and without a root in its closed right half-plane. The real
linear and conjugate quadratic factors written in equation (4) therefore
prove that all its source coefficients are nonnegative. Taking the
kinetic marker to zero extracts every mixed coefficient. Removing the two
regularizations is legitimate coefficientwise because all Pfaffians have
fixed finite degree and depend polynomially on their matrix entries.

This verifies the bivariate conclusion, including singular original
matrices and noncommuting source Grams. No background Dirac inverse is
used in this proof. The finite source family and every kernel-saturated
coefficient remain.

## 2. Original physical normalization

At theta zero, compactness and the positive gauge weight allow integration
of every coefficient. Evaluating the kinetic marker at minus one gives
the original signed vacuum; evaluating it at plus one gives the complete
kinetic majorant. The even-minus-odd and even-plus-odd formulas therefore
follow exactly, with the original physical partition unchanged.

The cost-four condition is precisely the stated inequality between the
odd and even coefficient sums: subtracting the numerator from four times
the denominator gives three times the even sum minus five times the odd
sum. Positive original thermal normalization ensures that division uses
a positive difference. At nonnegative mass the kinetic correction
vanishes, so the cost is exactly one.

Equation (9) retains every nonnegative source coefficient and still
divides by the original signed vacuum partition. Controlling its empty
source degree is necessary for this majorant, but does not bound its
positive source degrees. Coefficient parity is explicitly distinguished
from physical fermion parity. No physical sector is removed or renamed.

The positive coefficient representation is not itself a new physical
transfer law. Its full matrix absolute value is gauge dependent and can
fail to be differentiable at a kinetic zero. The proof does not use an
unproved locality, derivative or general-theta extension.

## 3. Complete auxiliary counterexample

The displayed twelve-coordinate matrix has the complete four-spinor and
three-color tensor structure. Its Hermitian kinetic part is spin
independent and nonnegative. Its anti-Hermitian part satisfies both the
charge relation and chirality Hermiticity. All twelve coordinates and all
twelve identity source rows are retained.

The complete determinant factors into the color quadratic for each
eigenvalue of the full Clifford matrix, and orientation fixes the stated
Pfaffian polynomial. Direct multiplication gives the three vacuum
coefficients in equation (13), the strictly positive original vacuum
\(m^4(2-m)^2\), and the majorant
\(m^2((1-m)^2+1)^2\). The correction trace is exactly \(8|m|\).
The scalar calculation in equation (15) proves that the ratio is at least
\(1/m^2\) throughout \(-1<m<0\).

Thus vanishing correction trace and fixed polynomial degree do not imply
a bounded relative kinetic majorant. The original auxiliary vacuum is
positive, so this divergence can occur without an original Pfaffian sign
cancellation. This correctly distinguishes the stronger majorant
condition from control of the original absolute-vacuum ratio.

The proof explicitly does not identify this matrix with a Wilson gauge
configuration or impose its conclusion on the actual Wilson ensemble.
That restriction is essential and is retained in this acceptance.

## 4. Executed verification

The reviewer read the complete verifier and executed

```sh
python3 -I -B b08-next40p33b/normalization/verify_kinetic_coefficient_normalization.py --output b08-next40p33b/scope/normalization_replay.json
```

The command exited zero with **24 declared grouped exact checks passed**.
It directly computes the complete twelve-coordinate Pfaffian polynomial,
checks a second noncommuting compatible source Gram, evaluates a positive
weighted auxiliary integral, and enumerates all 4,096 source subsets in
its declared finite fixture. The subset count is not added to the check
count. The finite enumeration verifies the full exterior-norm identity
and majorant in that fixture; it does not prove the arbitrary-volume
coefficient theorem or evaluate the physical Wilson gauge integral.

The certificate preserves the author's corrected expected-factor
transcription error. The reviewed final symbolic factorization agrees
with the unchanged analytic inequality. No failed run is represented as
a passing certificate.

The reviewer also matched the complete local bytes of both imported
proofs to their Git blob hashes in the freshly fetched, untruncated input
tree and checked their SHA-256 values against the source registry. These
source observations are recorded separately from the 24 scientific checks.

## 5. Acceptance boundary

The required new physical supplier remains a sufficient bound for the
kinetic majorant and all required positive source coefficients after
division by the original signed partition, on a domain containing the
actual tuned masses and their compatible interacting coupling data.
This proof identifies an exact nonnegative coefficient formulation of
that supplier; it does not prove its quantitative parity imbalance.

Consequently it does not complete B08.2.2.2, B08.3, B08.4, B08.5, C14 or
C18. A later gate-level decision must use the complete continuation
packet and the unchanged original criteria. This analytic acceptance
does not authorize an additional score or certify a future publication.
