# Independent review of the exact next-input bounds

**24 November 2026. Human operator: Li Botao. AI reviewer: ChatGPT,
GPT-6 Astra Pro, scope-review agent.**

Reviewed author: the background-locality agent. Reviewed file:
[exact_next_input_bounds.md](../background/exact_next_input_bounds.md).
Reviewed SHA-256:
824c0b352a5cc99968d95adce4863d8a282b5373820c9115c3f8419c79ef00db.
Input: a573a6a4aab8412655530317e6e4fae2dac7e617. Route:
Wilson–Majorana. This is a distinct internal AI review, not external
human refereeing or formal verification.

Task:
[Issue 74](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/74),
the bounded child of the complementary work registered under
[Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72#issuecomment-7151659336).

I compared the argument with the actual admitted-input component,
all-depth reference budget, finite covariance construction and complete
Majorana forest. The frozen source criteria and accepted forty-point
scope are reviewed in
[accepted40_and_dependency_audit.md](accepted40_and_dependency_audit.md).

## 1. The exact reference split has been corrected

The initial draft identified its interacting logarithm with the accepted
uniform component while inserting the stationary multiplicative Hessian
in the external determinant. These are different reference splits.

The accepted component freezes its real Gaussian at the actual real
coarse base. The all-depth covariance construction explicitly does not
identify this reference with the stationary Hessian. Its Hessian is
the centered \(H_{E,j}(0)\), with the declared length cutoff when
one is used. The full original Haar density and guarded pullback
remain inside \(W_{{\rm int},j}\).

The author corrected equations (2) and (5) accordingly. The stationary
coordinate identity (4) is now explicitly confined to the alternative
first-step split. The stated exact change of interacting logarithm has
the correct signs:

\[
 -\frac12\operatorname{Tr}\Log H_{v,j}
 +\left[
 W_{{\rm int},j}
 -\frac12\operatorname{Tr}\Log H_{E,j}(0)
 +\frac12\operatorname{Tr}\Log H_{v,j}
 \right]
 =
 W_{{\rm int},j}
 -\frac12\operatorname{Tr}\Log H_{E,j}(0).
\]

No bound for this alternative logarithm is inferred from the bound
for the original one. Any additional Haar transfer needs its own
compensating term and coefficient estimate.

With this correction, inserting (5) into (6) cancels the entire
proposed next scalar reference and the entire proposed next quadratic
reference. It reproduces the stationary scalar action, frozen Gaussian
determinant, central fine Pfaffian, retained Gaussian, complete
interacting logarithm and exact scalar normalization of (2), with
their original signs. The curvature stabilization is compensated
exactly once. The explicit vacuum factor remains part of the density.
All original sources, contacts and higher retained degrees remain.

## 2. The sharper fermionic budget follows from exact degree

The vacuum, stationary action, Gaussian/Haar scalar factors and fine
Pfaffian logarithm have retained fermion degree zero. They do not
contribute to the six mass or forty derivative tests.

For the remaining quadratic and interacting logarithm the imported
all-depth reference bound is exactly

\[
 C_{\chi,{\rm all}}
 =72e^{4b}+18\cdot216^2\Lambda_{\rm guard}.
\]

The conversion from a fine root to a coarse root costs the stated
factor 81. Hence the sufficient input for those fermionic tests is

\[
 \epsilon_{{\rm fermion},j}
 =81(\epsilon_{{\rm int},j}+C_{\chi,{\rm all}}).
\]

The unchanged independent-volume trace and first-moment estimates
give the two bounds in (10). Neither the scalar \(g_j^{-2}\)
action budget nor \(k(g_j)\) belongs in this fermionic bound.
The distinct dependent-small-volume prescription is explicitly
retained. These finite coefficient bounds do not solve a mass
renormalization condition or put the next signed mass inside its
admissible interval.

## 3. The radius transfer and its sharpness are exact

A retained site has twelve independent Majorana coordinates.
Consequently every nonzero monomial on support \(Y\) has degree
at most \(12|Y|\), even when the support also includes gauge and
source arguments. The termwise comparison in (13) proves (12)
without removing any degree.

The complete top exterior monomial on \(N\) distinct sites reaches
degree \(12N\), so its exact norm ratio is the exponential in (14).
Its color-volume form is gauge invariant because
\((\det\operatorname{Ad}U)^4=1\), and its even local degree preserves
the temporal sign. Every scalar or quadratic matching test vanishes
on this term. Translation averaging preserves its norm ratio.
Thus the factor twelve cannot be improved in the stated complete
coefficient algebra by invoking the sixty-eight matching tests.

The numerical comparison uses actual source choices:

\[
 \sigma\le\frac{a}{8K_N},\qquad K_N\ge1,\qquad
 a\le\frac1{20736}.
\]

Therefore

\[
 \frac{\sigma}{2}\le\frac1{331776},\qquad
 81\frac{\sigma}{2}\le\frac1{4096}.
\]

The recorded fine radius has
\(h_{\rm fine}/2>2\), and
\(\log2=\int_1^2dt/t\ge1/2\). Thus the required radius reserve
exceeds six, while even the displayed cardinality conversion leaves
at most \(1/4096\). A positive next support exponent cannot remedy
this mismatch using the recorded bound alone.

This is a sharp obstruction to that norm implication. It is not a
claim that the actual physical output contains the displayed test
interaction or fails the next admission condition.

## 4. The invariant-radius condition is correctly conditional

The full completion of the square has the source's sign and mean:

\[
 \lambda=\xi+\sqrt3GQ^\dagger\chi-GC^{-1}F^T\eta.
\]

The residual Gram attachment contributes \(\sqrt{2\Lambda}\)
per fine degree. If the complete weighted mean coefficient row is
bounded by \(\kappa<1\), and the complete original-source row by
\(h_\eta\), the sufficient inequality is exactly

\[
 \sqrt{2\Lambda}+\kappa h+h_\eta\le h
 \quad\Longleftrightarrow\quad
 h\ge\frac{\sqrt{2\Lambda}+h_\eta}{1-\kappa}.
\]

The step-dependent recurrence (22) follows by the same argument.
It uses the complete coarse/source algebra and actual supports,
not an operator-norm estimate at one background or a constant-mode
identity. The author explicitly states that the current conservative
mean estimate does not prove \(\kappa<1\). All forest constants
must be evaluated with the proposed radius. A GOOD mean bound is
not automatically a global rough-field bound.

## 5. The scalar comparison now has the correct volume normalization

The coordinating review caught a missing volume factor in the initial
draft. A rooted bound \(\epsilon_V\) yields a bound
\(\epsilon_VV_c\) for the total scalar functional. It does not
bound that total by \(\epsilon_V\).

The revised note explicitly divides both its vacuum-subtracted scalar
mismatch \(D_j\) and its remaining scalar bound \(B_j\) by \(V_c\).
It requires evaluation in the next step's actual GOOD domain. The
norm being tested is that of the already vacuum-subtracted interaction,
with the exact vacuum factor retained outside; subtracting a constant
from an independently bounded function is not treated as free.

The reverse triangle inequality now gives precisely

\[
 |D_j(\bar U)|\le g_j^2(\epsilon_V+B_j).
\]

The consequent conditional exclusion
\(g_j^2<d/(\epsilon_V+B)\) is valid under the displayed lower and
upper bounds. No such actual mismatch is asserted. Matching the free
Hessian or the finite matching tests does not establish this
nonlinear scalar estimate.

## 6. The global-envelope and normalization qualifications are necessary

For the plaquette example, the complete fine Taylor coefficient
majorant is \(e^{6r}-1\). The polynomial in (26) therefore has
the stated one-support chart norm, while its value at
\(U_p=-\mathbf1\) is exactly
\(\epsilon e^{-4a}(2/a_r)^n\). With \(a_r<2\), these values are
unbounded in \(n\). The note correctly confines this example to
a fixed chart; it does not claim failure of the stronger actual
stationary/coarse joint norm.

The two-sided scalar-density bound (27) follows from
\(|\operatorname{Re}V|\le|V|\le B_{j+1}V_c\), after displaying
the exact vacuum. In particular, a globally finite logarithmic
interaction requires a nonzero scalar body there. A logarithm on
the established small analytic domain alone does not prove the
global lower bound. The note makes no claim about an actual physical
zero or a physical signed-to-absolute partition comparison.

## Verdict

**Accepted after the explicit reference and volume corrections, at
the stated identity and conditional-bound scope.** No further
substantive defect was found. No numerical test is used as a substitute
for these algebraic and coefficient-norm arguments.

The result supplies an exact next-input functional, a sharper complete
fermionic coefficient budget, a sharp radius comparison, a conditional
invariant-radius criterion and necessary scalar/global checks.
It does not verify those checks for an actual generated trajectory.
Complete coarse/source support, a suitable actual mean contraction,
classical scalar matching, both interaction envelopes and next
parameter admission remain to be proved. It supplies no completion
of C15 or C16 and no new milestone points.
