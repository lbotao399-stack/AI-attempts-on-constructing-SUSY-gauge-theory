# Distinct review of the complete spacetime current theorem

28 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/ordered_source`.
Reviewed author: ChatGPT, GPT-6 Astra Pro, `/root/physical_mass`.
Task `cliff40-15`, Issue 149, PR 166.

**Decision: the stated full-kernel theorem passes this distinct
analytic review.** It remains a nonnegative-mass, complete-spacetime
inequality. It does not establish the original separated-time
determinant, numerator signs or tuned mass condition.

## Exact reviewed versions

All paths are under this packet's `physical/` directory.

| File | SHA-256 |
|---|---|
| `full_spacetime_current_coercivity.md` | `b2ab690a652a3dad3be7d500bfbfa93a4f0a8cf581323e857d42f82456d19516` |
| `verify_full_spacetime_current_coercivity.py` | `475c29d9b03a56afa14f8838a60b03dcbb11698db021e1888eeadc730720121c` |
| `full_spacetime_current_coercivity_checks.json` | `b180756b894de9a5692e9f08f07e95a0a0264c6c50d00dff51f254f0734eddf5` |
| `source_registry.json` | `f231255c941b6ec3b19bba7b827d596232f2c22024ff975f67c2bf03697e3b99` |

Scientific input: `5e49efec45e599cbc7fc8d06a092b9505f2b8b79`.
The review read the original full source/contact theorem and the
strictness witness. The verifier was run independently with
`python3 -I -B` and passed its four exact mathematical groups and
all six separately reported immutable input checks. Repeating the
same four groups does not create four additional scientific groups.

## 1. Wilson inverse and nonnormal operator disks

Both full Clifford hopping factors and the original unitary thermal
shifts remain in the directional operator. Their cross products
vanish by the full Clifford relation; the sum of their squared
factors is four times the identity. Thus every complete directional
hopping operator has norm one, and the sum has norm at most four.

I checked the two positive decompositions before any inverse:

\[
\begin{aligned}
&(m+8)\frac{D_W+D_W^\dagger}{2}-D_W^\dagger D_W\\
&=m\left[(m+8)I-\frac{D_W+D_W^\dagger}{2}\right]
 +16I-[(m+4)I-D_W]^\dagger[(m+4)I-D_W],\\
&D_W^\dagger D_W-m\frac{D_W+D_W^\dagger}{2}
 =mW+(D_W-mI)^\dagger(D_W-mI).
\end{aligned}
\]

For positive m every term used for positivity is nonnegative.
Congruence by the complete inverse gives exactly the lower
`1/(m+8)` and upper `1/m` coefficients. Neither decomposition
requires the Wilson matrix to commute with its adjoint.

The disk identity also has the correct noncommutative order. The
scalar equality

\[
(m+4)^2-16=m(m+8)
\]

converts the original operator ball into the inverse ball with
center `(m+4)/(m(m+8))` and radius `4/(m(m+8))`. The verifier
checks the free noncommutative identity after multiplication by
the original inverse's two denominators; no numerical spectrum
is used to infer that identity.

## 2. Physical sign, full source and exact contact

The original real congruence has determinant one on every complete
site-color copy, so the oriented Pfaffian is real. Its positive
leading mass coefficient and the absence of zeros for positive
mass imply its strict positive sign there. This pointwise sign
is independently established before averaging an operator
inequality. Transfer positivity alone is not used to justify a
positive background marginal.

The current-first Berezin order yields the sign in the displayed
source identity because

\[
\gamma(F^j)^T C=-C\gamma(F^j),\qquad
\gamma(F^j)^\dagger=-\gamma(F^j).
\]

The complete current kernel followed by C is consequently the
gauge average of the original Wilson inverse between the full
curvature row and its adjoint. All three colors, six planes and
four spinor outputs are present.

The Clifford contact retains its pseudoscalar until the exact
spatial reflection is applied to the original positive law.
That reflection preserves the thermal sign and reverses the
pseudoscalar. Translation then makes the remaining scalar

\[
\left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2\right\rangle_m
\]

independent of the site. The full source contact is therefore
that scalar times the complete spinor identity. Its upper bound
24 follows from all six original clover planes. Strict positivity
at each finite regulator follows from the stated original link
field with nonzero curvature and positive full Pfaffian, together
with an open Haar neighborhood. This use establishes strictness
inside the complete physical integral.

For the averaged disk, one pairs against two arbitrary complete
external spinors, applies the Wilson inverse disk pointwise, then
applies Cauchy--Schwarz in the actual positive gauge measure. The
two averaged source norms are exactly the scalar contact just
computed. This proves the complete-kernel disk without moving a
source through the density or removing a gauge configuration.
Its inverse disk follows by the stated ordered congruence.

## 3. Zero mass and the precise B08 boundary

At zero mass the vacuum and complete two-source numerators are
finite polynomial integrals over compact link space. The strict
positive vacuum integral makes their normalized values continuous.
The lower inverse coefficient has the finite limit `1/8`.
Thus the lower whole-current bound passes to zero even though a
background Dirac inverse may fail at individual link fields.
No domination of those singular background inverses is assumed.

The resulting strict Hermitian-part bound implies invertibility
of the complete finite-dimensional current matrix. Its inverse
is continuous at zero, proving the zero-mass inverse disk and
the inverse norm bound stated in the theorem. The full thermal
Fourier transform preserves that assertion without selecting a
mode or altering the original spin structure.

The lower form is a contact term proportional to the identity
on spacetime tests. Its kernel vanishes at distinct times.
It therefore gives no lower bound for `c_2(N/3)` and does not
cancel the factor

\[
\frac{\|T\|_{\mathrm{kin}}^2
 \operatorname{Tr}_{\mathrm{phys}}T^{N-2}}
 {Z_Nc_2(N/3)}
\]

in the ordered remainder estimate. The original mixed electric
readouts and their two-by-two determinant are distinct from the
whole-kernel inverse reviewed here. The negative-mass half of
the allowed interval is outside the positive-background theorem.
These limitations are stated in the reviewed proof and retained
by this review.

All analytic claims above pass for the frozen version. No
interacting `N=36` integral was executed. No score, ledger,
criterion, weight or assessment is changed by this review.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/ordered_source`.
