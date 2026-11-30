# Integrated coherent electric boundary: exact density contraction and remaining thermal Gram

29 November 2026. Human operator: Li Botao. Actual AI system:
ChatGPT, GPT-6 Astra Pro, with separately attributed component authors
and distinct internal AI reviews.

**The complete middle spatial slice is now integrated before its
boundary Gram is estimated.** Its exact full-density covariance
inequality preserves the sharp bound
\[
\frac{7776}{1+m}N^{-237}
\le\frac{20155392}{2591}N^{-237}<7780N^{-237}.
\]
This controls the coherently summed source relative to the complete
unmarked middle density. **The remaining ordered thermal Gram has
not been bounded against the original actual \(c_2\).** No actual
same-family numerator endpoint signs, determinant exclusion, or
admissible small-ratio sequence have been certified. The reviewed
score remains \(1011/25=40.44\); the target 40.45 is not established.

This is an explicit continuation of
[PR #233](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/233)
at input commit
b3f27a4533d10ea48fdd60f83cb96bc6f76c6a4b,
tree 7938aede45f4573d44e70b93839ba2247a109e24.
The parent branch is work/149-bv-marked-signal-20261129.
Task cliff40-15, [Issue 149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149),
remains open under its existing human owner. The
[work packet](WORK_PACKET.md) records the original target and scope.

## 1. Exact full-density source contraction

The new [density theorem](normalization/exact_full_density_electric_car.md)
keeps the entire canonical Gaussian, including its pairing factors.
The two relevant diagonal blocks of its full conjugation matrix
give the exact original normalized anticommutator

\[
\{\widehat\psi_r,\widehat{\bar\psi}_s\}
=(B_m^{-1})_{rs}I,\qquad
\{\widehat\psi_r,\widehat\psi_s\}
=\{\widehat{\bar\psi}_r,\widehat{\bar\psi}_s\}=0.
\]

For the complete real electric coefficient, denoted by
\(h_i^j(x)\) in that theorem, the full original four-spinor
contraction is

\[
\sum_a
\left(\widehat{\sum_{x,i,j}
\gamma_0\gamma_i h_i^j(x)\lambda^j(x)}_a\right)^\dagger
\widehat{\sum_{x,i,j}
\gamma_0\gamma_i h_i^j(x)\lambda^j(x)}_a
=2\sum_{i,x,y,j,k}
h_i^j(x)(B_m^{-1})_{xj,yk}h_i^k(y)I.
\]

All cross-site and color entries of the original spatial inverse
remain. The full coherent orders and their adjoint closure produce
the scalar identity; no empty-state estimate or source-free trace
is substituted. The original inequalities
\((1+m)I\preceq B_m\preceq(m+7)I\) give the exact upper and
lower constants \(2/(1+m)\) and \(2/(m+7)\), independent of
spatial volume.

The contact map remains the original Berezin map. In particular
the mapped product \(\bar\psi_s\psi_r\) differs from the product
of the separately mapped fields by
\(-(B_m^{-1})_{rs}I\). The complete quadratic and cubic contact
orders are derived and checked, including coincident indices.
Pairing cancellation in this metric does not delete pairing
from the density, the sources, or the many-time Pfaffian.

## 2. Both boundary kernels and the complete spatial sum

The [boundary calculation](boundary/complete_boundary_kernel_envelope.md)
retains the exact two-character remainder

\[
X_{e,j}k_J-\beta_N(X_{e,j}x_e)k_J
=-e^{-\beta_N}\left[
I_{J+1}(\beta_N)X_{e,j}\operatorname{tr}_{(J+1)/2}
+I_{J+2}(\beta_N)X_{e,j}\operatorname{tr}_{J/2}\right].
\]

The original positive coefficient tail, exact character Casimir,
and adjacent Bessel bound give the three-color kernel quotient
strictly below \(9N^{-120}\) per link. Both endpoint links in
each \(D_i^j\) and both kinetic legs yield the full coefficient
square bound
\[
\sum_{x,i,j}|h_i^j(x;U,W,V)|^2
<3N^3(4\cdot9N^{-120})^2=3888N^{-237}.
\]

The spatial sum is taken inside the complete source before its
four-row square. The exact density contraction above then gives
\(7776N^{-237}/(1+m)\). Both boundary characters, every unaffected
kinetic factor, all directions and colors, and both original
source orders remain.

There is also a direct test of a tempting relative-convolution
inference. On the original gauge-invariant label-\(J\) plaquette
character times the full canonical vacuum, the complete
kinetic-normalized boundary has exact squared norm
\[
\frac{J(J+2)}{16(J+1)^2}
\left(\frac{I_{J+2}(\beta_N)}{I_{J+1}(\beta_N)}\right)^2
>\frac3{73984}.
\]
Thus the small pointwise kernel quotient cannot be used as the
same relative operator constant on all physical inputs. This
tests an operator implication; it does not disprove a bound on
the actual current or the complete summed boundary source.

## 3. Whole-middle integration, spatial summability and thermal sewing

The [sewing theorem](sewing/complete_middle_integration_and_thermal_gram.md),
equations (10)--(11), integrates all \(3N^3\) middle spatial links
before estimating the coherently summed source. Its normalization
is the complete positive matrix
\[
\int dW\,K_J(U,W)v_J(W)F_m^{\mathrm{can}}(W)K_J(W,V).
\]
The proof expands a full squared residual. Its integral is
exactly the difference between the integrated density-weighted
source square and the square of the integrated source with the
displayed inverse middle matrix. It is nonnegative and preserves
every pair of middle fields, every signed cross term and every
noncommuting matrix order. The more precise bound retains
the actual \(B_m(W)^{-1}\) quadratic form inside the integral;
the uniform bound is \(7776N^{-237}/(1+m)\).

The original covariant spatial inverse also has the exact
all-path bound
\[
\sum_{\operatorname{dist}(x,y)\ge R}
\|(B_m^{-1})_{xy}\|
\le\frac1{1+m}\left(\frac3{m+4}\right)^R
\le\frac{2592}{2591}
\left(\frac{7776}{10367}\right)^R.
\]
Here \(R\) is a nonnegative integer distance in the original
periodic spatial lattice. Every path, including winding paths,
is retained in the convergent original inverse expansion.
This is a statement about the one-slice source metric, without
a hypothesis of physical thermal clustering.

The exact ordered operator representation keeps the two
boundary legs on opposite sides of the full normalized
fermion source. Their adjoints exchange the two original
thermal arcs. At \(t=N/3\), their separate norms need not be
equal. The full Gram retains two diagonal and two mixed
ordered leg products.

Translation turns its double spatial sum into \(N^3\) times
the complete displacement sum. The first factor cancels the
one in the actual current norm
\[
\sum_a\|T^{(t-2)/2}T_{\chi_a}
T^{(N-t-2)/2}\|_2^2=N^3Z_Nc_2(t).
\]
The displacement sum remains. Neither the middle-density
covariance inequality nor the summability of \(B_m^{-1}\)
identifies that sum with a diagonal term or controls it at
this current divisor. This is the outstanding integrated
comparison, recorded explicitly rather than assumed.

## 4. Original signed criterion and a stronger structural test

The [signed investigation](signed/complete_thermal_origin_obstruction.md)
retains the strict inherited Wronskian reduction: a common
numerator/determinant zero requires the two complete integrated
electric responses to vanish. On the original possible-zero
set it derives the exact ratio between the determinant and the
Wronskian in terms of the complete electric, magnetic and
full-current derivative norms. A source-specific comparison
there could prove a determinant margin; none is established
by the present upper norm bound.

The new exact auxiliary control uses all 64 canonical Fock
states, all four spinor outputs, three nonzero color contributions
in both electric and magnetic pieces, and transfer frequencies
2, 3 and 5. Both mixed responses vanish. Nevertheless every
nonzero real electric/magnetic combination has a strictly
positive derivative selfresponse and a strictly positive
self-Wronskian; even the full mixed equal-time canonical contact
matrix is positive.

This identifies a limitation of those structural hypotheses.
It is not an original Wilson field, original mass endpoint, or
physical origin counterexample. The original source-dependent
signed estimate, actual endpoint signs and determinant
exclusion, or original admissible small-ratio sequence remain
required under the unchanged criterion.

## 5. Preservation, verification and review

Throughout,
\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad\beta_N=4\log N,\quad J=\lceil64\log N\rceil-2.
\]
Every original Pfaffian coefficient, singular-chart polynomial,
electric and magnetic channel, source/cubic contact, thermal
arc, independent physical history and physical normalization
remains. No weighted mixed center is inferred from an unweighted
Haar identity. The direct Ward branch and canonical ledger are
unchanged.

The primary programs perform **five exact method groups**:

| Contribution | Primary groups | Author | Distinct AI reviewer |
|---|---:|---|---|
| Complete scalar boundary and physical convolution test | 2 | /root | /root/current_margin_audit |
| Exact density metric and complete contacts | 1 | /root/current_margin_audit | /root |
| Middle integration and ordered spatial sewing | 1 | /root/staple_tensor_extension | /root/signed_acceptance |
| Complete thermal origin implication control | 1 | /root/signed_acceptance | /root/staple_tensor_extension |

The exact block observation in the second row is separately
credited to /root/staple_tensor_extension. The root review
of that component excludes the root-authored scalar bound,
which has its separate review in the first row.

Run the frozen complete packet gate from the repository root:

    python -I -B n1/research/cliff40_20261126/15/b08_bv_coherent_boundary_20261129/verify_packet.py --replay

The gate binds all original source copies, proof/program/receipt
bytes, four distinct reviews, canonical acceptance, and the
dedicated workflow. It replays the five primary groups and the
independent exact exterior-algebra review. The latter retains
all 64 states, a non-diagonal positive spatial matrix and nonzero
complex pairing; it adds no primary group.

Finite programs check the algebra they execute. The uniform
claims are the analytic proofs reviewed at their stated scopes.
No full interacting Haar integral has been numerically evaluated,
and no Lean or external human verification is claimed.

The [acceptance review](acceptance/acceptance_review.md) keeps
all existing B08.3 clauses, weights and alternative admissible
route. The packet earns zero new completion credit. Native
route totals remain 25 and 26; Wilson remains \(1011/25\).
