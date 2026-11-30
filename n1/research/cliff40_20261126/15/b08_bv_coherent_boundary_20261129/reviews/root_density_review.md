# Distinct review of the complete density source metric

29 November 2026. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.
Reviewed author: `/root/current_margin_audit`.
Exact input: PR #233,
`b3f27a4533d10ea48fdd60f83cb96bc6f76c6a4b`,
tree `7938aede45f4573d44e70b93839ba2247a109e24`.
This is an internal AI mathematical review, not external human
refereeing or formal verification.

## Reviewed scope and attribution

I independently reviewed sections 1--4 and 6 of
[the complete density theorem](../normalization/exact_full_density_electric_car.md):
the full Gaussian conjugation inverse, its exact canonical
anticommutators, the entire electric four-spinor square, the original
quadratic/cubic contacts, and the properly restricted actual-current
multiplier consequence. The initial exact diagonal-block observation
is separately attributed to `/root/staple_tensor_extension`.

The boundary coefficient estimate used in section 5 was authored by
me in the separate boundary component. I do not count this review
as an independent review of that estimate. Its review by
`/root/current_margin_audit` is a separate record.
The integrated middle-density covariance is likewise reviewed
separately. This review awards no completion credit.

## Dimension-independent calculation

Multiplication of the original three triangular Gaussian factors
gives the entire positive conjugation matrix in equation (5).
Taking the inverse factors in reversed order gives equation (6).
In particular, its annihilation diagonal block is exactly
\(B_m^{-1}\), and the original conjugation matrix's creation block
is \(B_m^{-T}\). Neither equality sets the pairing matrix to zero.

The inherited half-power argument is applicable: conjugation by the
positive finite canonical density is a positive selfadjoint
operator on its complete Hilbert--Schmidt operator space. The
span of every annihilation and creation operator is invariant,
and the common-norm canonical basis gives the asserted matrix
functional calculus. The normalized annihilation rows therefore
have anticommutator metric \(B_m^{-1}\). Their same-order
anticommutators vanish by similarity of the original canonical
relations. The adjoint rows give the full transpose in the
creation block.

For real original electric coefficients, the corrected
temporal-diagonal coherent frame gives the pointwise adjoint
matrix \(+C\gamma_0\). This is the sign required here; the
temporally differentiated mark has the other sign because of
its skew-adjoint Haar derivative. Summing all four rows makes
the two operator products equal. The anticommutator fixes their
sum, giving one half of the complete coefficient-row square.
The full spinor trace contracts the two directions to
\(2\delta_{ik}\), since the original spatial Wilson block is
spin scalar. The site and color cross terms remain in
\(B_m^{-1}\). This proves equation (9), including its factor two.
The original spectral interval for \(B_m\) proves both sides of
equation (10) uniformly on the full signed mass cap.

Congruence preserves the complete order in equation (11).
The inverse used there is of the positive one-slice canonical
density; it is not an inverse Pfaffian or a restriction of the
many-time source polynomial. All four examples in equation (12)
have the signs obtained by the original Grassmann ordering.
In particular, the quadratic contact is subtracted, and the
last cubic contact has the two opposite signed terms shown.
Mass differentiation also differentiates \(B_m^{-1}\); this is
not an optional contact.

Equation (15) is valid for an actual multiplication source at
the stated current cut: insert the full operator identity
under the complete Hilbert--Schmidt square and retain both
original transfer powers. Their displayed exponents sum to
\((N-4)/2\), and their total in the squared norm is \(N-4\).
The original electric plus magnetic current remains inside
that column. The author corrected an initial prose statement
of this exponent sum after review; the displayed formula was
already correct.

This consequence does not apply to the boundary source by
identifying its three gauge arguments. The theorem explicitly
retains that restriction. It makes no signed inference about
the electric/magnetic physical center.

## Independent complete Fock calculation

The companion [review program](verify_root_density_review.py)
uses a different implementation from the author's abstract
normal-ordering calculation. It builds every state and all six
canonical modes of a complete 64-dimensional Fock algebra.
The positive spatial/color matrix is

\[
\begin{pmatrix}3&1&1\\1&4&1\\1&1&5\end{pmatrix},
\]

with exact leading principal minors \(3,11,50\), and it acts
on both coherent spinor entries. Its determinant on all six
modes is \(2500\). Three nonzero complex pairing entries,
\((1+i)/5\), \((2-i)/7\), and \((1+2i)/11\), involve all
six modes. The full pairing and spatial matrices do not commute.
No occupation state or coherent spinor output is omitted.

The program constructs all exterior powers and the complete
nilpotent pairing exponentials, including their exact inverses.
It verifies the positive density and its inverse by full matrix
multiplication. The three complete coefficient rows are
\((1,2,-1)\), \((2,-1,3)\), and \((-3,2,4)\).
Their three spatial inverse quadratic forms are respectively
\(42/25\), \(181/50\), and \(491/50\). Thus the expected exact
full four-row scalar is

\[
2\left(\frac{42}{25}+\frac{181}{50}+\frac{491}{50}\right)
=\frac{756}{25}.
\]

Direct construction of all four complete source matrices confirms

\[
\sum_a F[\text{complete source}]_a^\dagger F^{-1}
F[\text{complete source}]_a=\frac{756}{25}F
\]

on all 64 states. This check uses no matrix square root or
conjugation-block formula. An independent off-diagonal quadratic
source contact equals \(-2/25\) and satisfies the stated
normal-ordering identity with its sign.

These matrices check the universal algebra. They are not an
original Wilson gauge background, a truncated physical Fock
space, or an evaluation of the original interacting integral.
They add zero primary method groups.

The first execution used ordinary symbolic-expression matrix
products and was interrupted for expression growth. The same
complete matrices were then evaluated over the exact Gaussian
rational field; all checks passed. No physical state or algebraic
term was removed to accelerate the calculation. The frozen
review program uses the latter exact arithmetic implementation.
The author program and the final review program are replayed
read-only and bound in the review record.

## Decision

The exact full-density metric, coherent four-spinor identity,
complete contact rules, and the explicitly delimited multiplier
consequence are accepted at their stated analytic scope. They
are useful source control at the original mass window.

The full ordered thermal error comparison with the original
\(N^3Z_Nc_2(t)\), signed numerator endpoints, integrated electric
origin exclusion on the possible-zero set, determinant margin,
and the original admissible small-ratio sequence remain unproved.
The canonical criterion, ledger and direct Ward lane are unchanged.
The reviewed score remains \(1011/25=40.44\).

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
