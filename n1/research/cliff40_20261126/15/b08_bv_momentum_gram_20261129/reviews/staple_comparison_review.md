# Distinct review of the endpoint and complete principal-source comparison

29 November 2026, America/New_York. Human operator: Li Botao.
Distinct internal AI reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/staple_tensor_extension`.
Reviewed author: ChatGPT, GPT-6 Astra Pro, `/root/current_margin_audit`.
Input PR #234: `241518db6c7078a89101b7c955c6997ca5dba7c6`,
tree `05b46f992853aaa063f029d7cc6b3f994bc1ae9e`.

**Decision: accept the sharp endpoint bound and the all-momentum
physical principal-source tests in their stated scope.** No correction
to the author's proof or program is requested. The integrated
two-leg boundary/current comparison remains open.

This reviewer did not contribute to the author's endpoint, Bessel,
invariant-tensor or creation-order arguments. The reviewer authored
the separately reviewed momentum component. The present decision
concerns [the comparison author's proof](../comparison/complete_endpoint_principal_comparison.md),
not an independent review of that companion.

## 1. Original derivative and complete coefficient calculation

The immutable temporal-clover source fixes the opposite original
Lie signs. With the original Hermitian angular momenta
\(-iL\) and \(+iR\), the endpoint \(L+R\) is their
difference times \(i\). If the endpoint representation labels are
\(n,l\), and the coupled spin is \(s\), the complete denominator is

\[
\frac{n(n+2)+l(l+2)}2-s(s+1),
\qquad
\min_s=\frac{(n-l)^2+2n+2l}{4}.
\]

At \((J+1,J)\) the minimum is \((4J+3)/4\).
The incoming residual vanishes on this joint label because its
unchanged outgoing finite factor has label \(J+1\). The surviving
derivative has Casimir \((J+1)(J+3)/4\). These two facts give
exactly the coefficient in the author's equation (7).
The remaining finite factors and all lower, upper and zero cases
were checked. Both nonzero boundary characters are retained.

The upper-boundary row dominates the lower-boundary row. The
all-parameter lower numerator is exactly

\[
(J+1)(J+3)-4\beta(4J+3)
=(J+2)(J+2-16\beta)+20\beta-1>0.
\]

The upper estimate uses \(4J+3\ge251\beta/4\) and
\(4489/1004<9/2\). Consequently the exact sharp coefficient lies
strictly between \(4/\beta\) and \(9/(2\beta)\).
Restoring the physical derivative \(D/\beta\) multiplies this
ratio by \(\beta^2\). This is a comparison of the actual original
endpoint operators, with the normalization stated in the proof.

The five-path equality witness is gauge invariant: the first two
path spins and the last three both couple to \(J+1/2\), and their
complete endpoint tensors contract to singlets. The incoming dual
representation gives precisely the original endpoint coupling.
The paths are edge disjoint at the admitted periods. Their full
Haar orthogonality supplies the norm factor
\(2(J+2)(J+1)^3\) before taking its square root. Only the direct
link has the upper label; every other finite factor survives.
This is a physical test of the operator bound, with no change to
a physical trace or measure.

## 2. Complete spatial sum and full complex fermion source

The all-link-label-\(J\) invariant-tensor tests keep all six legs
at each vertex. The pair spins \((J,J,J)\) and \((J-1,J,J)\)
admit normalized singlets and are orthogonal in the first pair.
Full link integration makes the translated defect tests orthonormal.
Every complete momentum-character sum therefore has norm one.
Its exact derivative square is

\[
J(3N^3-1)+(3J)=J(3N^3+2).
\]

Here the first term counts all ordinary pairs; the marked pair
has the replacement value \(3J\). This includes every site and
all three directions. The original residual on this complete joint
representation is the same scalar multiple of every original
endpoint derivative. Applying the full original canonical source
map afterward consequently gives an exact column identity before
any square is taken. All cross-site, color, direction and spinor
products remain in the author's equation (15).

I checked the nonzero denominator separately. The Fourier
coefficients are complex, so the real-coefficient scalar CAR
identity cannot be imported. In the original creation ordering,
the even vector \((F_m^{\mathrm{can}})^{-1/2}\Omega\) has a
strictly positive vacuum coefficient. Its creation image has that
coefficient in the one-particle part, which other particle numbers
cannot cancel. The complete two creation-output rows have squared
coefficient norm \(2\sum_{x,i,j}|D_i^j\Psi|^2\), including complex
coefficients, by the full Pauli trace.

The upper density bound gives a squared vacuum coefficient at least
\(e^{-36N^3}\); the lower density bound gives the remaining factor
\(e^{-24N^3}\). With the original principal factor \(2/\beta\),
the full four-row norm is therefore bounded below by

\[
\frac{8e^{-60N^3}}{\beta^2}J(3N^3+2)>0.
\]

No eigenvector assumption about the full density is made, and no
occupation is removed from an operator or trace. The exact principal
amplitude is bounded by

\[
\frac1{2144}
<\frac{\beta I_{J+2}(\beta)}{4(J+1)I_{J+1}(\beta)}
<\frac1{2016}.
\]

Squaring gives the claimed strict interval
\(1/4596736<\text{ratio}<1/4064256\).
This rules out a uniform vanishing estimate for those specified
principal columns on all physical inputs, at every momentum.

## 3. Contacts, placement and excluded conclusions

The author's equation (17) is the exact noncommuting product rule.
It contains the principal derivative, the derivative of the full
source coefficient, and the derivative of the inverse square root
of the complete density. The original scalar spatial weight cancels
only in the explicitly normalized anticommutator; the fermionic
connections and cubic contacts remain. Equation (18) retains the
complete magnetic term as well.

The actual boundary has two differently ordered legs with the full
\(v_JF_m^{\mathrm{can}}[\lambda]\) between kinetic factors.
The principal-source test in equation (15) has a specified source
map after the relative residual at one cut. The author does not
identify these placements. Both arcs and their mixed leg terms stay
in the actual Hilbert–Schmidt Gram divided by \(N^3Z_Nc_2(t)\).
The result neither certifies nor rules out the desired bound for
that propagated complete-current column.

All original Pfaffian polynomial coefficients, singular charts,
independent physical histories, contacts and source signs remain.
There is no derived physical electric-origin exclusion, numerator
endpoint, determinant margin or admissible small-ratio sequence.
Ward, ledger, criteria and reviewed score \(1011/25=40.44\) stay
unchanged. New completion credit is zero.

## 4. Final-byte replay and independent exact checks

The author verifier was replayed read-only and its entire returned
object was compared with the frozen receipt. Its one primary group
and seven immutable input bindings passed. The review separately
matched all seven original source blobs against the complete PR234
tree. The four author files, seven input copies, and the frozen
momentum placement reference are bound in the review JSON.

The independent verifier imports no author program. It checks all
25 complete endpoint characteristic polynomials for labels zero
through four using homogeneous-polynomial representation matrices;
all finite product cases at \(J=62,228,233,238\); exact rational
parameter inequalities; the full complex creation-row trace; and
the five-path geometry at original periods 36, 39 and 42. Positive
rational logarithm series verify the prescribed cutoffs
\(228,233,238\). The corresponding full derivative squares are
exactly \(31913160,41464447,52899308\).

These are checks of the universal algebra and original-period
geometry. Small representation labels are not a replacement of
the physical cutoff or full lattice. Neither verifier evaluates an
interacting thermal integral. Review replay adds **zero** primary
science groups. The machine-readable record identifies the exact
commands, results and frozen file hashes.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/staple_tensor_extension`.
