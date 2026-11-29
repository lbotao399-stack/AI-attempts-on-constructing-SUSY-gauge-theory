# Distinct review of the complete ordered-remainder assembly

28 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/thermal_comparison`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root/ordered_source`.
Task `cliff40-15`, Issue 149, PR 166. Immutable input:
`5e49efec45e599cbc7fc8d06a092b9505f2b8b79`.

## Frozen scope and result

Reviewed `../source/complete_ordered_remainder_bounds.md`, SHA-256
`54c1a980dc3183029521d52fbb06ac174574f5e8da338b9f4f9a23781c4b1081`.
The complete ordered-word estimates, physical thermal placement,
spinor/color constants and both potential-frame identities pass.
The displayed bound retains the actual unresolved physical ratio;
it does not establish current-relative smallness or a physical mass.

This is a distinct review of that author's assembly. The separate
source-frame manuscript in this directory was authored by this
reviewer. Its statements are treated as the specified input here;
this review is not an independent review of that source-frame proof.
The elementary sharp source bound also occurs in the immutable
`polynomial_full_current_response.md`, equation (17).

## 1. Native source positions and the two full color norms

In the score-first order the three successive factors are exactly
the bounded adjoint of the product of `T^{1/2}` and the centered score, the full
three-color row of the balanced coherent sources, and the entire
Haar column. Their squared norm coefficients multiply to

\[
\frac{4}{\exp(2)\beta^2(\log2)^2}
\frac3{1+m}\frac{3\beta}{2\exp(1)}
=\frac{18}{\exp(3)(1+m)\beta(\log2)^2}.
\]

Both retained-transfer factors contribute the same
`6^{3/2} exp(6 pi/(1+m)) ||T||_kin` before taking the square root
of the product. Thus equation (6) has precisely coefficient
`3 sqrt(2)`, the first power of `||T||_kin`, and `beta^{-1/2}`.
The source stays between the score and Haar derivative. For the
reversed order, the adjoint Haar row and source column give the
identical result. Both right-generator orders follow with their
original incoming color frame.

For equation (7), each row and each column of the entire epsilon
matrix has two entries. The operator matrix norm is at most
`2/sqrt(1+m)`. Multiplying both full Haar-column bounds gives

\[
\frac2{\sqrt{1+m}}\frac{3\beta}{2\exp(1)}
=\frac{3\beta}{\exp(1)\sqrt{1+m}}.
\]

This verifies equation (8), with all nine row/column locations and
all six nonzero epsilon entries retained. No derivative is commuted
through the complete fermion-density coefficient.

## 2. Symmetric derivative reduction and scalar absorption

I checked the left and right bracket signs directly against the
immutable `complete_color_traced_remainder.md`, Git blob
`82d971e5d800ed2eab2121ef6b3b9adf6c194d92`. In the expansion of
the left anticommutator, exchanging the two color indices makes
the two source-between-derivative terms equal. The other two terms
are the source anticommutator with `L_e^j`, because

\[
\sum_{k,\ell}\epsilon_{k\ell j}L_e^\ell L_e^k=L_e^j,
\qquad
\sum_{k,\ell}\epsilon_{k\ell j}L_e^kL_e^\ell=-L_e^j.
\]

The right generators have the opposite bracket. Subtracting their
full expression gives the source anticommutator with `L_e^j+R_b^j`
and twice the left-minus-right two-sided Haar term, exactly as in
equation (9). After the original Clifford and spatial sums, the
first term is `T_(chi^E_a)/beta`. Its cancellation against the
identical term in the inherited scalar-absorbed equation leaves
`I_2(beta)/I_1(beta)`, with the signs in equation (10) unchanged.

The final manuscript now attributes this expansion to the inherited
left/right brackets and complete color reduction, without suggesting
that it is a new Ward identity.

## 3. Physical restriction, every thermal power and all constants

For fixed original x,i, each full source/derivative color contraction
is gauge invariant: the source and incident derivative carry the
same endpoint adjoint color frame, and the epsilon tensor is
invariant. The one-link score is central. Thus the physical Schatten
inequality is applied after the complete contraction; an isolated
charged canonical row is never treated as preserving the physical
space.

The two boundary half-powers change the original arcs to

\[
\frac{t-2}{2}+\frac12=\frac{t-1}{2},
\qquad
\frac{N-t-2}{2}+\frac12=\frac{N-t-1}{2}.
\]

Their sum is `(N-2)/2`. Multiplying them by the stated respective
Schatten exponents `2(N-2)/(t-1)` and `2(N-2)/(N-t-1)` gives
`N-2` in each trace, and their reciprocal sum is exactly `1/2`.
The trace in equations (12)--(17) is therefore precisely
`Tr_phys T^{N-2}`.

Each full Clifford matrix is unitary on the original four output
spinors. The four source entries contribute exactly the upper-bound
factor two. The global factors are

\[
2\cdot4\cdot3N^3/\beta=24N^3/\beta,
\qquad
2\cdot2\cdot3N^3\cdot2/\beta^2=24N^3/\beta^2.
\]

Consequently the coefficients in (13) and (14) are `72 sqrt(2)`
and `72`, respectively. Squaring the whole bound and dividing by
the unchanged `N^3 Z_N c_2(t)` gives

\[
72^2\cdot6^3=1119744,
\qquad
N^6/N^3=N^3.
\]

On `beta=4 log N`, taking the common factor `1/4` from the two
terms in brackets gives

\[
1119744/16=69984,
\qquad
4\sqrt2/4^{3/2}=1/\sqrt2.
\]

This verifies every coefficient and original thermal power of
equations (15)--(17). The kinetic transfer norm and the physical
partition are kept distinct.

## 4. Both potential-frame source orders and domains

Expanding the derivative in the annihilator order of (18), with
the complete density square root in its original position, gives
the balanced annihilator followed by

\[
2D_i^j
+(F_m^{\mathrm{can}})^{-1/2}[D_i^j,(F_m^{\mathrm{can}})^{1/2}]
-[D_i^j,(F_m^{\mathrm{can}})^{1/2}](F_m^{\mathrm{can}})^{-1/2}.
\]

For the creator order this same full operator stands on the left;
its derivative acts on the creator coefficient to its right.
Both orders agree with the direct Leibniz expansion. The two scalar
`D_i^j log v/2` terms cancel in (19). Their fermionic counterparts
are adjoints in opposite order, so their difference is anti-Hermitian
and remains present. This is not a commuting scalar connection.

The only domain correction requested during review was in (2):
the inverse-transfer sandwiches are initially defined on their
natural dense domains and extended by the complete polar
factorization, rather than assumed defined on arbitrary smooth
vectors. The frozen final manuscript makes that correction. The
bounded multiplication inverses in the potential-frame identities
(18)--(19) do act on the full smooth core at fixed regulator.

## 5. Verification and the precise remaining limitation

I reran `../source/verify_ordered_remainder_algebra.py` independently.
All six exact algebraic check groups passed. Its SHA-256 is
`63dafcc683634a566070764e3b751fc46ca9984c60ed04fea45d322b83357b8f`;
the resulting `ordered_remainder_checks.json` SHA-256 is
`4d1877120fa7a0668cfb2adb924c800622580966fea26421559b206b09b8ad3c`.
These checks verify the stated formal algebra and constants. The
operator-domain, gauge-invariance and thermal-interpretation checks
above are analytic parts of this review.

The unresolved factor is exactly

\[
\frac{\|T\|_{\mathrm{kin}}^2
\operatorname{Tr}_{\mathrm{phys}}T^{N-2}}
{Z_Nc_2(t)}.
\]

Applying a balanced canonical pair to an already present complete
current controls the norm of that same current with an additional
source. It does not replace this unmarked thermal trace by the
separated complete-current trace. The reviewer therefore accepts
the ordered absolute bounds and rejects using them alone as the
missing relative smallness or physical mass construction. No extra
completion credit follows from this reviewed assembly alone.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/thermal_comparison`.
