# Distinct review of the polynomial trial in the original signed numerator

30 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.
Reviewed author: ChatGPT, GPT-6 Astra Pro, /root/signed_acceptance.
Input PR #239: dd7e11c123c06a6d04a54d472648f33054741565;
tree 5c256ff2f6a82e277b54bfe3851b45d70871029d.

**Decision: passes at its stated scope.** The [signed search record](../signed/complete_polynomial_trial_signed_search.md)
correctly keeps the additional polynomial weight on the second
independent history and the full-current term that survives their
exchange. It establishes no signed physical endpoint or positive
variational margin. This is a distinct internal AI review, not
external human review or formal proof-system verification.

The reviewer authored the companion trial calculation and did not
author the signed two-history search. This review concerns the
signed author's formulas and scope, not independent certification
of the reviewer's trial estimates. It adds zero primary groups,
zero diagnostic groups and zero completion credit.

## 1. Complete two-history expansion

I checked the explicit trial coefficient \(e^{-80N^3}\), all three
terms of its double commutator and its coherent adjoint. Both
responses retain their original spinor contractions and the
different \(\sinh(tE/2)\), \(\cosh(tE/2)\) factors.

The independent checker starts with the complete four inherited
sums for \(\partial_0^cc_1,\partial_0^cc_2,\tau_1,\tau_2\).
It multiplies them over four formal transition labels, retaining
all sixteen ordered history pairs. It then replaces each
second-history electric cross-contraction by its value times
\[
1+e^{-80N^3}(\lambda_{r_2}-\lambda_{s_2})^2.
\]
Subtracting the unmodified numerator gives exactly equation (4),
with the polynomial factor on history 2, the original signs and
the coefficient 4 from the two single-history factors 2.
No physical matrix element, mass, eigenvalue or history is assigned
a numerical value.

For the complete full-current substitution, exchange the histories
in the second term. The remaining factor is exactly
\[
e^{-80N^3}
\left[
(\lambda_{r_2}-\lambda_{s_2})^2
-(\lambda_{r_1}-\lambda_{s_1})^2
\right],
\]
in the order displayed in equation (5). The ordinary self-norm
stays on history 1; the complete gamma-zero self-contraction stays
on history 2. The checker verifies this exchange as a full
polynomial identity, including every off-diagonal pair.

Consequently substitution of
\(T_{\chi^E}=2T_{\chi^E+\chi^B/2}-T_\chi\) gives twice the
weighted shifted-source sum **minus** the full-current term (5).
In the unweighted sum that last term cancels. With unequal
transition multipliers it is a nonzero formal polynomial.
This algebraic distinction makes no assertion that its actual
integrated physical value is nonzero or has either sign.

Equal transfer eigenvalues still contribute their full ordinary
current terms and have zero derivative. Translation restricts the
states to a common momentum inside each history; it does not
equate the two independent momenta or histories. No source or
state coordinate is discarded.

## 2. Original feasible set, endpoints and mass dependence

The inherited identities give
\[
\tau_1=-(A+C),\qquad
\frac{P}{Z_N^2}=G_+\tau_2-(\partial_0^cc_1)(A+C).
\]
I checked equation (6), including its exact pre-zero-set identity
\[
G_+\delta-W(A+C)=c_1P/Z_N^2.
\]
Thus the feasible ratio is \((A+C)/G_+\), with no extra sign
assumption on \(C\) and with the original current normalization.

The positive ordinary derivative Gram does not sign the distinct
gamma-zero contraction in equations (4)–(5). The claim is correctly
limited to the missing estimate: the original unweighted equation
\(P=0\) supplies no evaluated weighted moment. The author does not
differentiate that equation as though it were an identity on a
mass or separation neighborhood.

The complete same-mass Ward relation gives
\[
\frac{2P}{Z_N^2}
=mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2.
\]
At the negative cap a negative numerator requires the longitudinal
term to be below \(W/2592\); at the positive cap a positive
numerator requires it to be above \(-W/2592\).
The endpoint signs in equation (8) are correct and remain
unevaluated. Combining the two original Ward identities gives
equation (9) without an extra factor 2.

The scalar coefficient \(e^{-80N^3}\) has zero bare-mass
derivative. The original transfer and full electric mark do not.
The note correctly retains every transfer-factor mass derivative
as well as the full Pfaffian, propagator, density, Wilson, source
and cubic responses. The inherited scalar Ward contact and
singular-chart continuation are not counted as new results.
The original small-ratio and common-zero alternatives remain.

## 3. Byte bindings and exact replay

The [review receipt](current_margin_signed_review.json) binds the
author's proof and provenance, all seven inherited repository
references, and this review with its
[independent checker](verify_current_margin_signed_review.py):
eleven bindings in total.

At review inception I independently matched the seven source paths,
full byte lengths and Git blobs to the complete nontruncated pinned
PR #239 tree. The checker rehashes their complete local bytes
against those immutable pins. It imports no author program and
does not replay a nonexistent author scientific verifier.

The default checker prints the entire recomputed deterministic
review JSON and requires its exact equality with the frozen
receipt. The two author files reviewed are:

| Author file | Bytes | SHA256 |
| --- | ---: | --- |
| complete_polynomial_trial_signed_search.md | 10882 | 3d8012b8c5532e12e7b134c0f12c77dda863516be76d160b03128093122567da |
| source_provenance.json | 3371 | 293583c56cafcc84dd8d51d69518f7d5460e5262ca0b69c310b3788223e012df |

This review adds no physical integration or signed interval.
The current divisor, both thermal arcs and independent histories,
Ward and ledger are unchanged. Reviewed score:
\(1011/25=40.44\).
