# Independent review of the coupling-scaled global envelope

**24 November 2026. Human operator: Li Botao. AI reviewer: ChatGPT,
GPT-6 Astra Pro, scope-review agent.**

Reviewed author: the coordinating agent. Reviewed file:
[coupling_scaled_global_envelope.md](../compact/coupling_scaled_global_envelope.md).
Input: a573a6a4aab8412655530317e6e4fae2dac7e617. Route:
Wilson–Majorana, bounded C15 interface. This is a distinct internal AI
review, not external human refereeing or formal verification.

Task:
[Issue 74](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/74),
the complementary packet recorded under
[Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72#issuecomment-7151659336).

The imported complete component is pinned at
060bbb817a775fdffec43e2393f6dc53f626bba1. Its accepted scope and
immutable-source comparison are recorded separately in
[accepted40_and_dependency_audit.md](accepted40_and_dependency_audit.md).
I checked the new argument against the actual strong-input assignment
and complete overlap/forest assembly, rather than assuming that a
change of a displayed final constant is sufficient.

## 1. The changed quantity is exactly the attached global charge

The input retains its complete GOOD norm, fine fermion radius, original
source radii, support exponent and evenness in the combined algebra.
Only its separate global envelope changes to

\[
 B_0+B_2/g^2+B_{\log}(1+\log(1/g))^4.
\]

An interaction atom meeting an original bad cell is assigned using its
whole original support. Summing the fine rooted norm over its 81 fine
anchors gives exactly the factor 81. Thus the complete ordered
exponential contributes \(81B_2|D|/g^2\), with the scalar coefficient
and all fermionic/source terms retained.

No part of this interaction is added to the reference Hessian or the
Gaussian precision matrices. Their cut gap, strong rank, weak trace
budget, covariance, inverse and source-shift constants therefore remain
those of the proved component. The global exponential can be large
before its rough-field charge is attached; the original proof performs
the fermionic forest with that charge still present. Its derivative
and overlap estimates do not require an uncharged small global
interaction. Consequently there is no hidden covariance or GOOD
assumption beyond those explicitly retained in the new statement.

Multiplication with the original compact charge leaves exactly

\[
 b_R^{\mathrm{rem}}=b_R-81B_2
                  =\frac{hr^2}{2\pi^2}-81B_2.
\]

The strict positivity condition is therefore

\[
                         0\le B_2<\frac{hr^2}{162\pi^2}.
\]

The final angle must be chosen after every original compensator
reduction and before this condition is imposed. The proof uses that
order. A later reduction of the angle would require checking the
condition again.

## 2. Logarithmic growth, animals and the coupling threshold

Write \(t=\log(1/g)\), as in the proof. The additional global charge
is precisely \(81B_{\log}(1+t)^4|D|\). It is paid by adding
\(81B_{\log}\) to the original collar constant \(C_R\), with its
fixed interaction cap replaced by \(B_0\). No factor of the enlarged
collar cardinality multiplies this new term: interaction atoms are
assigned at their original bad-cell incidence.

The displayed collar and animal bounds then give equation (12).
The constants in the next step check exactly:

\[
 (1+t)^4\le16t^4,\qquad
 e^t\ge\frac{t^4}{4!},\qquad
                       16\cdot4!=384.
\]

The threshold in equation (14) makes
\(e^t\ge768C_R^{\mathrm{new}}/b_R^{\mathrm{rem}}\).
Hence the positive losses use at most
\(b_R^{\mathrm{rem}}/(2g^2)\), yielding equation (15).
Since the original target satisfies \(\epsilon_{\mathrm P}\le1\),
\(S_{256a}\ge1\) and the collar degree satisfies \(\Delta(g)\ge1\),
that equation implies a geometric denominator at least one half and
the complete rooted bound

\[
 R_{\mathrm{bad}}^{\mathrm{new}}(g)
 \le\frac{\epsilon_{\mathrm P}}9
                         e^{-b_R^{\mathrm{rem}}/(2g^2)}.
\]

The remaining coupling restrictions are unchanged: they pay the full
centered tail and original auxiliary hard tests. The GOOD input bound
still supplies the same one-ninth primitive budget. The nine-family
sum is therefore valid with precisely this substituted bad-family
charge.

## 3. Complete normalized source conclusion

Both support regroupings and the complete Majorana forest retain their
original constants. Their marked derivative costs \(64A_f\); the
Gaussian logarithm derivative costs \(\sigma/(2u_0)\). Their product
with the preceding bound is

\[
 \frac{32\sigma A_f\epsilon_{\mathrm P}}{9u_0}
       e^{-(b_R-81B_2)/(2g^2)}
 \le\frac{4\sigma}{9}e^{-(b_R-81B_2)/(2g^2)}.
\]

This includes the scalar body and all source/contact/saturation
coefficients. The reference and physical integral are unchanged, so
the same zero-free normalized logarithm and exponentiated
full-to-GOOD identity apply.

For the displayed half-reserve choice,

\[
 B_2\le\frac{hr^2}{324\pi^2}
 \quad\Longrightarrow\quad
 b_R-81B_2\ge\frac{hr^2}{4\pi^2},
\]

which gives exactly the exponent
\(-hr^2/(8\pi^2g^2)\) in equation (20).
There is no claim of suppression when the strict positive margin
vanishes. Taking \(B_0\) at least the original cap preserves the
original explicitly nonempty input class; the enlargement permits
additional inputs only when both of its stated norms are verified.

## 4. The GOOD limitation is necessary

For a fixed analytic compensator \(R\), homogeneity gives

\[
                    \|R/g^2\|_{\rm GOOD}
                         =g^{-2}\|R\|_{\rm GOOD}.
\]

Thus the new global allowance alone does not admit a nonzero fixed
classical mismatch on the fixed GOOD domain. The exact threshold
and the zero-budget case in equation (21) are correct. A rough
contribution may satisfy the enlarged global estimate while its
GOOD portion requires separate matching or an energy estimate.
The theorem states that distinction explicitly.

It also does not improve the retained radius two to the next fine
radius, prove an actual classical compensation estimate, construct a
critical mass root or bound a physical signed normalization ratio.
Those are genuine remaining obligations, not consequences of the
changed exponential rate.

## Verdict

**Accepted at its stated conditional input-class scope.** The changed
coefficient, logarithmic charge, parameter order, coupling threshold,
full-source conclusion and GOOD nonimplication all check. It is a
quantitative enlargement of the complete compact-component domain.
It does not establish C15 or award new milestone credit. No finite
numerical experiment was used as a substitute for this analytic review.
