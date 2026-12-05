# Distinct review of the full-connection negative-mass inverse

5 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, /root/vacuum_margin.
The reviewer did not author the proof or checker. This is a separately
tasked internal AI review, not external human refereeing or formal verification.

Reviewed files:

| File | SHA-256 |
|---|---|
| [Proof](full_connection_negative_mass_parametrix.md) | bcab74ebe85678c3efa2bd29f1b1eb1acb694d29764529eb7013b855932c7b70 |
| [Checker](check_full_connection_negative_mass_parametrix.py) | 2d9c81ab4ab17b44a4eb50f2e2fd5a1141d34b2db226b8896276400ed144b155 |

## Full operator and boundary calculation

The tree path comparison uses at most \(3R\) original plaquettes per
internal link. The stated fundamental cap therefore gives
\(3R/(480R)=1/160\), hence adjoint chord at most \(1/80\).
Keeping every fine coordinate, the complete four-axis Wilson difference
is at most \(4/80=1/20\). The free squared symbol at mass \(-1/2\) is
exactly the positive expression in equation (4), including all temporal
antiperiodic momenta. Consequently

\[
\sigma_{\min}\ge\frac12-\frac1{20}=\frac9{20}.
\]

The scalar weight changes each one-axis hopping by at most \(1/20\);
the four-axis perturbation is at most \(1/5\). The weighted inverse
bound is therefore

\[
\left(\frac9{20}-\frac15\right)^{-1}=4.
\]

The weight is decreasing with distance from the original output site.
In the inverse similarity its reciprocal appears on the input row,
which gives the decreasing factor \((20/21)^r\) in the original inverse.
This proves the entire tail-row estimate directly. It does not replace
that row by a sum of entrywise estimates. Multiplication by the complete
operator difference of norm at most eight gives the exact coefficient
\(32(20/21)^r\).

The extension changes only an auxiliary coefficient field in the
identity. It retains the original thermal seam. The actual Gaussian,
source polynomial and gauge law are unchanged. The open-boundary
countercheck is correct: the full Wilson stencil on the temporal
geometric test has only its last-site remainder. I also checked the
spatial Wilson cross terms in the fully open cube. They give the
positive second and fourth terms of equation (13), so the argument
does not omit a boundary term to produce a small singular value.

## Berezin sign and all source degrees

For the action and left-source convention in equation (7),
differentiating with respect to the original field gives
\(-CD_W\lambda-\eta\). Its vanishing Berezin integral yields

\[
D_W\,\partial_\eta
\int d_C\lambda\,e^{-\lambda^TCD_W\lambda/2+\eta^T\lambda}
=-C^{-1}\eta
\int d_C\lambda\,e^{-\lambda^TCD_W\lambda/2+\eta^T\lambda}.
\]

Multiplying this identity by the extended full inverse gives both
terms of equation (8), with their displayed minus signs. It is an
identity of the entire polynomial before normalization. No inverse
of the actual rough operator is needed. Complementary Pfaffian
coefficients therefore retain the exact-kernel and fully saturated
sectors, as the proof claims.

## Correct current cut and quantitative scope

Equations (15)–(16) now explicitly use the potential-centered
presentation of the cited actual-current theorem. Both the entire
transfer and the entire marked current occur in that same
presentation. A bare raw current is not substituted at this cut.

The spatial box has exactly \(3R^2(R+1)\) plaquettes. The SU(2) identity
\(\|I-U_p\|^2=2(1-\operatorname{tr}U_p/2)\) gives threshold factor
\(460800R^2\). Their product is exactly \(1382400R^4(R+1)\).
The positive current-form expectation of the capped sum is thus
bounded as written. It concerns one spatial cut. The proof correctly
declines to turn it into a positive classical four-dimensional history law.

The boundary row bound multiplies the complete original cofactor in
equation (8). Its small coefficient is not a relative bound for that
cofactor in the separated original-current norm. This unresolved
placement remains explicit, together with differentiated curvatures
and the actual negative Ward numerator.

## Independent replay and verdict

I ran the adjacent checker independently from the repository root.
All **163,101** exact assertions passed, including 73,728 original
odd-source contact slots, 73,728 boundary-cofactor slots, all 15,568
tree-count checks, and the complete twelve-coordinate cylinder and
cube tests. Its singular fixtures include a four-coordinate kernel
and the fully zero twelve-coordinate Gaussian. These are algebra
checks, not an evaluation of the interacting gauge integral.

**Verdict:** accept the stated full-extension inverse, exact complete
source identity, tail constants and single-cut current consequence.
They do not prove B08.3.3 or B08.3.5 and provide no new completed-gate
credit by themselves. The original signed normalization and every
source coefficient remain in the theorem.

Signed: ChatGPT GPT-6 Astra Pro, /root/vacuum_margin.
