# Independent review of the real-axis pressure corollary

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/qcd_transfer`.
Human operator: Li Botao. Date: 2026-12-01.

Reviewed item: equations (20)–(24) and their stated assumptions in
`critical_pressure_transfer.md`, authored by `/root/construction_review`.
The coordinating `/root` agent suggested this corollary; the present
check is independent of that suggestion. Review of the preceding
complex-analytic theorem is outside this bounded review.

Document SHA256 at review:
`faed54caec84891366846b0853094e8e008a86f562a07f64fa40f9ef2b46baf0`.

SHA256 of the passage beginning “A real-parameter alternative can avoid
(4).” and ending immediately before “The present note establishes only
the conditional calculation”:
`994d6fb6c9f3e72e76e9844c080701068c654ec9de040102fb019283efd505c2`.

## Verdict

The conditional real-axis calculation is correct. The pressure and
complete local-source exponents are exactly two times the displayed
coarse-volume budget. No complex zero-free hypothesis is used in this
corollary. Its real-axis response and complete-density estimates remain
physical supplier assumptions, not consequences of the calculation.

## Calculation checked

Use precisely the donor notation and assumptions in the authored note:
positive upper cost \(U_i\), positive relative center budget \(L_i\),
\(A\ge0\), coarse side \(c\), and a positive real extracted partition
\(Z_i/Y_i\) along the real interval between zero and the prescribed
\(x_*\). The differentiability and integrability required in equation
(20) hold in the stated analytic mass chart. Equivalently, absolute
continuity of the displayed real logarithm and its stated derivative
would suffice.

Taking the derivative of the real logarithm gives exactly

\[
 \partial_x\log(Z_i/Y_i)
 =\frac{\partial_xZ_i}{Z_i}
  -\frac{\partial_xY_i}{Y_i}.
\]

The assumption on the absolute value of its **integral** implies

\[
 \log\frac{Z_i(x_*)/Y_i(x_*)}{Z_i(0)/Y_i(0)}
 \ge-Ac.\operatorname{val}^{4}.
\]

It is not necessary to assume an upper bound on the integral of the
absolute derivative. The orientation of the interval causes no issue
when \(x_*<0\), because the assumed absolute value includes that
orientation. Exponentiation, the center floor, and
\(L_i\ge e^{-Ac.\operatorname{val}^{4}}\) give

\[
 \frac{Z_i(x_*)}{Y_i(x_*)}
 \ge U_iL_i e^{-Ac.\operatorname{val}^{4}}
 \ge U_i e^{-2Ac.\operatorname{val}^{4}}.
\]

The complete-density upper bound at this same parameter and with this
same scalar convention then yields

\[
 \operatorname{Stated}(X_i)
 \le\frac{U_i}{U_i e^{-2Ac.\operatorname{val}^{4}}}
 =e^{2Ac.\operatorname{val}^{4}}
 =\operatorname{Globe.expo}(-2A,c).
\]

The numerator and denominator refer to the same actual density. There
is no change to an absolute-Pfaffian denominator, and no redefinition of
the accumulated scalar. Since \(A\ge0\), the absolute value in the
donor's `quota` converts the argument \(-2A\) to exactly \(2A\).
At its specified \(J.J=4\),

\[
 \operatorname{longM}(J)=40(4+3)=280,
 \qquad2(r+2\operatorname{longM}(J))=2r+1120.
\]

Under the separately stated `Healing`, continuity, normalization,
geometry, complete-source and support assumptions, `Bank.planetary`
therefore gives exactly

\[
 |\operatorname{Tide.fresh}(X_i,x)|
 \le e^{2A(2r+1120)^4}w.
\]

The two required physical estimates are the accumulated-scalar-subtracted
mass response and the full-density norm bound on the original Ward-tuned
history. The existing unextracted mass derivative bound pays the original
fine volume and does not prove these coarse-volume assumptions. Likewise,
temporal reflection alone does not establish the donor's full `Healing`
interface. No criterion closure or score change follows from the
conditional corollary alone.

No additional numerical fixture or test was needed for this exact
logarithmic calculation.
