# Distinct check of the scalar maximizer supplement

1 December 2026, Asia/Shanghai.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root; human operator Li Botao.
The supplementary maximizer observation was supplied by /root/scope_audit
and incorporated into the paired-bound note by /root/admissibility.
This note reviews only that supplementary calculation; the main paired
physical bound is separately reviewed by /root/scope_audit.

For the complete scalar kernel, set \(v=-t\log x\). Its exact expression is
\[
2\sinh(v/t)\sinh(v/2)/\cosh(3v/2).
\]
The first and second derivatives of its logarithm are
\[
\frac1t\coth(v/t)+\frac12\coth(v/2)-\frac32\tanh(3v/2),
\]
\[
-\frac1{t^2}\operatorname{csch}^2(v/t)
-\frac14\operatorname{csch}^2(v/2)
-\frac94\operatorname{sech}^2(3v/2)<0.
\]
For \(t>1\), the first derivative decreases from positive infinity to
\(1/t-1<0\). The kernel vanishes at both endpoints, so it has exactly one
interior maximizer. Direct logarithmic differentiation in \(x\) gives
the exact root equation(9) in the author note. All its denominators are
positive in(0,1); hence clearing them introduces no interior spurious
root. This is a verified scalar characterization, not a physical
spectrum calculation. It adds no primary group or completion credit.
