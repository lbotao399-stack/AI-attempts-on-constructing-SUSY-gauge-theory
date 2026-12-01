# N=42: certified limiting bare Ward mass and its actual convergence enclosure

**Scope.** The original compact thermal Wilson–Majorana full-probe fixed-bare root at N=42 only. Not a continuum limit, a terminal-coordinate trajectory or a practical g threshold. Pins: [original finite full-probe PR81 leading source at 43e9be57](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md#L42-L128), [original normalization and signed Ward contractions, 9e1e1902](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md#L26-L56), [leading matching](ward_gaussian_leading_match.md), [signed normalization](ward_vacuum_measure_matching.md), [full finite bare root and actual derivative budget](ward_N42_mass_slope_certificate.md).

Let t=14, \(J=[-1/2592,0]\). Keep the original gauge-periodic and thermal antiperiodic fermion regulator. Let \(a_j(m)\) be the original exact six PR81 leading coefficients scaled by \(N^4\) for c and \(N^5\) for the two genuinely differenced sinks, respectively (g² stripped). Write \(\mathcal H(a)=a_{s2}a_{\tau1}-a_{s1}a_{\tau2}\), \(\mathcal D(a)=a_{c1}a_{\tau2}-a_{c2}a_{\tau1}\). For actual normalized scaled channels \(C\), the same polynomials give the original mass \(F=\mathcal H(C)/(N\mathcal D(C))\).

## 1. Exact outward leading zero enclosure

The existing outward dual replay on the entire continuous J verifies \(\mathcal H(a)' > 290000\) and positive \(\mathcal D(a)\) there. The new endpoint certificate evaluates the complete finite thermal mode sums, with both temporal images and exact harmonic contribution, by rational Machin π and explicit Taylor outward enclosures as in the pinned earlier finite model. Neither a fit nor the floating root guess is a certificate. At the exact two rational masses it obtained:

| Endpoint | Exact bare m | Outward H sign |
|---|---:|---:|
| Lower | \(-265248771531794/10^{18}\) | \(\mathcal H(a)<-10^{-13}\) |
| Upper | \(-265248771531789/10^{18}\) | \(\mathcal H(a)>+10^{-13}\) |

The actual interval outputs are centered near −1.77780349211516e−13 and +1.55200252505007e−12, with positive D*>8176. This gives a rigorous strict bracket \((\ell,u)\) of width **5×10⁻¹⁸** for the unique leading zero \(m_\infty\) on J. In particular \(m_\infty\) is about −0.000265248771531793; the exact bracket contains values near \(42^4m_\infty\approx-825.373541380396\). The enclosure also confirms this leading finite-period zero is separated from \(m=0\); no N→∞ comparison is made.

An additional directed mean-value refinement evaluates H′ on that already-certified narrow bracket and forms ell−H(ell)/H′(bracket). It proves the tighter exact rational enclosure **(−265248771531793486119466621/10³⁰, −265248771531793486119466619/10³⁰)**, width 2×10⁻³⁰. In units of N⁴, the midpoint is about −825.373541380395664. This refinement does not require trusting the numerical midpoint or assuming zero residual at any displayed decimal.

Run (both optional rechecks included):

OPENBLAS_NUM_THREADS=1 python3 -I -B ward_N42_bare_limit_interval.py --check-strip --refine

The same executable checks a narrow actual polynomial-sensitivity cap for the four factors that enter \(\mathcal H(a)\): on the entire J their absolute maxima sum to <213 (direct interval output 212.820659461935…). This uses the outward dual values on one interval, not sampling.

## 2. Actual root-to-leading comparison in common units

On the accepted fixed-bare interval \(0<g\le g_1\) from the preceding mass-slope certificate, the unique actual transverse physical root \(m_*(g)\) exists in J. Use precisely its two analytic residual constants \(C_v^c,C_s^c\) (mass halo, also valid on real J) and \(L=\log(1/g)\). That earlier threshold gives \(L\ge10^5\max(C_v^c,C_s^c)\). In the original common leading units the remainders obey \(C_j=(a_j+E_j)/(1+E_Z)\), \(|E_j|\le C_s^c/L,\ |E_Z|\le C_v^c/L\), with \(|a_j|<203\). Define

$$
 \Delta(L)=\min\!\left\{\frac{204}{99999},
                 \frac{C_s^c+203 C_v^c}{L-C_v^c}\right\}.
$$

This is an exact outward sup bound on each \(C_j-a_j\) throughout J at g; the first cap follows from both residuals ≤1e−5, and the second is the explicit convergence term. In the original Ward numerator the value perturbation at any m in J obeys

$$
 |\mathcal H(C)-\mathcal H(a)|
 \le\big(|a_{s2}|+|a_{\tau1}|+|a_{s1}|+|a_{\tau2}|\big)\Delta+2\Delta^2
 <213\Delta+2\Delta^2 .
$$

At the actual root \(\mathcal H(C)=0\), while \(\mathcal H(a(m_\infty))=0\). The **leading** signed derivative floor, not a differentiated remainder, now gives the mass-value bound

$$
 |m_*(g)-m_\infty|
 \le B(L):=\frac{213\Delta(L)+2\Delta(L)^2}{290000}.
$$

Consequently \(m_*(g)\in J\cap[\ell-B(L),u+B(L)]\) at every g in the named range. This preserves the distinction between the very narrow leading interval and the wider finite-physical one. Even at the least favorable endpoint of the named range, exact substitution gives \(B(L)\le24140221/16110788890500<1.5\times10^{-6}\). No sign for the displacement is asserted. For a simpler uniform rate, use \(L\ge2 C_v^c,\ \Delta<0.003\), then

$$
 |m_*(g)-m_\infty|
 \le \frac{428(C_s^c+203 C_v^c)}{290000\,\log(1/g)}.
$$

This proves actual convergence to the certified leading negative bare mass in **one fixed thermal volume**. It is independent of integrating the prior log-coupling derivative bound, which need not have integrable absolute tail. No coefficient of the \(1/\log\) displacement is obtained: that would need the actual next signed source/normalizer term, not merely a uniform remainder. All statements about the actual root inherit the stated compact-chart/source/complement premises of the previous finite g certificate; the leading rational interval itself is independent of them.

Local artifacts only; no remote writes.
