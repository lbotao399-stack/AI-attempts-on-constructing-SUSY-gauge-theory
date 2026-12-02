# Independent source and finite-prefix audit

Human operator: Li Botao. Reviewer: independent OpenAI ChatGPT, GPT-6 Astra Pro, research agent `rg_closure`. Reviewed [wide_negative_thermal_comparator.md](wide_negative_thermal_comparator.md) and [verify_wide_negative_thermal.py](verify_wide_negative_thermal.py). This audit covers normalization, the original two-spin identity, source equivalence, temporal factors, the zero mode and the interval implementation. The analytic-tail review is separate and belongs to `score_audit`.

Implementation receipt: the reviewed `verify_wide_negative_thermal.py` has SHA-256 `aa7d0f68856d91d7c51407b716727946ce3e4b900ff75499b359ed4612376f25`.

## Original signed-vacuum normalization

Fetched and checked the exact original [positive_mass_spin_order.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md). Its rows are divided by the signed vacuum. In the notation already fixed there and in the comparator,

\[
 \begin{aligned}
 c_1&=p_+-p_-,&c_2&=p_++p_-,\\
 \tau_1&=\partial Q_++\partial Q_-,&
 \tau_2&=\partial Q_+-\partial Q_-,\\
 s_1&=\partial c_2-2\tau_1,&s_2&=\partial c_1-2\tau_2.
 \end{aligned}
\]

Consequently the exact original products satisfy

\[
 \begin{aligned}
 P/Z_N^2
 &=s_2\tau_1-s_1\tau_2\\
 &=2(\partial p_+\partial Q_--\partial p_-\partial Q_+),\\
 \widehat\delta/Z_N^2
 &=c_1\tau_2-c_2\tau_1\\
 &=-2(p_+\partial Q_-+p_-\partial Q_+).
 \end{aligned}
\]

This verifies the factor two, the sign order, and the signed-vacuum square in section 6. Dividing each row by its own positive complete norm gives exactly the displayed real matrix determinant. Products remain products of separately integrated rows.

## Complete thermal source formula

The proposed code agrees term for term with equations (1)–(2) of [finite_thermal_critical_mass.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8acf787e26b8e7dd12e973d5f33c1361e8da886e/n1/research/openai_november_reproduction_20261201/majorana_elimination/finite_thermal_critical_mass.md). Every nonzero spatial momentum retains all four choices of fermion and photon directions. Its common divisor is

\[
 4A\sinh\omega(1+e^{-NE_{\rm f}})(1-e^{-N\omega}),
\]

the full-current weight is

\[
 E(1-f\sigma x)+B(1+f\sigma x)+2fgC,
\]

the electric–full weight is

\[
 E(1-f\sigma x)+fgC,
\]

and the centered multiplier is exactly

\[
 -\sinh(fE_{\rm f}+g\omega).
\]

At zero spatial momentum the code retains the original electric Fourier coefficient, with

\[
 p_+(0)=\frac{6\,2^{-t}}{N^4(1+2^{-N})},\qquad
 p_-(0)=\frac{6\,2^{-(N-t)}}{N^4(1+2^{-N})}.
\]

The derivative multipliers are respectively \(-3/4\) and \(+3/4\). The code drops the common \(N^{-3}\) from **every** row; its zero-mode divisor is accordingly \(N\), while the analytic formulas have \(N^4\). The common factor cancels in every reported matrix entry. The photon constant-potential omission is the existing comparator convention. The temporal electric contact has support only at separation zero and its first neighbors; the tested clocks and shifted clocks are disjoint from it for every stated period.

The source's pole formulas extend algebraically to the new mass because \(A\ge1/2\), \(E_{\rm f}\ge\log2>0\), and \(\omega>0\) for nonzero spatial momentum. No small-cap asymptotic theorem is needed for this extension.

The folded derivative rows give

\[
 \begin{aligned}
 \partial p_+&=-A_E-A_B+L_E-L_B,\\
 \partial p_-&=-A_E-A_B-L_E+L_B,\\
 \partial Q_+&=-A_E+L_E,\\
 \partial Q_-&=-A_E-L_E.
 \end{aligned}
\]

Direct expansion therefore gives exactly

\[
 P=4(A_B L_E+A_E L_B).
\]

## Exact finite-prefix algorithm

The permutation multiplicity times the independent sign multiplicities reproduces every spatial momentum. A Nyquist coordinate has one sign when the period is even. An exact integer check confirmed that the sum of these multiplicities equals \(N^3\) for every stated prefix period.

The interval code uses outward integer floor and ceiling for each product and reciprocal. Its reciprocal ordering is valid on either side of zero; the domain excludes intervals crossing zero. Integer square-root floor/ceiling bound both endpoints. Integer powers are formed by interval multiplication, so repeated dependencies can only widen an enclosure.

Machin's formula uses two alternating arctangent remainders with their correct signs. The sine polynomial ends at its negative term of index 39, so its remaining error lies between zero and the positive term of index 40. The true argument lies in the first quadrant; evaluating the polynomial and remainder with intervals encloses the true value. All thermal exponentials are computed from the exact algebraic pole root followed by integer powers. No decimal rounding enters an asserted sign.

As an additional source-equivalence check, the existing pinned full thermal replay at 70 decimal-digit interval precision was evaluated at \(N=36,m=-1/2\). All four of its normalized matrix intervals were strictly contained in the new exact dyadic enclosures. The new outward decimal readings, with denominator \(10^{12}\), were

\[
 \begin{pmatrix}
 [-1156807794056,-1156807794055]&[-980678563426,-980678563425]\\
 [-1213043409640,-1213043409639]&[-210814214711,-210814214710]
 \end{pmatrix}/10^{12}.
\]

This cross-check is supplementary; the new rational certificate itself supplies the finite-period inequalities.

## Result and scope

No source, spin, signed-vacuum, thermal-arc, zero-mode, or finite-prefix interval error was found. The strict determinant and Frobenius inequalities imply the stated finite-prefix singular-value lower bound by the exact product of the two singular values. The matrix-distance condition in section 6 correctly preserves the determinant sign along a straight segment.

This verifies the free full-source comparator within the stated review scope. The auxiliary finite interval \([-1/2,m_N^+]\) is supplied separately by the comparator's explicitly cited positive-partition and finite-source theorems for \(m>-1\); this source audit does not re-prove that interval lemma. The actual current comparison, the interacting negative numerator, critical-mass and full source-domain compatibility, and any score increment remain unproved by this review. No remote files were changed by this review.
