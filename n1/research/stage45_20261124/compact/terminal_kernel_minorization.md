# Exact terminal-kernel oscillation and Haar lower bound

**24 November 2026, Pacific date. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
compact agent. Parent: [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).**

This is a scalar statement for any positive incoming measure. It is not
an assertion of positivity of a signed critical Majorana measure. The
full normalized kernel is the original 81-path kernel in
[averaged_compact_block.md](../../stage35_followup_20261124/gauge/averaged_compact_block.md).
All original fine fields and all its denominators remain.

## 1. A bound before any integration

Let \(U\) denote the incoming compact variables, with any finite nonzero
positive measure. Its complete arithmetic path mean on an outgoing edge
is \(M_e(U)\); as an average of unitary matrices it obeys
\(\|M_e(U)\|\le1\).
At terminal width \(g>0\), the only factor of the normalized kernel
depending on the terminal link \(V_e\) is
\[
       \exp\!\left[\frac4{g^2}
                   \frac{\operatorname{Tr}(V_e^{-1}M_e(U))}{2}\right].
 \tag{1}
\]
The denominator depends on \(M_e(U)\), including its zero value, and
does not depend on \(V_e\).
The quaternion scalar product inequality gives, for any \(V_e,V'_e\),
\[
 \left|\frac{\operatorname{Tr}
               [(V_e^{-1}-{V'_e}^{-1})M_e(U)]}{2}\right|
                    \le\|V_e-V'_e\|.
 \tag{2}
\]
Multiplication over the actual outgoing edges therefore proves the
pointwise kernel ratio bounds
\[
 \exp\!\left[-\frac4{g^2}\sum_e\|V_e-V'_e\|\right]
 \le\frac{K(V\mid U)}{K(V'\mid U)}
 \le
 \exp\!\left[\frac4{g^2}\sum_e\|V_e-V'_e\|\right].
 \tag{3}
\]

## 2. Exact positive mixtures and normalization

Integrate (3) against the same incoming positive measure and retain its
complete scalar mass. For the resulting terminal density,
\[
 \left|\log\rho(V)-\log\rho(V')\right|
       \le\frac4{g^2}\sum_e\|V_e-V'_e\|
       \le\frac{32V_{\rm terminal}}{g^2}.
 \tag{4}
\]
Here \(V_{\rm terminal}\) is the number of terminal sites; the four
outgoing directions and \(\|V_e-V'_e\|\le2\) give the last constant.
This statement is independent of every previous depth, volume, kernel
width, and positive incoming weight. It also holds for the exact
positive correlated scalar reference obtained by any earlier sequence
of normalized gauge kernels.

Normalize the terminal density to have integral one against product
normalized Haar. Since the ratio of its maximum to minimum is bounded
by the last exponential in (4), its minimum is at least the inverse of
that exponential. Hence every measurable terminal event satisfies
\[
 \boxed{\displaystyle
 {\mathbb P}(E)\ge
       \exp[-32V_{\rm terminal}/g^2]\,\operatorname{Haar}(E).}
 \tag{5}
\]
This argument does not factor the actual correlated terminal measure.

## 3. An explicit full-link event

For the event that every terminal link has Pauli rotation angle at most
\(r\), with \(0<r\le\pi\), the exact one-link Haar mass is
\[
 \frac2\pi\int_0^{r/2}\sin^2u\,du
                =\frac{r-\sin r}{2\pi}
                \ge\frac{r^3}{3\pi^3}.
 \tag{6}
\]
The inequality uses \(\sin u\ge2u/\pi\) on \(0\le u\le\pi/2\).
It follows that
\[
 {\mathbb P}(E)\ge
 \exp[-32V_{\rm terminal}/g^2]
       \left(\frac{r-\sin r}{2\pi}\right)^{4V_{\rm terminal}}
 \ge
 \exp[-32V_{\rm terminal}/g^2]
       \left(\frac{r^3}{3\pi^3}\right)^{4V_{\rm terminal}}.
 \tag{7}
\]
No topological sector or complementary configuration has been removed:
this is the probability of a test event inside the full integral.

## 4. Limitation needed in the source application

At a fixed positive terminal auxiliary width, (5)--(7) are positive
and uniform in all earlier ultraviolet refinements. They do not give
a coupling-independent event probability as the terminal width tends
to zero. In particular a lower bound containing
\(\exp[-32V_{\rm terminal}/g^2]\) cannot, merely by decreasing \(g\),
absorb an independently bounded error proportional to a positive power
of \(g\). A source argument requiring that comparison must instead use
stronger information about its actual scalar reference, such as the
two-sided Wilson comparison proved separately in
[positive_reference_wilson_comparison.md](positive_reference_wilson_comparison.md).
