# Exact slow history in the full classical Hessian

Human operator: Li Botao. AI author: ChatGPT GPT-6 Astra Pro,
agent quartic_reference_review. Date: 24 November 2026
(America/Los_Angeles). Issue 68. Companion to
[full_history_hessian.md](full_history_hessian.md).

This is an explicit test vector for the complete independent-coordinate
Hessian in that note. The Hessian itself retains all gauge directions,
colors, spatial modes and holonomies from its invertible forest
coordinate description. Evaluating one Rayleigh quotient does not
replace the operator by the family used to construct the vector.

## 1. A periodic real history with every residual zero

Let \(L=3^j\), and take the finest period equal to L in all four
directions. The terminal lattice has period one in all directions.
Use the existing Pauli normalization: a Hermitian tangent
\(A=\sum_a A^a\sigma_a/2\) has square norm \(2\operatorname{Tr}A^2\).
Start with the complete link tangent
\[
 A_{0,1}(x)=\frac1{2L}
 \left[
 \cos(2\pi x_0/L)\sigma_1+
 \sin(2\pi x_0/L)\sigma_2
 \right],\qquad
 A_{0,\mu}(x)=0\quad(\mu\ne1).                    \tag{1}
\]
This is a real two-color tangent. Its matrices at neighboring sites
do not commute:
\[
 [A_{0,1}(x),A_{0,1}(x+\widehat0)]
 =\frac{i\sin(2\pi/L)}{2L^2}\sigma_3\ne0.          \tag{2}
\]
No component of the full operator is removed.

For a link field depending only on \(x_0\), with possibly nonzero
directions 0 and 1, direct summation of all 81 root–line–root paths
gives the exact complete linear mean
\[
 \begin{split}
 (BA)_1(X)
 &=\sum_{r=0}^2 A_1(3X_0+r),\\
 (BA)_0(X)
 &=\sum_{r=0}^2 A_0(3X_0+r)
   +\frac13\sum_{r=0}^2
     [A_1(3X_0+r)-A_1(3X_0+3+r)],\\
 (BA)_2&=(BA)_3=0.
 \end{split}                                                   \tag{3}
\]
The second term in the longitudinal mean is retained. It is the
contribution of the actual endpoint connectors.

Define every subsequent tangent by the actual operation
\(A_{i+1}=BA_i\). All residuals \(r_{i+1}\) are therefore zero.
To evaluate these real fields exactly, encode their two real Pauli
coefficients by one complex number. This is only an isometry used for
arithmetic. With \(z=e^{2\pi i/L}\), the transverse amplitude at level i is
\[
 \frac1L\sum_{r=0}^{3^i-1}z^r.
\]
Its site dependence is \(z^{3^i x_0}\). The longitudinal amplitude
at that level is exactly
\[
 \frac1{3L}
 \left(\sum_{r=0}^{3^i-1}z^r\right)
 \left(\sum_{s=1}^i(1-z^{3^s})\right).             \tag{4}
\]
For the induction, at local phase \(\zeta=z^{3^i}\) write
\(P=1+\zeta+\zeta^2\). Equation (3) sends transverse and longitudinal
amplitudes \(a,c\) to
\[
            aP,\qquad cP+\frac a3(1-\zeta^3)P .
\]
This proves (4), including its initial value zero.

At level j,
\[
 \sum_{r=0}^{L-1}z^r=0.
\]
Both amplitudes in (4) therefore vanish. The terminal tangent is
exactly zero in every direction. The entire history is an allowed
internal variation on the fixed identity terminal fiber.

Only the 01 plaquette orientation has nonzero linear curvature.
The longitudinal tangent depends only on \(x_0\), so it adds no
plaquette curl. Equation (1) gives the exact initial energy
\[
 \|dA_0\|_2^2
 =L^4\,\frac{|z-1|^2}{L^2}
 =4L^2\sin^2(\pi/L).
\]
With every residual zero,
\[
                    w^THw=4L^2\sin^2(\pi/L).     \tag{5}
\]

## 2. Exact physical forest coordinates of one block

Consider a level with local phase \(\zeta\), transverse amplitude a,
and arbitrary longitudinal amplitude c. Its fine block has offsets
\(r\in\{0,1,2\}^4\). The increasing-coordinate forest path from the
block root has the exact linear tangent
\[
      c\sum_{s=0}^{r_0-1}\zeta^s+r_1a\zeta^{r_0}. \tag{6}
\]
Subtract its endpoint difference from each fine link and then subtract
the prescribed staircase of the full mean (3). This is exactly the
source's relative nonforest coordinate. The longitudinal amplitude c
cancels from every relative link.

In complex arithmetic for the two real colors, the nonzero entries are
\[
 \begin{array}{ll}
 w_0=-r_1a(\zeta-1)\zeta^{r_0},
       &r_0=0,1,\\[2mm]
 w_0=a(\zeta-1)\bigl(P^2/3-r_1\zeta^2\bigr),
       &r_0=2,\\[2mm]
 w_1=a(3\zeta^{r_0}-P),
       &r_1=2 .
 \end{array}                                                   \tag{7}
\]
All direction-1 entries with \(r_1<2\), and all direction-2 and
direction-3 entries, are zero for this particular vector.
Every forest entry is zero, as required. On the full block there are
324 links, 80 forest links and 244 independent nonforest links.
The other zero entries in (7) are retained coordinates with zero value.

Parent forest transformations lift constantly on child cells and
conjugate these relative coordinates. At the identity their linear
values are unchanged. Thus (7) gives the same full coordinate square
norm in the compatible nested forest frame.

Put \(x=|\zeta-1|^2=2-\zeta-\zeta^{-1}\) in the following numerical
polynomial only. Since \(P=\zeta(3-x)\), summing all offsets in (7)
gives
\[
 \begin{split}
 \sum_{\rm block}|w_0|^2
 &=9|a|^2x
       \left[\frac{(3-x)^4}{3}-2(3-x)^2+15\right],\\
 \sum_{\rm block}|w_1|^2
 &=27|a|^2[9-(3-x)^2],\\
 \sum_{\rm block}|dA|^2&=81|a|^2x .
 \end{split}
\]
Therefore the exact ratio is
\[
 \boxed{\quad
 \frac{\sum_{\rm block}|w|^2}{\sum_{\rm block}|dA|^2}
 =\frac{x^4-12x^3+48x^2-81x+126}{27}.
 \quad}                                                       \tag{8}
\]
There is no small-momentum expansion in this formula.

The active periods are \(3^{j-i}\ge3\), so \(0<x\le3\).
The derivative of the numerator is
\[
 4x^3-36x^2+96x-81
 =4(x-2)^2(x-5)-1<0.
\]
The polynomial ratio in (8) is consequently between its exact endpoint
values:
\[
                      \frac83\le
 \frac{x^4-12x^3+48x^2-81x+126}{27}
                      \le\frac{14}{3}.            \tag{9}
\]

## 3. Complete all-depth Rayleigh quotient

At level i the period is \(n=3^{j-i}\), and the complete curvature
square sum follows from (4):
\[
 \frac{\|dA_i\|_2^2}{\|dA_0\|_2^2}
 =\left[
 \frac{n\sin(\pi/n)}{L\sin(\pi/L)}
 \right]^4.                                      \tag{10}
\]
Both factors of the fourth power are necessary: the three-link mean
and the curvature difference each contribute a sine factor, while
the four-dimensional site count contributes the fourth scale power.

Combining (8)–(10), the exact full Rayleigh quotient is the reciprocal of
\[
 \sum_{m=1}^j
 \frac{
 [4\sin^2(\pi/3^m)]^4
 -12[4\sin^2(\pi/3^m)]^3
 +48[4\sin^2(\pi/3^m)]^2
 -81[4\sin^2(\pi/3^m)]+126}{27}
 \left[
 \frac{3^m\sin(\pi/3^m)}{3^j\sin(\pi/3^j)}
 \right]^4 .                                      \tag{11}
\]
Every level occurs exactly once.

The function \(\sin t/t\) decreases on \(0<t<\pi\):
its derivative has numerator \(t\cos t-\sin t\), whose derivative
is \(-t\sin t<0\) and whose limit at zero is zero.
For \(3\le n\le L\), this proves
\[
 \frac{3\sqrt3}{2\pi}
 \le\frac{n\sin(\pi/n)}{L\sin(\pi/L)}
 \le1 .
\]
Its fourth power has lower bound \(729/(16\pi^4)\). Inserting this
and (9) into the complete sum (11) gives
\[
 \boxed{\quad
 \frac{3}{14j}
 \le\frac{w^THw}{\|w\|_2^2}
 \le\frac{2\pi^4}{243j}.
 \quad}                                                       \tag{12}
\]
At depth one, (5) and (8) give separately
\[
              w^THw=27,\qquad \|w\|_2^2=72,\qquad
              \frac{w^THw}{\|w\|_2^2}=\frac38.     \tag{13}
\]

For completeness, \(3^m\sin(\pi/3^m)\) tends to pi, and the polynomial
in (8) tends to \(14/3\). The arithmetic mean of the j summands in
(11), after extracting its common denominator, therefore tends to
\(14/3\). This yields the exact scaled limit
\[
           \lim_{j\to\infty}j\,\frac{w^THw}{\|w\|_2^2}
                       =\frac3{14}.              \tag{14}
\]
The variational characterization of the smallest eigenvalue gives
the upper half of the full-operator estimate (12) in the companion note.
It does not require the test vector to be an eigenvector.

## 4. What the finite program verifies

verify_history_hessian.py independently constructs the 324 original
linear path words and their means, then obtains the 324 relative links
by the actual forest frame and staircase subtraction. It verifies
all 80 forest zeros, all 486 plaquette curls, cancellation of the
arbitrary longitudinal amplitude, and the complete Laurent-polynomial
identity (8).

The same program iterates the two actual amplitudes and reduces them
modulo the exact cyclotomic polynomial for \(3^j\) at depths one
through six. Both terminal amplitudes vanish exactly. The finite
calculation uses rational algebra only.

The all-depth conclusion is the derivation above. The computation
does not assert that this nonlinear family is stationary, and it
does not certify a nonlinear minimizer or a uniform analytic chart.

