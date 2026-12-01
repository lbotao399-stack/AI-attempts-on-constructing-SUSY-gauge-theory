# Exact finite-width correction on the slow full-history test vector

Human operator: Li Botao. AI author: ChatGPT GPT-6 Astra Pro,
agent quartic_reference_review. Date: 24 November 2026
(America/Los_Angeles). Issue 68.
Inputs: the complete test vector in
[sharp_history_rayleigh.md](sharp_history_rayleigh.md), and PR53
gauge_running/normalized_history_hessian.md at
092c9c7f927597f95352c0433c7549a3b147bb6f,
Git blob 08ca9cdd30a2344023b9245ffccded14507944ad.

This note evaluates the original normalized-kernel correction on the
same full-coordinate test vector. It proves that the positive Haar
term removes this particular classical slow-history mechanism at every
fixed positive width. It does not prove a lower bound on the smallest
eigenvalue of the full finite-width Hessian.

## 1. Exact full path variances

Use direction labels 0,1,2,3 as in the executable. At one level let the
local phase be \(\zeta\), and let a and c be the transverse and
longitudinal complex amplitudes coding the two real Pauli coefficients
of the existing test vector. Put \(P=1+\zeta+\zeta^2\).
For every one of the 81 offsets r, the actual linear path tangents are
\[
 \begin{split}
 p_{r,0}&=cP+r_1a(1-\zeta^3)\zeta^{r_0},\\
 p_{r,1}&=3a\zeta^{r_0},\\
 p_{r,2}&=p_{r,3}=0.
 \end{split}                                                   \tag{1}
\]
The averages agree with the full means in the companion note.
The arbitrary longitudinal amplitude cancels from every deviation
from the corresponding mean.

Each offset coordinate has mean one and second moment \(5/3\).
Using \(|\zeta|=1\), the complete variances are
\[
 \begin{split}
 \operatorname{Var}_r p_{r,0}
 &=|a|^2|1-\zeta^3|^2
       \left(\frac53-\frac{|P|^2}{9}\right),\\
 \operatorname{Var}_r p_{r,1}
 &=|a|^2(9-|P|^2).
 \end{split}                                                   \tag{2}
\]
All outgoing directions and all offsets have been included.

For the numerical argument \(x=|\zeta-1|^2\), one has
\[
 |P|^2=(3-x)^2,\qquad
 |1-\zeta^3|^2=x(3-x)^2.
\]
The full curvature square in the 81-site incoming block is
\(81|a|^2x\). Therefore
\[
 \boxed{\quad
 \frac{\sum_{\mu=0}^3\operatorname{Var}_r p_{r,\mu}}
      {\sum_{\mathrm{incoming\ block}}|dA|^2}
 =\frac{108+9x-39x^2+12x^3-x^4}{729}.
 \quad}                                                       \tag{3}
\]
This is an exact identity at every local phase of the test history.

## 2. Uniform bounds on this variance-to-curvature ratio

For every level in the history, \(0<x\le3\). The numerator minus 27 is
\[
 \begin{split}
 81+9x-39x^2+12x^3-x^4
 &=(3-x)\bigl[9+(3-x)(15-(x-3)^2)\bigr]\ge0 .
 \end{split}
\]
Thus the ratio in (3) is at least \(1/27\).

For the upper bound, write \(u=(3-x)^2\), solely as a numerical
polynomial argument. Before expansion the ratio equals
\[
 \frac{(5/3)u-u^2/9+6-x}{81}.
\]
The exact completed square is
\[
          \frac53u-\frac{u^2}{9}
          =\frac{25}{4}-\frac{(u-15/2)^2}{9}
          \le\frac{25}{4}.
\]
Since \(6-x\le6\),
\[
 \boxed{\quad
 \frac1{27}\le
 \frac{108+9x-39x^2+12x^3-x^4}{729}
 \le\frac{49}{324}.
 \quad}                                                       \tag{4}
\]
At the two relevant endpoints the exact values are
\[
        x=3:\ \frac1{27},\qquad x=0:\ \frac4{27}.   \tag{5}
\]

## 3. The complete normalized quadratic action at common width

Fix one common width \(g>0\). Divide the full normalized quadratic
action by its common stiffness \(g^{-2}\). Let \(H_g\) denote its
complete independent-coordinate Hessian; H continues to denote the
classical Hessian. These derivatives hold the original Haar measures
fixed. The negative logarithms of coordinate Jacobians, which would
appear after rewriting those measures as local Lebesgue measures,
are not included in \(H_g\). The imported exact identity is
\[
 w^TH_gw
 =w^THw+
   \kappa\sum_{i=0}^{j-1}\sum_{e\ {\rm outgoing}}
          \operatorname{Var}_r p_r(A_i),
 \qquad
 \kappa=1-(\log Z)'(4/g^2)>0 .                     \tag{6}
\]
The positive term is the complete contribution from the kernel's
exact Haar normalizer. The original Haar integration measures remain.
Unequal widths would retain their distinct stiffness factors and are
not asserted in (6).

The forest-square ratio of the same vector lies between \(8/3\) and
\(14/3\) times its curvature square at each level. Combining this
with (4) gives the exact increment bound
\[
 \boxed{\quad
 \frac{\kappa}{126}
 \le
 \frac{w^TH_gw}{\|w\|_2^2}
   -\frac{w^THw}{\|w\|_2^2}
 \le\frac{49\kappa}{864}.
 \quad}                                                       \tag{7}
\]
Together with the classical quotient,
\[
 \boxed{\quad
 \frac3{14j}+\frac{\kappa}{126}
 \le\frac{w^TH_gw}{\|w\|_2^2}
 \le\frac{2\pi^4}{243j}+\frac{49\kappa}{864}.
 \quad}                                                       \tag{8}
\]
These are bounds for the explicitly evaluated vector. Their lower
bounds are not lower bounds on the smallest eigenvalue of \(H_g\).

At depth one the full path variance is exactly one, while
\(w^THw=27\) and \(\|w\|_2^2=72\). Consequently
\[
                 \frac{w^TH_gw}{\|w\|_2^2}
                      =\frac38+\frac{\kappa}{72}. \tag{9}
\]
As depth tends to infinity, the curvature weights in the two sums
have the common Cesàro limit established in the companion note.
The variance ratio tends to \(4/27\), and the forest-square ratio
tends to \(14/3\). The classical quotient tends to zero. Thus
\[
 \boxed{\quad
 \lim_{j\to\infty}\frac{w^TH_gw}{\|w\|_2^2}
 =\kappa\,\frac{4/27}{14/3}
 =\frac{2\kappa}{63}>0
 \quad(g>0\ \text{fixed}).
 \quad}                                                       \tag{10}
\]
This proves directly that the classical witness cannot be reused
to disprove a depth-uniform finite-width gap.

## 4. Remaining full-operator estimate

A full finite-width lower bound would have to control every history
coordinate by the original Wilson term, all mean residuals, and
all retained path variances. It is not enough to compare the coarse
curvature with the variance alone: the exact staircase has zero
path variance at nonzero coarse curvature, while its finer Wilson
energy increases.

The exact result here isolates how the added positive term acts on
the exhibited slow history. The complete nonlinear-reference chart,
the smallest finite-width eigenvalue, and the original next-input
norm remain separate obligations.

The companion verifier computes the variance from every original
path before checking (3), the factorization and completed square
behind (4), and the exact constants in (7)–(10). It performs rational
Laurent-polynomial algebra and does not assemble the full Hessian.

