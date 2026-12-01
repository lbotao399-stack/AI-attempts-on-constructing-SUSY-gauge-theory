# A depth-uniform full Hessian gap from the normalized-kernel variance

Human operator: Li Botao. AI author: ChatGPT GPT-6 Astra Pro,
agent quartic_reference_review. Date: 24 November 2026
(America/Los_Angeles). Issue 68, Wilson–Majorana C15 continuation.

This is a new full-operator theorem. It uses the actual normalized
81-path gauge kernel at one common positive width g, the Wilson action,
all independent forest coordinates, all colors and all flat holonomies.
It does not use the special Rayleigh vector of the companion notes.
A separate AI mathematical review is required.

## 1. Exact form and normalization

Use the tangent fields, full linear mean B, residuals
\(r_{i+1}=A_{i+1}-BA_i\), and independent relative coordinates w
from [full_history_hessian.md](full_history_hessian.md).
The center is the nested staircase of a flat terminal field, or its
compatible full gauge transform. Every fundamental plaquette is
identity, and each of the 81 paths at every transition equals the
outgoing center link. This kernel-compatible condition gives zero
classical transition cost at every level. Independently flat layers
with a nonzero mismatch are not asserted. The terminal tangent is
zero about this prescribed center; all compatible global holonomies
remain allowed.

Let \(H_g\) be the Hessian of
\[
                 S_W(U_0)+\sum_{i=0}^{j-1}\sum_e
                       V_g(U_{i+1,e},U_i)
\]
in those coordinates. The original Haar measures are held fixed.
Coordinate Jacobians from rewriting those measures as local Lebesgue
measures are not included in this definition. The Hessian of the
actual negative logarithm of the scalar weight is \(g^{-2}H_g\);
the common-path kernel constants have zero field derivatives.

The exact normalized-kernel identity imported from PR53 is
\[
 \boxed{\quad
 w^TH_gw
 =\|dA_0\|_2^2+\sum_{i=0}^{j-1}\|r_{i+1}\|_2^2
       +\kappa\sum_{i=0}^{j-1}\sum_e
                      \operatorname{Var}_r p_r(A_i),
 \qquad
 \kappa=1-(\log Z)'(4/g^2)>0 .
 \quad}                                                       \tag{1}
\]
The source is gauge_running/normalized_history_hessian.md,
Git blob 08ca9cdd30a2344023b9245ffccded14507944ad at
092c9c7f927597f95352c0433c7549a3b147bb6f. The later PR53
05fda723b741d38b10bd35a4e7535faa35cd4eb5 leaves this source unchanged.

Every norm is the original unnormalized Pauli square sum on the
indicated scale. The variance is the uniform mean over all 81
actual ordered paths. It is the kernel's Haar-normalizer correction,
with no change to a physical source or to the next-input norm.

The conclusion is
\[
 \boxed{\quad
 H_g\ge
 \frac{I}{3408\max\{22744849,17514/\kappa\}}
 =\min\left\{\frac1{77514445392},
             \frac{\kappa}{59687712}\right\}I.
 \quad}                                                       \tag{2}
\]
The constant is independent of depth, volume and flat holonomies.
It is allowed to depend on the common width through the exact positive
number \(\kappa\). In particular this does not contradict the
classical zero-width degeneration.

## 2. Complete flux average and its exact deficit

Work first in parallel frames on the integer cover. At a fixed
coarse plaquette p of orientation \(\mu<\nu\), rooted at \(3X\), the
sum of the four mean link tangents has the exact filling
\[
 (dBA)_p
 =\frac1{81}
   \sum_{r\in\{0,1,2\}^4}\sum_{s,t=0}^2
     (dA)_{\mu\nu}(3X+r+s\widehat\mu+t\widehat\nu).
                                                               \tag{3}
\]
The root connectors cancel before the nine-plaquette filling.
This is the original complete contour identity; no individual mean
path is substituted for the arithmetic average.

There are 729 fine plaquette occurrences, each of weight \(1/81\).
Thus the row sum is nine. Every fixed fine plaquette occurs in
exactly nine rows with multiplicity, each time with weight \(1/81\).
Indeed choose s and t; the four residues modulo three then determine r
and the coarse base X uniquely on each period quotient. The column
sum is \(1/9\).

For this paragraph, \(F_{p;r,s,t}\) denotes the specific fine curvature
occurrence in (3), transported into the same flat parallel frame.
Introduce the nonnegative row deficit
\[
 \operatorname{Deficit}_p
 =\frac19\sum_{r,s,t}
       \left\|F_{p;r,s,t}-\frac{(dBA)_p}{9}\right\|^2 .
                                                               \tag{4}
\]
This is a numerical quadratic expression, not another field.
Expansion and the exact row/column sums give
\[
 \begin{split}
 \operatorname{Deficit}_p
 &=\frac19\sum_{r,s,t}\|F_{p;r,s,t}\|^2-\|(dBA)_p\|^2,\\
 \sum_p\operatorname{Deficit}_p
 &=\|dA\|_2^2-\|dBA\|_2^2\ge0 .
 \end{split}                                                   \tag{5}
\]
All occurrences are retained before quotienting. If several cover
plaquettes coincide on a finite torus, each still has its original
multiplicity.

## 3. A three-plaquette strip detects the averaged curvature

Use the actual coarse edge in direction \(\mu\) at the same root X.
Both offsets 0 and \(\widehat\nu\) belong to its 81-path family.
Their exact tangent difference is
\[
 p_{\widehat\nu,\mu}(A)-p_{0,\mu}(A)
 =-\sum_{s=0}^2
       (dA)_{\mu\nu}(3X+s\widehat\mu).
                                                               \tag{6}
\]
These are precisely three of the occurrences in (3), with r=0 and
t=0. The sign is fixed by the positive \(\mu\nu\) plaquette
orientation. Only the norm of this exact identity is used below.

By (4), the sum of the three selected squared deviations from
\((dBA)_p/9\) is at most \(9\operatorname{Deficit}_p\).
Cauchy–Schwarz for their sum therefore gives
\[
 \left\|
 \sum_{s=0}^2(dA)_{\mu\nu}(3X+s\widehat\mu)
             -\frac{(dBA)_p}{3}\right\|^2
 \le27\operatorname{Deficit}_p .                 \tag{7}
\]
If two selected occurrences coincide on a quotient, their original
occurrence weights still appear in (4); this bound is unchanged.

The two selected path tangents obey
\[
 \begin{split}
 \|p_{\widehat\nu,\mu}-p_{0,\mu}\|^2
 &\le2\left[
    \|p_{\widehat\nu,\mu}-(BA)_\mu\|^2+
    \|p_{0,\mu}-(BA)_\mu\|^2\right]\\
 &\le162\,\operatorname{Var}_r p_{r,\mu}.
 \end{split}                                                   \tag{8}
\]
Combining (6)–(8) with the square inequality yields
\[
 \|(dBA)_p\|^2
 \le18\|p_{\widehat\nu,\mu}-p_{0,\mu}\|^2
       +486\operatorname{Deficit}_p
 \le2916\operatorname{Var}_r p_{r,\mu}
       +486\operatorname{Deficit}_p .
                                                               \tag{9}
\]
When summing the six positive orientations, a fixed outgoing edge
is chosen at most three times. Hence (5) and (9) give
\[
 \|dBA\|_2^2
 \le8748\sum_e\operatorname{Var}_r p_r
       +486[\|dA\|_2^2-\|dBA\|_2^2].
\]
Equivalently,
\[
 \boxed{\quad
 487\,\|dBA\|_2^2
 \le486\,\|dA\|_2^2+
       8748\sum_e\operatorname{Var}_r p_r .
 \quad}                                                       \tag{10}
\]
This is the required strict one-step dissipation inequality on the
entire tangent field space.

## 4. Every level, every residual and the exact sum

The full next field is \(A_{i+1}=BA_i+r_{i+1}\).
The complete plaquette coboundary has squared norm at most 24:
its absolute row sum is four and its absolute column sum is six.
Use Young's inequality with parameter \(1/972\):
\[
 \begin{split}
 \|dA_{i+1}\|_2^2
 &\le\frac{973}{972}\|dBA_i\|_2^2
              +973\|dr_{i+1}\|_2^2\\
 &\le\frac{973}{974}\|dA_i\|_2^2
     +\frac{8757}{487}\sum_e\operatorname{Var}_r p_r(A_i)
     +23352\|r_{i+1}\|_2^2 .
 \end{split}                                                   \tag{11}
\]
No terminal or intermediate field equation has been assumed.

Sum (11) over every \(0\le i<j\). The terminal curvature square is
nonnegative; on the fixed flat tangent fiber it is zero.
Since \(1-973/974=1/974\), the exact result is
\[
 \boxed{\quad
 \sum_{i=0}^{j-1}\|dA_i\|_2^2
 \le974\|dA_0\|_2^2+
    17514\sum_{i=0}^{j-1}\sum_e\operatorname{Var}_r p_r(A_i)
    +22744848\sum_{i=0}^{j-1}\|r_{i+1}\|_2^2 .
 \quad}                                                       \tag{12}
\]
The identities behind the constants are
\[
 974\frac{8757}{487}=17514,\qquad
 974\cdot23352=22744848 .
\]

The exact one-step forest estimate, already linearized with its Pauli
normalization in equation (6) of the companion note, is
\[
       \|w_i\|_2^2
       \le3408\,[\|dA_i\|_2^2+\|r_{i+1}\|_2^2].
\]
Summing it and using (12) proves
\[
 \begin{split}
 \|w\|_2^2\le3408\bigg[
 &974\|dA_0\|_2^2+
   17514\sum_{i,e}\operatorname{Var}_r p_r(A_i)\\
 &+22744849\sum_i\|r_{i+1}\|_2^2\bigg]\\
 &\le3408\max\{22744849,17514/\kappa\}\,w^TH_gw .
 \end{split}                                                   \tag{13}
\]
This establishes the full Hessian gap (2).

In particular,
\[
 \|H_g^{-1}\|_{2\to2}
 \le\max\{77514445392,59687712/\kappa\}.
                                                               \tag{14}
\]
For the Hessian of the actual negative log scalar weight,
multiply the inverse bound in (14) by \(g^2\).

The same pinned normalizer source gives, for \(t\ge64\),
\[
 \left|\kappa-\frac3{2t}\right|\le\frac{16}{t^2},
 \qquad t=4/g^2.
\]
Consequently at \(0<g\le1/4\),
\[
 \kappa\ge\frac3{2t}-\frac{16}{t^2}
        \ge\frac5{4t}=\frac{5g^2}{16}.             \tag{15}
\]
For the original, unrescaled Pauli coordinates this yields
\[
 \boxed{\quad
 \|(g^{-2}H_g)^{-1}\|_{2\to2}
 \le\max\left\{\frac{77514445392}{16},
                 \frac{59687712\cdot16}{5}\right\}
 =4844652837,
 \qquad 0<g\le\frac14 .
 \quad}                                                       \tag{16}
\]
This last bound is uniform jointly in depth, volume and the displayed
coupling interval, at the stated compatible flat centers. It is an
inverse bound for the actual action at fixed Haar measure in those
coordinates. It does not assert a uniform bound after a field rescaling
or replace the original next-input coefficient norm.

## 5. Flat holonomies, winding and measure coordinates

The proof above did not choose a color direction. At an arbitrary
flat background, use its parallel frames on the cover. Equations
(3) and (6) become exactly the displayed linear sums in those frames.
Returning to periodic coordinates inserts unitary adjoint transports.
Each norm in (4)–(9) uses the same row frame, and every transported
fine curvature keeps its Pauli norm.

The column count in (5) is a count of occurrences, so the first
sum remains exactly the original fine curvature square even with
winding transports. The geometric proof therefore applies on every
compatible period quotient and at every flat holonomy. No spectral
subspace, harmonic coordinate or original holonomy is suppressed.

The forest description remains the existing invertible gauge
coordinate decomposition, with its full gauge orbit restored.
The inverse in (14) is on its independent physical coordinate block;
the redundant orbit variables are not assigned an artificial gap.
The original Haar integrations and every kernel normalization remain.

## 6. Exact checks and scope

verify_dissipation.py constructs complete fine-edge coefficient vectors
for every path, coarse curl, nine-plaquette filling and selected
three-plaquette strip. It checks row sum nine, column sum \(1/9\),
all repeated quotient occurrences and the maximum edge charge three.
It uses the quotient shapes \((1,2,1,1)\) and \((2,2,2,2)\), including
period-one identifications, with all four directions.

The executed exact checks cover 5,832 path words, 108 complete coarse
curl rows, 108 strip identities and 78,732 filling occurrences.
All arithmetic and all proof constants are exact. The finite program
does not replace the written all-period proof or assert a nonlinear
spectral statement.

The new conclusion is a depth-uniform, volume-uniform flat Hessian
gap at each fixed positive common width for the full normalized
gauge-history action. The dimensionless Hessian \(H_g\) is not claimed
to have a gap uniform as \(g\) tends to zero; the explicitly different
action Hessian \(g^{-2}H_g\) has the uniform inverse bound (16).
The theorem does not give a common nonlinear chart, complete rooted
background Taylor coefficients, signed Majorana normalization, or
membership of the actual compensated output in the next-input class.
No milestone completion is requested.

