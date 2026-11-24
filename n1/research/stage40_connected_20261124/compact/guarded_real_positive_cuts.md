# Exact positive cuts after the absolute guarded real displacement

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
compact-complement agent. Parent: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

The absolute contour map must already be used at the real coarse base:
its stationary displacement is generally nonzero there. This note proves
the required real positive decomposition for that actual guarded map.
It does not identify the guarded action with its unguarded stationary
counterpart.

The inputs are
[compact_cycle_homotopy.md](compact_cycle_homotopy.md) and the actual
global stationary positive decomposition in
[shifted_compact_coercivity.md](../curved/shifted_compact_coercivity.md).
All quantities are at a fixed admissible real coarse field. Their
full connected coarse dependence is retained when the coefficient
composition theorem is applied.

## 1. The exact real comparison

Keep the local integration coordinates and all their compact values:
\[
 U_e=E_e e^{iv_e\cdot\sigma/2},\qquad |v_e|\le2\pi .
 \tag{1}
\]
At the fixed real base write
\[
 A_{0,e}=\log[U_{*,e}E_e^{-1}],\qquad
 \widehat U_e=e^{\chi_e(U)A_{0,e}}U_e,\qquad
 U_e^{\rm full}=e^{A_{0,e}}U_e
                         =U_{*,e}e^{iv_e\cdot\sigma/2}.
 \tag{2}
\]
The matrices \(A_{0,e}\) are anti-Hermitian and traceless, so every
link in (2) remains real compact. Let \(M_A\) be a uniform upper
bound on \(\|A_{0,e}\|\), supplied in particular by the stronger
full coefficient envelope of the contour theorem.

Let \(s_\ell\) range over the physical fine Wilson plaquette terms
and the full dimensionless normalized-kernel terms. Their constants
are the same in both evaluations. Define their exact real errors
\[
          R_\ell(v)=s_\ell(\widehat U)-s_\ell(U^{\rm full}).
 \tag{3}
\]
The sum of (3) is exactly the difference of the guarded and unguarded
actions. No denominator term is removed.

## 2. Complete local bounds, including arithmetic-average zero

For anti-Hermitian \(A\) and \(0\le t\le1\), unitary Duhamel gives
\(\|e^{tA}-e^A\|\le(1-t)\|A\|\). A Wilson plaquette contains at
most four nonforest factors. Its complete action term is
\(4-2\operatorname{Tr}U_p\). Telescoping the full ordered product
therefore proves
\[
                         |R_p(v)|\le16M_A.
 \tag{4}
\]

For a kernel, the complete arithmetic average contains 81 paths
with at most three nonforest factors each. Their average matrix
changes by at most \(3M_A\). For two real quaternion matrices
\(M,M'\), the defining positive Haar integral gives the exact
comparison
\[
 e^{-4\|M'-M\|/g^2}
 \le
 \frac{\int dV\,e^{(4/g^2)\operatorname{Tr}(V^{-1}M')/2}}
      {\int dV\,e^{(4/g^2)\operatorname{Tr}(V^{-1}M)/2}}
 \le e^{4\|M'-M\|/g^2}.
 \tag{5}
\]
It follows directly by bounding the exponent difference before
integration. In particular
\[
 |g^2\log Z(M')-g^2\log Z(M)|
                         \le4\|M'-M\|.
 \tag{6}
\]
The notation \(Z(M)\) in (5)–(6) is its actual matrix-argument Haar
integral; no nonzero-average assumption or radial derivative is
used. The estimate includes \(M=0\).

The kernel numerator changes by at most another
\(4\|M'-M\|\). Consequently the complete kernel error satisfies
\[
                         |R_{\rm kernel}(v)|\le24M_A.
 \tag{7}
\]

An error in (3) can be nonzero only if some link in that physical
atom has \(\chi_e\ne1\). Then some variable in its full guard has
\(b_f>\tau\). Since in the local coordinates (1)
\[
 b_f=4\sin^2(|v_f|/4)\le |v_f|^2/4,
 \tag{8}
\]
that guard contains \(|v_f|^2>4\tau\).

## 3. Actual atom counts and a local quadratic envelope

Anchor each physical plaquette or kernel at its original cell.
The full fine-variable guard and its local staircase background
support fit in the maximum-coordinate radius-three cell box about
that anchor. For the comparison below, let \(W_\ell\) be all
nonforest variables in that whole box. It contains every variable
of (3) and is a connected finite support.

There are exactly 486 fine plaquettes and four averaged kernels
anchored per cell. Thus a given nonforest variable belongs to at
most
\[
            (486+4)\,7^4=490\cdot2401=1176490
 \tag{9}
\]
of the sets \(W_\ell\). Combining (4), (7), and (8) gives the
pointwise local bound
\[
 |R_\ell(v)|\le
       \frac{6M_A}{\tau}\sum_{f\in W_\ell}|v_f|^2.
 \tag{10}
\]
It also holds when the error is zero. These constants do not
depend on \(g\), the volume, or a chosen topological sector.

Let \(c_\ell=6M_A/\tau\) for this explicit sufficient envelope and
let \(c_e=\sum_{\ell:e\in W_\ell}c_\ell\). Then
\[
                c_e\le\frac{7058940M_A}{\tau}.
 \tag{11}
\]
Each \(R_\ell\) is identically zero on a neighborhood of \(v=0\),
because all cutoff factors equal one there. It therefore has zero
value, gradient and Hessian at that point, without requiring a
global analytic cutoff.

## 4. An exact sum of nonnegative finite-support functions

Use the actual unguarded positive decomposition with its exact
on-site coefficient:
\[
 S(U^{\rm full})-S(U_*)
      =2h\sum_e\|1-e^{iv_e\cdot\sigma/2}\|^2
                         +\sum_A P_A(v),\qquad P_A\ge0.
 \tag{12}
\]
Here \(h=1/6816\) for the curved comparison; its exact flat value
is \(1/3408\). Impose the explicit positive bound
\[
                  M_A\le\frac{h\tau}{7058940\pi^2}.
 \tag{13}
\]
Then \(c_e\le h/\pi^2\). The complete guarded centered action has
the exact identity
\[
\begin{split}
 S(\widehat U)-S(U_*)
 ={}&h\sum_e\|1-e^{iv_e\cdot\sigma/2}\|^2+\sum_A P_A(v)\\
 &+\sum_\ell
       \left[R_\ell(v)+c_\ell\sum_{f\in W_\ell}|v_f|^2\right]\\
 &+\sum_e
       \left[h\|1-e^{iv_e\cdot\sigma/2}\|^2-c_e|v_e|^2\right].
\end{split}
\tag{14}
\]
The error envelopes (10) make the middle brackets nonnegative.
The whole-compact chord bound
\(\|1-e^{iv\cdot\sigma/2}\|^2\ge|v|^2/\pi^2\)
makes the final brackets nonnegative. Expanding the compensating
quadratics cancels them exactly, leaving (12) plus \(\sum_\ell R_\ell\).

Every term has zero value and gradient at \(v=0\). Consequently
each of its full Hessians there is positive semidefinite. The first
term has Hessian \(h/2\) on every real gauge coordinate. Since
\(\sum R_\ell\) vanishes near zero, the complete vacuum Hessian
is exactly the original actual stationary Hessian \(H\), not a
different Gaussian reference.

Deleting any collection of the non-on-site nonnegative summands
of (14), and retaining its first term on the remaining complete
coordinates, therefore yields
\[
                  \frac h2\mathbf1\le H^{\rm cut}\le H\le25\mathbf1.
 \tag{15}
\]
In the curved case the displayed cut gap is \(1/13632\).

## 5. Enlarged support geometry and changed Gaussian constants

The new error atoms have radius-three declared cell boxes and
diameter at most six in the maximum-coordinate metric. If they
meet a bad set \(D\), their full fine-variable support lies in
its radius-six collar. A safe cardinality bound is
\[
                 |J_6(D)|\le13^4|D|=28561|D|.
 \tag{16}
\]
Grouping bad cells at maximum-coordinate distance at most twelve
makes these collars disjoint. Its degree is at most
\[
                        25^4-1=390624.
 \tag{17}
\]
The same exact dummy-Gaussian and support-list construction can
use these larger finite constants. They must replace the old
one-cell collar constants in that new application.

The smaller positive cut gap also changes the simultaneous
Gaussian Hölder parameters. A sufficient choice for (15) is
\[
 q=681600,\qquad p=\frac{681600}{681599},\qquad
 \delta=\frac1{681599},\qquad
 \text{tilted precision lower bound }
                 \frac1{13632\cdot681599}.
 \tag{18}
\]
The previous \(q=340800\) is not reused: it would lose the strict
moment margin after the cut gap is halved. A subsequent complex
perturbation must preserve an explicit part of the margin in
(18), or choose a further conservative positive margin.

The determinant of the real guarded change of variables is the
complete positive determinant in the contour note when its
row condition holds. Its logarithm has only transition-marked
atoms and retains its full coefficient envelope. It is kept as
an exact density factor; it has not been included in, or omitted
from, the gauge identity (14).

## 6. Scope

This proves real positive cuts for the actual absolute guarded
map in local integration coordinates. It resolves the missing
real-base comparison caused by keeping the stationary constant
inside the contour displacement. The analytic variation of each
holomorphically centered physical atom and its full coefficient
energy bound remain separate inputs to the complex marked
assembly. No all-scale interacting-input assertion follows from
this real comparison alone.
