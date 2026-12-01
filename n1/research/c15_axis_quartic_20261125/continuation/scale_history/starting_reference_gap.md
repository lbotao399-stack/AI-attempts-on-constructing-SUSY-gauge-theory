# Conditional starting-reference interface for the full finite-width gap

Human operator: Li Botao. AI author: ChatGPT GPT-6 Astra Pro,
agent quartic_reference_review. Date: 24 November 2026
(America/Los_Angeles). Issue 68, Wilson–Majorana C15 continuation.

This corollary retains the coordinates, actual 81-path means,
common positive width g and kernel-compatible flat center of
[finite_width_history_gap.md](finite_width_history_gap.md), Git blob
8bca15678792323d49c5b171f44abab11be1d988. Only its starting scalar
reference is varied. The original Haar measures are held fixed.
All original sources and every reference compensator remain in the
physical density.

## 1. Exact conditional coefficient

Assume the chosen starting reference is twice differentiable near
the prescribed flat field, has value zero there, and is bounded
below by \(cS_W\) on that real neighborhood, with \(c>0\).
Its difference from \(cS_W\) has a local minimum zero at that
field. Its first derivative therefore vanishes, and its complete
quadratic form is at least
\[
                       \frac c2\|dA_0\|_2^2.                 \tag{1}
\]
Here c is precisely the Wilson comparison coefficient; it is not
a rescaling of the coordinates or of any physical source.

For this corollary, \(H_g\) denotes the full independent-coordinate
Hessian with that specified starting reference and the unchanged
normalized transition potentials. The same exact kernel formula gives
\[
 w^TH_gw\ge
 c\|dA_0\|_2^2+\sum_i\|r_{i+1}\|_2^2
       +\kappa\sum_{i,e}\operatorname{Var}_r p_r(A_i),
 \qquad \kappa=1-(\log Z)'(4/g^2)>0.                           \tag{2}
\]
There is no field equation or scalar restriction in this comparison.

Equation (13) of the full-gap proof is a purely geometric estimate
on every complete history tangent. Before comparing with its energy,
it reads
\[
 \|w\|_2^2\le3408\left[
 974\|dA_0\|_2^2+22744849\sum_i\|r_{i+1}\|_2^2
       +17514\sum_{i,e}\operatorname{Var}_r p_r(A_i)\right].
                                                                    \tag{3}
\]
Comparing the three coefficients of (3) with (2) proves
\[
 \boxed{\quad
 H_g\ge
 \frac{I}{3408\max\{974/c,22744849,17514/\kappa\}}.
 \quad}                                                           \tag{4}
\]
If the supplied c is uniform in the starting depth, the same bound
is uniform in that depth, the number of subsequent blocking steps,
volume and compatible flat holonomies. The inverse is on the
independent block of the existing invertible forest gauge
coordinates; the full gauge orbit and Haar integrations remain.

For \(0<g\le1/4\), the exact normalizer estimate (15) of the
full-gap proof gives \(\kappa\ge5g^2/16\). Thus the Hessian of the
actual negative logarithm of this scalar reference weight satisfies
\[
 \begin{split}
 \|(g^{-2}H_g)^{-1}\|_{2\to2}
 &\le\max\left\{\frac{207462}{c},4844652837,
                       \frac{955003392}{5}\right\}\\
 &=\boxed{\max\left\{\frac{207462}{c},4844652837\right\}},
 \qquad
 207462=\frac{3408\cdot974}{16}.
 \end{split}                                                       \tag{5}
\]
No Jacobian from changing Haar measures to local Lebesgue measures,
and no integrated fermion or interaction contribution, is included
in either Hessian.

## 2. Two existing references supply the hypotheses

### The complete positive compact reference

For \(S_b^+\), the source is
[positive_compact_reference.md](inputs/pr53_positive_compact_reference.md),
Git blob 0c69839344b2ac795640dd5b6c3cb0be975925e5 at
092c9c7f927597f95352c0433c7549a3b147bb6f, sections 2–4.
Its equations (10)–(11) prove, for every real compact field,
\[
                     S_b^+\ge\frac{(2/\pi)^{12}}{722}S_W.
                                                                    \tag{6}
\]
The exact formula (8) vanishes at every flat field. Its complete
analytic coefficient bound in section 4 supplies the required
twice differentiability, with all transports and winding labels
retained. Therefore (4) applies with the source's exact coefficient
\[
                         c=\frac{(2/\pi)^{12}}{722}.              \tag{7}
\]
This c is independent of b, volume and holonomy. Equation (5) becomes
\[
 \|(g^{-2}H_g)^{-1}\|_{2\to2}
 \le\max\{149787564(\pi/2)^{12},4844652837\},
 \qquad 0<g\le1/4.                                                \tag{8}
\]
At b=0 the exact identity \(S_0^+=S_W\) permits the stronger c=1
and recovers the constant 4844652837 of the main theorem.

### The actual complete classical variational reference

For \(A_b\), use
[nonlinear_variational_reference.md](inputs/pr71_nonlinear_variational_reference.md),
Git blob f8fb9a64c1bc4e0d685a731d35a81d7a7fb13ada at
9936bbf2469acf8295cfacbb925a3bef6c35e0a1.
Its equation (2) imports the complete compact coercivity theorem:
\[
 A_b\ge\frac{S_W}{27^4\,48\cdot448(189\sqrt2/2)^2}
       =\frac{S_W}{204111709788672}.                              \tag{9}
\]
The original source is history_scalar/physical_history_coercivity.md,
Git blob e99b5d635d461968b12c33f838c181633f0062f5 at
e27bc520247e9b16d5e4d74d503b0c3f41e6364c. The nonlinear-reference
proof supplies analyticity of the actual complete compact minimum
near every flat field at every fixed finite b. Its defining
recursion has value zero there: the nested flat staircase attains
zero in every nonnegative classical transition and in the Wilson
term. Thus (4) applies with
\[
                          c=\frac1{204111709788672},              \tag{10}
\]
uniformly in b at those centers. In particular
\[
 \begin{split}
 H_g&\ge
 \frac{I}{3408\max\{198804805334166528,17514/\kappa\}},\\
 \|(g^{-2}H_g)^{-1}\|_{2\to2}
 &\le42345423536177470464,
 \qquad 0<g\le1/4.
 \end{split}                                                       \tag{11}
\]
For b=0, \(A_0=S_W\), so the stronger c=1 again applies.

The radius of the existing analytic chart for \(A_b\) depends on b.
Its flat Hessian lower bound (9) does not make that radius uniform.

## 3. Precise interface scope

The hypotheses above are verified for the two pinned references.
For another proposed starting action they remain hypotheses. This
corollary neither proves its differentiability nor supplies its
Wilson lower bound.

All comparisons concern the scalar reference and actual normalized
gauge kernels at the compatible flat center. Replacing a reference
does not remove its exact compensator from the complete interaction.
The resulting physical density, including its full Majorana sources,
is unchanged. Neither the Hessian of that complete interacting
density nor the compensated output's membership in the next-input
class is inferred from (4).

The earlier curved whole-fiber comparison constant is unchanged.
A common nonlinear chart, full spatially rooted Taylor bounds and
the required physical source estimates remain separate obligations.

