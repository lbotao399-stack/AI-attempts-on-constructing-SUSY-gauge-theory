# Keeping the gauge history exact does not inherit the fixed-step reference estimates

**24 November 2026, Pacific date. Human operator: Li Botao.
AI author: GPT-6 Astra Pro, compact agent.
Parent: [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).**

The full auxiliary gauge history can be retained without changing the
physical law. It does not, by that algebraic step, become a reference
to which the existing depth-independent C12 constants apply.
An exact free-history test already disproves the required uniform
conditional precision gap in the current, unrescaled history norm.
This decides the proposed direct transfer; it does not rule out a
new multiscale history theorem.

## 1. Exact preservation and the actual history size

Retain \(N\ge1\) actual side-three gauge kernels and all of their
intermediate gauge variables. Put \(b=3^N\). The insertion
\[
 \prod_{i=0}^{N-1}K_{3,1,g_i}(U_{i+1}\mid U_i)
 \tag{1}
\]
is the original product of normalized kernels. Integrating each
coarse output in reverse order gives one. Thus all physical
Majorana/source coefficients are preserved, before taking a
logarithm or normalizing a physical Pfaffian.

The full local primitive scalar density and every scalar
normalizer remain. Its classical kernel cost is the complete
\(4(a-q)\), rather than a path-dispersion action. Positivity and
finite range of primitives on their own layers are genuine
advantages of this representation.

The exact hierarchical forest coordinates nevertheless have
\[
 \boxed{\quad
 732\sum_{s=0}^{N-1}81^s
       =\frac{183}{20}(b^4-1)
 \quad}
 \tag{2}
\]
real history coordinates per terminal cell. Each scale-three
cell has all 244 nonforest links and all three colors. The
remaining gauge-orbit variables remain normalized Haar
variables. Formula (2) gives 732 when \(N=1\); it is not a
fixed internal dimension when the entire old history is retained.

## 2. The complete free-history precision

At the identity flat field, use the actual full derivative \(B_3\)
of the averaged kernel, including its connector gradient.
Take all coupling widths equal to \(g\); this is a permitted
case of a proposed uniform transfer of the complete reference
estimates.
With the terminal field fixed to zero, its complete classical
free quadratic form is
\[
 \frac12(A_0,\operatorname{curl}^{\dagger}\operatorname{curl}A_0)
       +\frac12\sum_{i=0}^{N-1}
                     \|A_{i+1}-B_3A_i\|^2,
 \qquad A_N=0.
 \tag{3}
\]
It is the Hessian of the original Wilson action plus the complete
classical normalized-kernel costs. Gauge orbits are kept by the
same exact forest change as in the one-step proof.

A fixed positive infrared regulator may be used before taking
the quadratic ratio; the forest precision in (3) has the same
limit. The following vector is a test of that full matrix, not
a restriction of the integrated theory.

## 3. An exact small eigenvalue test, with the connectors included

Take a compatible fine torus with every period \(2b\).
Let the initial field have direction-zero component
\[
       A_{0,0}(x)=\sin(2\pi x_1/b)\,\xi,
       \qquad A_{0,1}=A_{0,2}=A_{0,3}=0,
 \tag{4}
\]
where \(\xi\) is any nonzero adjoint vector. It is divergence-free,
has zero full-volume mean, and has full Wilson Rayleigh
quotient \(4\sin^2(\pi/b)\).

Define every intermediate field by the actual derivative,
\(A_{i+1}=B_3A_i\). To check its terminal value explicitly,
one can use the two real Fourier modes making up (4).
At a mode depending only on direction one, the connector formula
from the complete averaged block gives the full direction-zero
and direction-one amplitude transformation
\[
 \begin{pmatrix}A'_0\\A'_1\end{pmatrix}
 =
 \begin{pmatrix}
 1+z+z^2&0\\
 1-z^3&1+z+z^2
 \end{pmatrix}
 \begin{pmatrix}A_0\\A_1\end{pmatrix},
 \qquad z=e^{iq},\quad q'=3q.
 \tag{5}
\]
The other two amplitudes stay zero for this particular test.
They remain present in the precision matrix.

For clarity, the off-diagonal \(1-z^3\) is the actual
connector contribution from the direction-zero field.
For the direction-one field, its straight average and connector
contribution add exactly to
\[
 \frac{(1+z+z^2)^2+(1-z^3)(2+z)}3=1+z+z^2.
 \tag{6}
\]
Thus (5) retains the entire path derivative, rather than replacing
it by the straight average.

At the last block of either mode, \(q=2\pi/3\) or \(-2\pi/3\).
Both entries \(1+z+z^2\) and \(1-z^3\) vanish. Hence
\[
                         A_N=0
 \tag{7}
\]
exactly, and every mismatch in (3) is zero.

Perform the actual nested forest gauge change, choosing its
gauge parameter to vanish at terminal roots. It preserves (7)
and every zero mismatch, since \(B_3\) sends an exact fine gradient
to the corresponding coarse-root gradient. Denote the resulting
history coordinates by \(u_i\). The fine field has the form
\(u_0=A_0+\nabla\omega\). Discrete integration by parts and the
exact divergence-free condition in (4) give
\[
                     \|u_0\|^2
                       =\|A_0\|^2+\|\nabla\omega\|^2
                       \ge\|A_0\|^2.
 \tag{8}
\]
All gauge-fixed forest entries are zero, so their removal from
the coordinate list changes neither norm in this equality.

Let \(H_{\rm history}\) be the complete forest precision of (3),
and let \(u\) contain all its nonforest coordinates at every
history level. Equations (3), (7), and (8) give
\[
 \boxed{\quad
 \frac{(u,H_{\rm history}u)}{\|u\|^2}
 \le4\sin^2(\pi/b)\le\frac{4\pi^2}{b^2}.
 \quad}
 \tag{9}
\]
The test is valid for every \(N\). It proves that there is no
positive depth-independent lower bound for this precision in
the present unrescaled Euclidean history norm.

For a starting free depth other than zero, the existing upper
quadratic-form comparison replaces the last bound by
\(4\pi^2/[\alpha b^2]\), with \(\alpha=(2/\pi)^{12}\).
The initial Wilson member already suffices to disprove a uniform
gap claimed for the full family.

This also tests the actual normalized finite-\(g\) action. For
each fixed finite \(N\), keep every logarithmic kernel normalizer
in its exact dimensionless action. The
[exact normalized-kernel expansion](../../stage35_followup_20261124/kernel_normalization/exact_normalization.md)
gives convergence of that action's Hessian at the flat field to
(3) as \(g\) decreases to zero. The additional scaled logarithmic
normalizer derivatives tend to zero; they have not been removed
from the physical density. Any positive lower precision bound
claimed uniformly in depth and for all sufficiently small equal
couplings would pass to this fixed-\(N\) Hessian limit. Equation
(9), with \(N\) then increasing, contradicts such a bound.

## 4. Why normalization and primitive locality do not repair this transfer

A scalar vacuum normalization does not change a Hessian, so it
cannot remove (9). It remains possible that suitably normalized
integrated ratios have better bounds than a gap-based majorant;
those bounds require a different proof.

Similarly, a collar of terminal cells contains the complete
number (2) of latent real coordinates per cell. Applying the
existing finite-dimensional cut determinant or full coefficient
majorants literally gives depth-dependent internal-dimension
and rank constants. This count does not claim that every actual
normalized ratio grows at that upper-bound rate. It establishes
that the old fixed-step collar estimate has not been inherited.

The unit-density C10 identity remains an exact coefficientwise
transport identity for (1). It does not bound a connected
history logarithm, provide a new conditional gap, or control
the spatial supports of arbitrary physical source insertions.
At a fixed history, the composed Majorana average is still the
product of its actual level-dependent coisometries, with its
complete contact covariance \((1-b^{-1})C^{-1}/2\).
Replacing that product by a single earliest-level forest map
would change the identity and is not allowed.

## 5. Decision and the genuinely new work that would be needed

Keeping the history unintegrated is an exact reformulation.
It preserves the physical law and local primitive factors.
It does **not** bypass the scalar next-reference problem by a
direct application of the existing fixed-step compact theorem:
its depth-independent precision hypothesis fails by (9), and
its internal dimension grows by the exact factor (2).

A proof using the retained history would need a new explicitly
scaled reference norm, conditional normalization and cut
estimate that handles these soft history modes and sums the
complete scale-dependent collars. It would also need the
complete Majorana/source support bounds in that same norm.
These are multiscale estimates, not consequences of kernel
normalization or primitive positivity.

The existing per-step tagged-density identity is compatible
with such an approach, but its accepted scope does not prove
those missing estimates. No physical configuration is removed,
and no C15 credit follows from the reformulation alone.
