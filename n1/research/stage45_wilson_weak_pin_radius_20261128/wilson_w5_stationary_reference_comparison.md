# Complete stationary gauge and Majorana reference comparison for W5

Use the first normalized W5 stationary field, its actual fine
scalar Hessian, the unit-pin fine Majorana covariance, and the
complete positive \(S_1^+,D_1^+\) references of the next blocking
step. This note compares the deterministic stationary prefactors
on the actual intrinsic coarse charts. Normalize scalar quantities
by their exact value at identity on the same torus and take the
original antiperiodic Majorana seam. Write
\(\varepsilon=\delta+\rho\) for the real fundamental coarse
curvature plus simultaneous coarse Pauli radius. A coarse period
of length \(N_{\min}\) means the shortest one among its four
directions. Exact winding contributions are retained.

## Full retained Gaussian kernel

The stationary Majorana fine precision is
\[
  M_*=D_W(U_*,m)+Q_{U_*}^\dagger Q_{U_*}.
\]
All its real compact inverse atoms have the fixed gap of
[the supported inverse](wilson_local_radius_and_rough_cost.md).
Let \(\widehat M_0\) be the compact covariantization of the flat
mass-zero kernel coefficients under fixed shortest paths
between their coarse owning roots, with the same literal
endpoints and thermal seam. Comparisons below are made on
the cover before imposing the spin character.

The real staircase copies a coarse link on each crossing
and has identity inside a cell. The exact stationary
relative fine field has full anchored size \(O(\varepsilon)\)
by [the supported W5 construction](wilson_w5_intrinsic_classical_match.md).
Substitute its full supported atoms in the fine Wilson or
pin paths. Every such change carries one factor of
\(\varepsilon\) and the complete support of that atom.
At the staircase each fine path projects to an actual
coarse word of bounded length with the owning endpoints.
Replacing it by a shortest coarse path costs
\(O(\varepsilon)\) by a fixed plaquette filling and the
analytic path estimate. Hence \(M_*-\widehat M_0\)
has complete supported row and column norm
\(O(\varepsilon+|m|)\).
The corresponding mean projection comparison uses the
same actual finite tree paths.

Covariantize the massless free inverse on the same
cover using fixed shortest paths, and call it \(\widehat G_0\).
Its numerical coefficients are fixed flat kernels
with exponentially summable rows. The product
\(M_*\widehat G_0\) differs from \(I\) by
\(O(\varepsilon+|m|)\) in the full support algebra.
Indeed the scalar flat convolution reproduces
\(I\); comparing the concatenated path to its direct
path has one curvature factor times the squared path
length. At small \(\varepsilon+|m|\), its residual
Neumann series gives the exact supported difference
\(M_*^{-1}-\widehat G_0=O(\varepsilon+|m|)\).
All rooted estimates follow at a smaller positive
support exponent by the exponential reserve for
intermediate path roots.

The same comparison of the exterior two root-to-cell
paths gives the full operator estimate
\[
 \|\,3I-3Q_{U_*}M_*^{-1}Q_{U_*}^\dagger-D_1^+(V)\,\|_{\rm root}
      \le C(\varepsilon+|m|).                              \tag{1}
\]
Here the next covariant free operator averages its
24 coordinate-order paths, as in the original positive
reference. Each alternative path can replace the
shortest path at cost \(O(\varepsilon)\) times a
summable length moment. Its actual nonnegative
stabilizing curvature term is \(O(\varepsilon^2)\)
on this domain since it is the exact adjoint chord
square and has fixed support. It occurs with its
opposite sign in the exact interaction. The
comparison preserves the complete physical spin-color
matrix. At a common radius \(h\) it increases the
quadratic interaction norm by at most a fixed
constant times \(h^2(\varepsilon+|m|)\).

## Determinant and Pfaffian scalar coefficient budgets

For the scalar determinants use the respective original
flat kernels at the same \(m,g\). The normalized gauge
fine Hessian \(L_*(V,g)\) differs from the actual
path-covariantized flat Hessian \(L_0(g)\) by \(O(\varepsilon)\)
in the supported rows. For the classical part this is
the comparison of its derivative defect vectors, their
products and their terms with a curvature-size defect.
The exact entropy term in the normalized kernel is
holomorphic on the local domain of each W5 path stencil.
Its shifted Hessian has the same flat comparison by fixed
local tree flattening and has the additional factor \(g^2\).
Substitution of the actual anchored stationary correction
retains its support. The flat operator \(L_0(g)\) is
finite range with a uniform gap for small \(g\), since
the entropy term changes the uniformly positive classical
Hessian by \(O(g^2)\).
The previous argument makes the same supported
matrix comparison for the pinned \(M_*(V,m)\) at fixed
\(m\).

Here is a direct trace comparison for either matrix.
For the relevant uniformly accretive flat matrix \(A_0\)
choose a fixed \(\lambda>0\) with
\(S_0=I-A_0/\lambda\) and \(\|S_0\|_2\le q<1\).
Write \(S=I-A_*/\lambda\).
Group its powers by \(n=jJ+r\), \(0\le r<J\), in the
trace-log series for \(\log(I-S)\).
Choose \(J\) large enough that the row and column
norms of \(S_0^J\) are below \(1/8\). This follows
by exponential decay \(q^J\) and the polynomial
number of endpoints of the original finite-range
matrix raised to its \(J\)-th power.
Covariantize its matrix entries with shortest
coarse paths. At positive sufficiently small
support exponent and Pauli radius this block still
has norm at most \(1/4\). Its actual counterpart
\(S^J\) differs in the supported row algebra by
\(O_J(\varepsilon)\). This follows by multiplying
the \(J\) factors, replacing each by its covariant
flat model and replacing concatenations by direct
paths at the usual filling cost.
The lower powers up to \(J-1\) have finite bounds.
Thus for small \(\varepsilon\) the exact trace-log
series is absolutely summable in the same supported
algebra. Taking the trace at a fixed root costs only the
fixed matrix dimension per cell.

Replace the actual block powers under the trace by
their covariantized flat blocks, retaining the literal
product over blocks. At degree \(jJ+r\) the replacement
cost is \(C_J(1+j)q_1^{\max(j-1,0)}\varepsilon\) for a
fixed \(q_1<1\), by telescoping the absolutely supported
products. The remaining traces involve either a closed
cover path or a winding path. A contractible transport
differs from identity by \(O(\delta n^2)\) at real base
and \(O(\rho n e^{C\rho n})\) in its nonconstant
marked coefficients, for total length \(O(n)\).
The geometric moments in \(j\) pay this comparison.
A winding path has length at least \(N_{\min}\),
and both curved and flat contributions have an
exponentially small tail by the same bound at a
larger support exponent. The Majorana spin character
remains on every winding term. Rooting at an
intermediate path instead of the trace's matrix site
is paid by a further fixed exponent reserve.

With \(\Delta_{\mathbf1}\) the exact subtraction of the
identity value on the same thermal periods, this gives
\[
 \|\Delta_{\mathbf1}\log\det L_*\|_{\rm root}
 +\|\Delta_{\mathbf1}\log\operatorname{Pf}(CM_*)\|_{\rm root}
            \le C(\varepsilon+e^{-cN_{\min}}).               \tag{2}
\]
The Pfaffian branch is the positive real unit-pin one.
Its fixed canonical charge phase cancels exactly in the
difference. The equality
\(2\Delta_{\mathbf1}\log\operatorname{Pf}(CM_*)
=\Delta_{\mathbf1}\operatorname{Tr}\log M_*\)
uses only the gapped pinned precision and its exact
real branch. The comparison also holds at complex
marked retained arguments. The stationary Haar
Jacobian contributes \(O(\varepsilon^2)\) because its
logarithm begins in degree two in the actual stationary
relative fine angle.

Together with [the intrinsic scalar matching](wilson_w5_intrinsic_classical_match.md),
these estimates bound the complete stationary difference
from the next references, after retaining the exact
vacuum factor, by
\[
 C_h\left(g^{-2}\varepsilon^3+\varepsilon
              +|m|+e^{-cN_{\min}}\right)
\]
at fixed projective exterior radius \(h\).
The exact complete stationary source polynomial is
still present. This comparison treats the source-free
stationary reference and its full retained quadratic.
Weak integrated remainders and the absolute compact
input envelope require separate estimates.
