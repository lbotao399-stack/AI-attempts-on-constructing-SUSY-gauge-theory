# From the free contraction to a compatible pair

## 1. Norm and hypotheses

Use the compatible arguments of [charts](charts.md), including
all physical paths, clipped relative links, deck and spin signs.
Here $P,H$ are the actual bands and
$C=(1-P)G_{s+1}P$ is the stationary displacement,
$B=1+C$. Use A/determinant (3)–(7) with
$$
 \Pi=P\oplus(1-H),\quad
 R=(A_F B,\ A_G),\quad Z=R\Pi R^\natural,\quad
 Z'=1-\Pi+\Pi R^\natural R\Pi .
$$
A superscript $\natural$ is the adjoint on the real wave line
continued to complex wave by reflection. In particular both
occurrences of $\alpha$ in the rectangular columns continue
as $\alpha$. Keep the graph fixed on this separate disk.
The projections have no dependence on that parameter.
Use $P,H$ and hence $\Pi^2=\Pi$ on the compatible
arguments only. After deletions the repair and clipping
must still give those arguments. This condition applies
also to the real Gram positivity and to every path sort.
An extended independent projection is only an outer factor
in [Charts §3](charts.md).

Use the weights $w$ of [symbol](symbol.md) §4. For a given
expansion write $\|D\|_a$ for the larger of
$$
 \sup_i\sum_{j,\gamma:i\leftarrow j}
 \frac{w_j}{w_i} e^{a d_\gamma}\sup\|D_\gamma\|,
 \qquad
 \sup_j\sum_{i,\gamma:i\leftarrow j}
 \frac{w_i}{w_j} e^{a d_\gamma}\sup\|D_\gamma\| .                    \tag{7}
$$
Include every term, including any coefficient-integral
measure in absolute value. The supremum includes the pair
domain, all allowed tag and tree choices for that label,
and the closed disk of Symbol §2. No volume count of alternative
global histories is made. Length $d_\gamma$ is that of
A/curvature 32–54 in fine units, including intermediate
positions, direct paths of differences, coarse hops and
their full straight segments, and the original based paths
of a stationary term. The notation for moment $j$ adds
$(1+d_\gamma/L)^j$ in both sums. These norms multiply
submultiplicatively by concatenation. For a fine-to-fine
matrix (7) is exactly the required pair of sums, without
any lattice renormalization.

Let $\epsilon$ bound the two corrected fundamental chords
and the fundamental straight-link discrepancy, and let
$\sigma$ bound $\|C\|_{a_*}$ for some common $a_*>0$
at fixed $L$. For the primary result take
$\epsilon,\sigma\le c_1^{\rm cap} L^{-200}$ as in A, with original
stencils, windows and fit. We need only the zero moment
of the graph for the zero-moment contraction bound. In
particular the estimate does not use the desired result
about either occupied contraction sum. A sufficient smallness
condition in the proof with an explicit constant is
$$
 C_0 L^2 \big(\epsilon L^2+\sigma\big)\le1/2,                       \tag{8}
$$
where $C_0$ can be any common upper coefficient in the two
defect bounds below. The constants in this argument are
independent of $L,M$ and side if the indicated cap holds.
Only the rate and differentiated constants can depend on $L$.
We do not change any permissible cap of the physical step.

## 2. Free inputs in the weighted sums

Write subscript zero for the undressed cover symbols at the
**same wave**, and $\mathcal V$ for lifting a complete free
coefficient by one fixed coordinate path on the fine cover,
with the common reversal or its finite symmetry average.
Use complete spin blocks, scalar in color. Rows and columns
are both needed.

* $P_0,H_0$ cost $O(1)$ with any fixed moments at
  $a\le c/L$ by A/bands §2 on each lattice. A fine sum counts
  every fine site once. At fixed coarse root a column or row
  of the smooth averaging map with the fine sites summed
  costs $CL^{3/2}$, while at fixed fine site the sum over
  roots costs $CL^{-5/2}$. Indeed the four-box probability
  has uniform residue modulo $L$ because already one box
  has this property. The paths have length $\le8(L-1)$.
  Thus both rectangular mixed blocks cost $CL^{-1/2}$ in
  (7), even on the wave disk. In particular
  $R_0,\Pi_0,Z_0,Z'_0$ cost $O(1)$.
* For $J_0$ use (1)–(6) including §4 of Symbol. With
  $J_0$ defined on the entire target and taking values in
  $\mathrm{ran}\Pi_0$, one has
  $$
   Z_0^{-1}=J_0^\natural J_0,\qquad
   (Z'_0)^{-1}=1-\Pi_0+J_0 J_0^\natural .
  $$
  These follow from $R_0J_0=1,\ J_0 R_0\Pi_0=\Pi_0$,
  first on the real line. Both inverses therefore cost
  $CL^2$ with all fixed moments. Combining the free product
  at fixed displacement costs no more than the convolution
  bound. A canonical path has length $\le CL(1+|z|_1)$,
  and the cell displacement moments also multiply up to
  fixed constants. Decrease the common rate finitely many
  times to cover all choices of direct paths.

## 3. Actual compatible lifts

For products of a fixed number of free factors compare
the transported product with the transport of the free
product by keeping their path difference for each ordered
tuple and grouping the direct pieces by **cover displacement**.
For paths of total fine length $d$, including all necessary
coarse segments, the difference costs
$C\epsilon(1+d)^2$ times the product of the individual
coefficient norms. Indeed each coarse comparison costs at
most $2\epsilon$ in the adjoint, each adjacent swap also
at most $2\epsilon$ by the corrected face, and opposite
steps cancel. This sorting is on the cover. Spin signs of
the two paths agree, including winding. No filling is added
as a deciding read. All actual compared paths are retained.
The new direct path adds at most a fixed multiple of the
old length. From (7) at a reduced rate the error thus costs
$$
 C\epsilon L^2\prod_\nu\|D_{\nu,0}\|_{\text{moment }2}.             \tag{9}
$$
This uses $1+\sum d_\nu\le L\prod(1+d_\nu/L)$.
The factors in this formula have the exponential reserve
for the extra direct path. There is no moment assumption
on $C$ in (9).

In the individual lattice units the errors of the actual
compatible projections relative to their transported
symbols cost $C\epsilon$. For $M>1$ multiply the transported
band involution by itself and use the direct free square
identity. The remainder has that bound by (9) with unit
lattice scale. Its inverse square root has the binomial
series with geometric absolute majorant. At $M=1$ use
the physical Wilson resolvent contour of A/curvature §2.
The free positive and negative spectra have a fixed separation,
so on a common contour the analytic free resolvent has
absolute exponential coefficient sums by the free gap and
compactness. Its transport is a parametrix with error
$O(\epsilon)$ by the same product difference. Correct by a
Neumann series and integrate. The real sign is the positive
Wilson branch. On embedding coarse paths and comparing
with the canonical paths the error is at most
$C\epsilon L^2$. For averaging columns the replacement
cost is at most $C\epsilon L^2$ times their weighted budget.

Put $e=\epsilon L^2+\sigma$. Expand the graph-bearing
pieces as separate terms and multiply using (7). Thus
$$
 \|R-\mathcal V R_0\|_a+
 \|\Pi-\mathcal V\Pi_0\|_a+
 \sum_{Q=Z,Z'}\|Q-\mathcal V Q_0\|_a\le C e .
$$
Indeed the undressed products use (9), while a piece with
$C$ or $C^\natural$ costs $O(\sigma)$ by ordinary multiplication.
This never applies free path sorting to a graph label.
Choose $a$ below $a_*$ and the comparison rates.

## 4. Both inverse tests, with the original Gram order

For each $Q=Z,Z'$ put $D_Q=\mathcal V(Q_0^{-1})$ and
$E_Q=Q D_Q-1$. Keep the complete products and the path
differences in (9), including their direct paths.
The defect and inverse-error sums are
$$
 \begin{aligned}
 \|E_Q\|_a
 &\le C e L^2+C\epsilon L^2 L^2
        \le C_0 L^2 e,\qquad
 Q^{-1}=D_Q\sum_{j\ge0}(-E_Q)^j,\\
 \|Q^{-1}-D_Q\|_a&\le C e L^4 .                                   \tag{10}
 \end{aligned}
$$
The approximate right inverse on the finite torus suffices.
The direct identity being subtracted has no parallel transport
on a nontrivial cycle. Its free convolution is the identity
at zero displacement on the cover.

The first test gives surjectivity of $R|_{\mathrm{ran}\Pi}$,
the second injectivity, since $R\Pi x=0$ with $\Pi x=x$
would imply $Z'x=0$. Thus the retained map is square even if
the ranks were originally unknown. On intact data its inverse
$J=\Pi R^\natural Z^{-1}=(K,T)^t$ is into that range.
At a real wave the usual singular upper bound of the inverse
is $CL$ by (10), since the weighted Schur bound controls
the ordinary Hilbert-space norm. Indeed Cauchy–Schwarz in
each row with weights $w_j/w_i$ leaves the reciprocal ratio
for the column sum. At complex wave invertibility is enough.
This argument requires no inverse of the physical plus block.

Let $\mathcal M=B K A_F$, with the full $B$ at the output
of $K$. Relative to the lift of (2) the inverse correction
costs $C e L^4$, ordinary replacement errors cost $C e L^2$,
and path regrouping of the undressed product costs
$C\epsilon L^4$ by (9). The product has just one
$Z_0^{-1}$. Group the direct term into the complete free
matrix **for each pair of offsets and cover displacement**
as in A/curvature §4. The signed products in all remaining
terms stay ordered. We obtain
$$
 \boxed{\quad\|\mathcal M-\mathcal V\mathcal M_0\|_a
          \le C(\epsilon L^6+\sigma L^4),\qquad
   \|\mathcal M\|_a+\|1-\mathcal M\|_a\le C_* L.\quad}               \tag{11}
$$
For the last assertion impose $\epsilon L^6+\sigma L^4\le L$,
as well as (8), automatic after the stipulated original
choice. The $C_*L$ bound is in **both** physical sums, on
the entire separate wave disk. This uses fixed constants
in the path lengths and $a\le c'/L$ with a further decrease
for the stationary input. In particular the original
$c_0/L^3$ rate can be used if the input has that reserve.
No assertion about the contour logarithm for the normalization
is made here.

The same-wave free inverse is a new decomposition of the
word kernel. A/curvature 30–32,195–219 takes the free Gram
at unit wave factor. To keep the Taylor form of A/integrand
89–96 and the common lists in A/wave 135–145 one may take
Taylor coefficients of **each grouped analytic label**, with
the same paths, including labels with zero value at zero wave.
Cauchy at $r$ bounds the sum of absolute Taylor costs at
$|\zeta|\le r/2$ by $2 C_* L$, of which the positive
orders cost at most $2 C_* L|\zeta|/r$. This follows by
summing the geometric series separately for each disk
majorant in (7). The estimate is for this kernel alone.

If a preassigned set of labels expands the ordinary factors
of the direct free product separately, without regrouping that
product, (10) still gives $C L^2$ for the contraction from those
Gram labels, provided the free **inverse** is grouped as in
A/curvature and all defects keep the indicated differences.
For a prescription expanding wave perturbations separately
about zero in the Gram itself, a geometric absolute majorant
continues on $|\zeta|\le c L^{-2}$ since the Gram perturbation
costs $C|\zeta|$ and the inverse costs $CL^2$. Taking
$|\zeta|\le c L^{-3}$ leaves at most $CL$ in the inverse
**difference**, so (11)'s linear budget survives there if
the zero-wave direct product was grouped. This last
statement concerns the total budget only. There is a
wave correction even for $\epsilon=\sigma=0$ if the
direct term is frozen at zero wave. The first inequality
of (11) uses the same-wave subtraction. These smaller
disks still contain the fitted wave after delay at fixed $L$.
Do not claim (11) for arbitrary absolute splittings which
destroy the free convolution cancellations. All reorganizations
here occur on the intact kernel before assigning optional
supports. They do not change the fitted transition, and no
previously separated numerical coefficient is redefined.

## 5. Stationary graph as an independent perturbation

There is a more precise statement for changes of $C$.
Compute the contraction $M_b=K_b A_F$ at the same actual
compatible links and wave with **zero** graph. Its bound
by (11) is $m=C_* L$ after increasing $C_*$ to at least
one. If $m\|C\|_a<1$, put $S_C=(1+M_b C)^{-1}$.
In the retained solve for target $A_F x$, apply $K_b$
to get $u+M_b C u=M_b x$. Conversely this determines
$u$ in $\mathrm{ran}P$. The residual has $K_b$ row zero
and is therefore $A_G w$ for a unique $w\in\ker H$.
The same reasoning with arbitrary target proves bijectivity.
Thus, as in the mechanism of N (119.18) but on the
rectangular target,
$$
 \begin{aligned}
 M_C&=(1+C)S_C M_b,\\
 M_C-M_b&=(1-M_b) C S_C M_b,\\
 M_E-M_C&=(1-M_E)(E-C)S_C M_b.                                    \tag{12}
 \end{aligned}
$$
In the last line both graphs are admissible and $E$ denotes
the second displacement. Apply the resolvent identity to
$S_E-S_C$ in the given order. The correction in (11)
can thus use
$$
 C\epsilon L^6 + (1+m)m\,\sigma/(1-m\sigma)
$$
for this alternative ordered graph expansion. The change
between graph arguments costs $C L^2\|E-C\|_a$ if both products
with $m$ are at most $1/2$. In a directional comparison take
the same local labels on both sides, accounting for the support
of the changed links. This formula is only for varying the
graph with the compatible projection, column and wave held
fixed. It does not compare different repairs, memberships,
tags or cap branches.
