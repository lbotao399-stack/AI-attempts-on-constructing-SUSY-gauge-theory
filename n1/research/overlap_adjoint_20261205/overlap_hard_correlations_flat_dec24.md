# Evaluating the leading trees on the original thermal torus

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15, C17 and B08.5. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [trees (3)–(5)](overlap_hard_correlations_trees_dec24.md)
and [action (1)–(5)](overlap_hard_correlations_action_dec24.md)
through **f0ae0b1b470b01e1d1bcb7de2ce2fc0b4f5021f9**.

## 1. A frame for comparing the coefficients

Fix one external cell $x$. In each direction represent
a displacement from $x$ by a shortest integer lift,
breaking ties consistently. Choose coarse frames by
ordered shortest paths from $x$ in increasing direction
order. Extend this change to the fine tree frame by the
same rotation throughout each cell. It preserves that
gauge choice. In a ball of radius $r<N/(12\cdot3)$ a
coarse link based there is then an ordered loop made
from the two paths and the link. It is a product of
conjugates of at most $C(1+r)^2$ coarse faces, including
inverses. Indeed commute adjacent distinct directions
until oppositely oriented steps cancel in each coordinate.
The loop has a closed lift and length at most $2r+2$.
Thus, in this frame for the gauge links and leaving
the thermal signs on the original seam, for every
fixed $p\ge2$,
$$
          \|1-C(X,\mu)\|_{L^p}+\|X_e\|_{L^p}
              \le C_p (1+d(X,x))^2\beta^{-\kappa/2}                \tag{1}
$$
for hard $e$ at $X$. Use [masks (5)](overlap_hard_correlations_masks_dec24.md)
and boundedness for each coarse face chord and hard
logarithm, then Minkowski along the path. Outside the
specified ball the right side dominates a constant by
the relation of $N$ to $\beta$. Multiplication by a
frame on the two ends conjugates each hard logarithm
at its starting root, since $R_e$ has the same endpoints
in cell coordinates. This preserves its norm. There is
no change in the spin seam, including on paths across
the fundamental cut.

Evaluate all matrices and derivatives in this frame.
This means rotation of the already differentiated
slots, **holding the chosen frames fixed**. A hard
derivative is rotated at the start of its link and
a coarse left derivative at its coarse start. This
statement follows by applying a fixed gauge transformation
to both the link and its left variation. Covariance and
Haar invariance give the same transformation of the
conditional integrals. The frames can be chosen measurably
from the coarse links afterwards, since in the exact
integral at each positive fiber the identity holds for
every fixed rotation. No derivative of a selected frame
is included in the test.

## 2. A deterministic evaluation rule

In (3) of trees replace every expected derivative by
the corresponding derivative at identity links, with
the same torus, mass, spin signs and averaging map.
For derivatives of $S$ keep only the sum of Wilson
deficits at this evaluation. In the curl inverse use
$C(X,\mu)=1$. Denote the resulting tensor by $T_{\rm f}$
with the chosen external slots. For the functions of
[jets §2](overlap_hard_correlations_jets_dec24.md), understood
in the preceding frames,
$$
 \boxed{\displaystyle
        \|T(F_1,\ldots,F_r)-T_{\rm f}(F_1,\ldots,F_r)\|_p
             \le C_{p,r}\beta^{-\kappa/2} e^{-c_{p,r}D_*} .}       \tag{2}
$$
Here $x$ must be one of the external cells, and $D_*$
is the external diameter.

For an entry and its marked derivatives apply
[kernels §2](overlap_hard_correlations_kernels_dec24.md)
directly to the two endpoints. This proof of the
first two lines of kernels (2) still works with all
the coarse links changed: each hop depends smoothly
on a single coarse link and at most one hard coordinate,
and $Q$ is constant in both tree frames. A difference
at one hop, also for its derivatives, costs at most
a constant times the hard logarithm plus the reference
link chord there. This follows by smoothness on the
bounded hard chart and the compact sphere. Use the
resolvent difference between the two actual kernels,
without a sum through intermediate partially flattened
gauge fields. By (1), in $L^p$ the bound for this
difference with location list $S_0$ is
$$
       C_p\beta^{-\kappa/2}
            \sum_{z\ {\rm cells}} (1+d(z,x))^2
                   e^{-c_p\operatorname{diam}(S_0\cup\{z\})}.
$$
For derivatives of $S$ the Wilson part obeys the
same estimate by smoothness and finite incidence,
and the other terms already cost $C_p/\beta$ with
the original diameter decay. Apply conditional Jensen
to the endpoint differences. For the curl inverse
use
$$
   (K^0)_{\rm inv}-(K^0_{\rm f})_{\rm inv}=
      (K^0)_{\rm inv}(K^0_{\rm f}-K^0)(K^0_{\rm f})_{\rm inv}
$$
with (1) at the finite-range middle factor and the
two uniform exponential inverse bounds of jets §1.
These estimates apply also to conjugate entries.

Telescope the contraction tree. The extra polynomial
in distance to $x$ is absorbed in a fraction of the
exponential along a path in the tree joining $z$ to $x$.
Apply the remaining row sums as in trees §4. This proves
(2). It also proves the same comparison for a fixed
connected product of such tensors with contracted
locations, including the leading matrix in
[axial (4)](overlap_hard_correlations_axial_dec24.md).
The resulting leading quantities in action (2),(4)–(5)
are thus explicit thermal tensors with an error at
most $C_{k,r,p}\beta^{-\epsilon/2}e^{-c_{k,r,p}D_*}$
after their stated rescaling. For the original fine
sources restore each independent frame integral in
action §4 after the comparison. Its error has the
additional $\beta^{-\epsilon/2}$ on each term of (6)
there. The gauge average has not been replaced by a
flat-fiber law.

## 3. The first coarse stiffness on a flat background

At identity use the real linearized curvature in
the ordered fine plaquette orientations. Each coarse
curl is the sum of its nine constituent fine curls for
**any** hard and coarse variation. The fine curls here
are $(B_{\rm f}Y+J_{\rm f}v)$, in the notation of
action §2 with subscript $\mathrm f$ denoting the
identity array. Interior edges cancel in the oriented
sum. The perimeter has two fixed internal steps and
the solved link per side, so it has exactly the
prescribed coarse variation. The constituent lists
of the different coarse faces are disjoint. Hence
$$
 \tfrac19\|B_{{\rm coarse},\mathrm f}v\|^2
   \le \min_Y\|B_{\rm f}Y+J_{\rm f}v\|^2
   \le9\|B_{{\rm coarse},\mathrm f}v\|^2.
$$
This strengthens the lower constant $9/4609$ for the
deterministic leading array in (2). The middle term
is the actual Schur complement of the fine curl
stiffness. It does not claim the complete running
coupling at a fixed physical distance.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
