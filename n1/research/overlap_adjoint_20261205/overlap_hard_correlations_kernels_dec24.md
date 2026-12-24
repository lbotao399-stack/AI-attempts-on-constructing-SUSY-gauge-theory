# Estimates between two different hard fillings

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15. Li Botao, operator. OpenAI Codex GPT-6
/root, 24 December 2026 UTC.
Keep [the first lift (1)](overlap_hard_correlations_target_dec24.md)
and [the coordinates §3](overlap_hard_correlations_masks_dec24.md)
through **9f420e4e3ccf2037b56678055c70ecbb36bbd646**.

## 1. Local changes at unrelated endpoints

Use periodic coarse graph distance $d$, assigning each link,
fine site or mark to its starting cell. Distances to a set are
minima. Write $\nabla_e$ for a derivative in a hard logarithm
in a unit direction, or in one prescribed coarse link by a
unit left rotation. In these coordinates the latter moves
all $R_e$ across its interface with the hard logarithms
fixed. This also moves the solved link and has bounded
support. Marked derivatives can be ordered and repeated.
The hard density in these coordinates is independent of
the 80 nonroot frames per cell, which have independent
probability Haar laws. Work first without these frames.

Use the tree-frame matrices in the first lift, so $Q$ is
constant. Define
$$
 \mathcal L=\tfrac12\operatorname{Re}\operatorname{Tr}\log L_m
                =\log T_3+6V_c\log3 .
$$
Use the principal logarithm, allowed by strict accretivity.
Write $B$ here for the joint skew matrix in the exponent
$A_U$ of first lift (1). An entry $B_{uv}$ has ends in
the cells of $u,v$. The estimates below allow $G_m$ or
$D_m$ in its place. For a fixed number of derivatives,
with cell list $S$ and $\partial_S$ denoting the ordered
operation, we have
$$
 \begin{aligned}
   |\partial_S B_{uv}|&\le C_{|S|}
         e^{-c_{|S|}\operatorname{diam}\{u,v,S\}},\\
   |\partial_S\mathcal L|&\le C_{|S|}
         e^{-c_{|S|}\operatorname{diam} S}\qquad (|S|\ge1).
 \end{aligned}                                                       \tag{1}
$$
A change of all hard data in cells $I$ has difference operator
$\Delta_I$, evaluated at two admitted endpoints with the
same other variables. For two disjoint changes $I,J$ require
all four independent choices admitted. In the estimates
for $\Delta$ of derivatives we differentiate common variables
off the changed sets, or take the same marked derivative
at both values of a changed coordinate. Then
$$
 \begin{aligned}
 |\Delta_I\partial_S B_{uv}|
   &\le C_{|S|}\sum_{x\in I\ {\rm cells}}
                 e^{-c_{|S|}\operatorname{diam}\{u,v,S,x\}},\\
 |\Delta_I\partial_S\mathcal L|
   &\le C_{|S|}\sum_{x\in I\ {\rm cells}}
                      e^{-c_{|S|}\operatorname{diam}\{S,x\}},\\
 |\Delta_I\Delta_J\mathcal L|
   &\le C\sum_{\substack{x\in I,\ y\in J\\\mathrm{cells}}}
                              e^{-c d(x,y)} .
 \end{aligned}                                                       \tag{2}
$$
One can use an extra factor bounding the size of the
change in the first two lines, measured by the largest
coordinate difference in the changed set. Equivalently
one can use the size in each summand at its changed cell.

## 2. Resolvents and traces

For $H$ use the two contours with real parts between
$1/4$ and $14$ and between $-14$ and $-1/4$, with imaginary
parts between $-1$ and $1$. For $L_m$ use the rectangle with
real parts between $1/312$ and $4$, imaginary parts between
$-4$ and $4$. The Hermitian gap of $H$, $\|L_m\|\le2$
and $\operatorname{Re}L_m\ge1/156$ bound the respective
resolvents uniformly, including on the left vertical
segment of the last contour by the real part. For any
real one-Lipschitz cell function $f$, conjugation by
$e^{\alpha f}$ changes $H$ in norm by at most $C\alpha$
for small positive $\alpha$ by the finite stencil. The
resolvent identity and contour integration therefore give
the same change bound for $D_m$, hence for $L_m$ since
$Q$ acts within cells. The same identity for $L_m$
bounds its conjugated resolvent. Taking $f$ to be distance
to the input cell gives an exponential bound on each kernel.
It also gives this bound for the resolvents at every corner
of a comparison of two or four fields.

Each derivative of $H$ has bounded norm and is supported
within a fixed distance of its marks, or vanishes if those
marks cannot hit the same stencil. A difference of $H$
is a sum of such local matrices, at most a fixed number
per changed cell, with norm bounded by the coordinate
change there by smoothness on the logarithm chart.
Derivatives have this same difference property.
The mixed difference of $H$ for disjoint hard sets vanishes
since each hop takes only its own link.

For a resolvent $\mathcal R(z)=(z-K)^{-1}$ at $K=H,L_m$,
the derivative inserts factors $\mathcal R(\partial K)\mathcal R$
and the difference is $\mathcal R_1(K_1-K_0)\mathcal R_0$.
Use the product rule, or its exact telescoping difference
form, before integrating the contours. For a double
difference the second operation either hits a different
resolvent or hits the first insertion. In the latter case
at $K=L_m$ expand the mixed difference of $D_m$ by the
same rule at $H$. It too has both insertions.
All terms for $B$ thus join the ends and every mark by a
chain of exponentially decaying kernels with local insertions.
Terms for the log use $\log z$ on the last contour and
close the chain by a trace. Each such term in (1)–(2)
has at least one insertion in the trace. Start the trace
there. For each assigned list of changed cells keep half
the exponential to pay the diameter, summing the rest by
the bounded row and column sums of $e^{-c d/2}$ on
four-dimensional tori. The bounded number of slots per
cell, fixed contour lengths and number of product terms
are absorbed in the constants. This proves (1)–(2)
including the factor from the size of a change.
In particular a jump between disconnected sectors did
not require integrating a derivative along an intervening
path.

## 3. Frame and single-site dependence

An independent nonroot frame rotates the corresponding
fine rows of $B$ after returning to the original coordinates.
It leaves the retained rows unchanged. Every moment written
as products of entries retains these rotations, which
have norm one. Two functions of entries whose ends are
in disjoint sets use disjoint frame arrays. Their separate
frame averages can then be used inside a hard covariance.
When the sets meet, the frame covariance must be retained.
For example [the frame term §5](../joint65_20261211/overlap_joint_covariance_20261212.md)
can persist at infinite $\beta$ even if the hard gradient
is zero.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
