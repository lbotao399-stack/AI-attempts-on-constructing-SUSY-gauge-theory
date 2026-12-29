# Two substitutions on the same measured product

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Ray proof input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/46622d59faa4cd044486d96bc945b4dd98f239e8).

## 1. Domain

Use [Rays §1](../overlap_e12_individual_fermion_rays_20261229/cuts.md)
and [Action §§1–4](../overlap_e12_individual_fermion_rays_20261229/action.md).
Keep the massless $SU(2)$ adjoint Majorana half-overlap, periodic
gauge, four antiperiodic spin directions, smooth fitted collar
times the Wilson weight, fixed orientation, positive exponent,
trivial imposed center and zero angle. Keep all saturations and
one signed vacuum division. Use the increasing schedule and its
almost-every-coupling and zero-energy selections. First remove
the cutoff at fixed selected physical period $d$. Use the original
local period limit subsequently. Keep the hypotheses of the
cited estimates, in particular the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16, 118–120, including Proposition 118.6 and Lemma 118.7,
pp. 954–955, PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

At first use the full exterior output and history through
a fixed sufficiently late level $t$ as in
[Frames §1](../overlap_adjoint_20261205/overlap_frame_contacts_dec29.md).
Use its original measured graph $W$ or $W_0$, and all the
families of Action. The gauge averages, ordered output and
joint bounded observation are spectators to the marks here.
Use the tree and extra rows of
[Tree §1](../overlap_adjoint_20261205/overlap_tree_compensation_dec29.md)
with the pointwise restriction removed by Frames. At fixed
cutoff $N$ put $a=a_N$, $y=x_N$, $n=d/a$. In particular the
four- and six-run cells have fine sides $h$ at least $H_N$ of
[Means (5)](../overlap_adjoint_20261205/overlap_shrinking_means_dec29.md).
The profile in such a cell may change with the cutoff, subject
to the original deterministic square budget and supremum bound.
The same freedom holds for the indicated tree rows including
$h=1$. Normalize the bounds to one, recovering general bounds
by multilinearity. Include both spin choices, any fixed number
of the fixed-anchor rays and the local columns of
[Local tangents](../overlap_adjoint_20261205/overlap_local_tangents_dec29.md).

Use field order. Write $[U]_N$ for the unvaried coefficient
measure with all the original prescriptions applied to a
word $U$. For instance $[E_iE_jY_kY_l]_N$ uses the combined
corrected equation square on the two equations. It is important
that the brackets always act **last**. On the label space
use the ordinary supercommutative product with distinct
sources for repeated positions until the coefficient is taken.
The calculation also works on the ordered words before
passing to graded permutations. Use the field conversion and
the output order of
[Basic §4](../overlap_adjoint_20261205/overlap_joint_schedule_limits_dec26.md)
once on the whole list.

## 2. Formula

For a fixed smooth commuting spin test $\epsilon$ let
$f=\epsilon^TC$ with the original charge matrix $C$. Put
$B_p=\gamma_\rho\gamma_\sigma P_+$ and $T_p=B_p C^{-1}$
for increasing planes $p=\rho\sigma$ on the positive output.
Keep the units of Tree (1). Write $H_p(u),E(u),Y(u)$
for its six-run clover, equation and ordinary rows with all
discrete spatial and color data in $u$. An additional spin
covector of an ordinary row will be denoted by $b$, and
$u f B_p$ means pointwise multiplication in the original
lifts, with the spin transitions. Define the following
two odd substitutions. The displayed arrows are their
only nonzero generator values.

$$
\begin{aligned}
 D_H H_p(u)&=E(u f B_p),\\
 D_Y Y(u b)&=\sum_{p\ \mathrm{increasing}}H_p(u f T_p b^T).
\end{aligned}                                                       \tag{1}
$$

In particular $D_Y$ is zero on an ordinary row belonging
to a different path family. Expand vector data by linearity.
The six-run $Y$ here has no noisy component. The coefficient
of a replacement is bounded in the same row norms by a fixed
multiple of the original norm. Both substitutions use the
odd Leibniz rule. On a specified set $L$ of positions sum
only the corresponding single replacements with the sign of
the preceding odd positions. Use the corresponding reflected
spin maps, transition matrices and phase in (1) for the other
output as in
[Compensation §§1–2](../overlap_adjoint_20261205/overlap_equation_compensation_dec29.md).

Use $G$ and $\kappa>0$ of Compensation, with $\kappa$ the
clover variance. Write $d_N=g\sqrt a Z_N/(h_Nt_N)$ and
$q_N$ for the fitted quantities there. For the operations
in Action, **including** its incident removals, the following
table gives replacements by actual unmarked coefficients.
A row can act at one position or on a specified subset.
All errors in the table are bounded in full coefficient
variation by $C_{t,d}y^{-1/60}$ at fixed degree and data.

| Operation on $U$ | Replacement inside $[\,\cdot\,]_N$ |
|---|---|
| Gauge $\mathcal G^0$ | $-d_N G D_H U$ |
| Gluino $\mathcal L^0$ | $-2d_N D_Y U$ |
| Added equation $\mathcal D$ | $D_H U$ |
| $\mathcal G=\mathcal G^0+d_N(G-2\kappa/q_N)\mathcal D$ | $-2d_N\kappa D_H U/q_N$ |
| Positive derivative $-q_N\mathcal G-\mathcal L^0$ | $2d_N Q U$, where $Q=\kappa D_H+D_Y$ |

The equation row of the table is exact in the enlarged
stack. The table holds also with a fixed list $I$ of
physical polynomial insertions at the retained start, its
sublists, translation scalars and the ordered transfer to
$s<t$. The error constant can then depend on $s,t,d,I$.
The application concerns one marked action. It allows the
input of that action to be a word produced by other
**label substitutions**. It requires no interchange of
microscopic differentiations.

## 3. Proof in coefficient variation

At the comparison stage use the same fine product Haar
variables as in Frames, retaining their actual common
products. In its passive clover entries replace the
unmarked scalar means by $\kappa\delta_{pp'}$ using
[Curvature (6)](../overlap_adjoint_20261205/overlap_local_ward_curvature_pairs_dec28.md).
This costs $O_{t,d}(y^{-1/60})$ by
[Estimates §5](../overlap_adjoint_20261205/overlap_tree_estimates_dec29.md),
including the deterministic aligned-path bound there.
Use that bound on the new six-run rows as well. Leave
every other passive entry unchanged. Call the resulting
measured evaluation at given fine Haar links $\tau_N$.
It is a Wick rule with the mixed field sign minus, the
original births, no equation square in the pairing, and
the indicated scalar or link functions for gauge averages.
The term Wick here refers only to this explicit pairing
rule. The original measures in the table are interacting.

Write $K_N(u,v)$ for the six-run spatial Gram entry. For
component data, multiply the two normalized profiles
$c_{h,X} h^{-2} f_{h,X}$ at a common site and use the
connector from the second to the first root in Tree §3.
Sum over the roots, widths and sites, with their actual
color contractions. The passive $H_p,H_{p'}$ entry is
$\kappa\delta_{pp'}K_N$ and the $E,Y$ entry is $-K_N$
with $C^{-1}$ on the spin arguments. In particular, in
$\tau_N(D_H U)$ the new equation must hit a six-run
ordinary, yielding the negative of the active entry
in Tree §3. The derivation sign cancels the sign moving
the equation to the front. Its partner moves first among
the old odd letters. In $\tau_N(D_Y U)$ the new clover
must hit an old clover. Its plane contraction selects
that plane and gives $\kappa$ times the same active
entry, with the same partner sign from the derivation.
Every complementary pairing, including shared births,
is identical. These are identities before the graph
projection. In particular

$$
                   \tau_N(Q U)=0                                   \tag{2}
$$

on the full word at **every** argument of this comparison.
The statement holds for each spin test, by linearity.
On partially marked words the two coefficients of a
fixed active pair are $-\kappa$ at the clover and
$+\kappa$ at the ordinary. Repeated slots are counted
by position. There is no factor from a color trace.

Use Action (1) on each of the actual individual variations
and its unvaried estimate on the substituted word. The
comparison expressions agree by the preceding identities.
All prefactors are bounded on the selected tail including
$q_N^{-1}$. This gives the table by the triangle inequality.
In particular the equations and passive entries in the
substitute are the **actual** corrected product, including
the altered incidences. Nothing in this argument drops a
shared counterterm from a singly marked product.

Apply the fixed physical operators of
[Sewing §1](../overlap_adjoint_20261205/overlap_joint_schedule_sewing_dec26.md)
in their prescribed order. Their costs are bounded at fixed
$t,d,I$ by
[Products (12)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md).
This proves the retained version. To pass from a substituted
word to its measured factor times the microscopic physical
marginal, the additional error is
$C_{s,d,I}(a_s/a_{t-1})^{-1/20}$ by Action §4.
The charge multipliers in the table retain the original
plateau calibration. No normalization is set on the new
test.

## 4. Why the two operations need a separate argument

Suppose $U$ has vanishing readings against every permissible
complement. Equation (2) moves $Q$ to the complement with
the graded sign. This proves the same assertion for $Q U$,
provided the test class is stable under (1). It gives just
one relation for $D_H U,D_Y U$. Even their individual means
can be nonzero on a general word. A rescaling $S_c$ of **all
six-run clovers** by a real $c\ne0$, fixing all other letters,
satisfies

$$
             S_c Q S_{1/c}=c^{-1}\kappa D_H+c D_Y.                 \tag{3}
$$

An arbitrary rescaling need not preserve the mean of a word.
[Probes](probes.md) and [Descent](descent.md) show why it
does preserve the relevant simultaneous null readings. The
argument uses the same allowed measurement products even
when a clover covariance is hidden by projection to $W_0$.
