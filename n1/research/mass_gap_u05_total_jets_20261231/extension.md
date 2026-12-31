# Extending the tables one level at a time

Suppose $T$ is an admissible linear table on the labels and its
derivative rule holds up through output level $n+1$. Thus
$T(D_\mu V)=S_\mu T(V)$ whenever $V\in E_m$ and $m+2\le n+1$.
The structure [`Stage`](Relations.lean#L42) keeps the power bounds at all levels
even when the derivative equations hold only up to the specified
level.

## The exact one-step obstruction

Write $U=(U_\mu)$ for a four-component [`Current`](Relations.lean#L54). Put
$$
 dU=\sum_\mu D_\mu U_\mu,\qquad
 d_TU=\sum_\mu S_\mu T(U_\mu),\qquad
 C_n=E_{n+1}+d(E_n^4).
$$
These are [`divD`](Relations.lean#L62), [`divS`](Relations.lean#L67) and [`cover`](Columns.lean#L88). Both
$E_{n+1}\subseteq C_n$ and $C_n\subseteq E_{n+2}$ hold.
An extension on the prescribed part has to send
$$
 V+dU\longmapsto T(V)+d_TU,
 \qquad V\in E_{n+1},\quad U\in E_n^4.
$$
For this formula to be single-valued the exact condition is
$$
 U\in R_n=\{U\in E_n^4\mid dU\in E_{n+1}\}
 \quad\Longrightarrow\quad T(dU)=d_TU.
$$
Comparing the decompositions of $dU$ gives necessity. Conversely
the readout vanishes on the kernel of the assembly map, hence
factors through its range. See [`relations`](Relations.lean#L121), [`Prescribes`](Columns.lean#L106),
[`Consistent`](Columns.lean#L110), [`factor`](Columns.lean#L60) and [`consistent_iff`](Columns.lean#L113).
The factor can be extended linearly to the ambient space.
Only its values on $C_n$ enter the construction.

## What is automatic

Let $G_n$ be the linear span of

1. currents in $E_m^4$ for $m<n$,
2. $e_\mu D_\nu W-e_\nu D_\mu W$ for $W\in E_m$, $m+2\le n$.

These are [`generated`](Relations.lean#L117) and [`curl`](Relations.lean#L106). The first kind is covered
by the old rule. For a curl, $d$ gives zero by [`divD_curl`](Relations.lean#L113) and
$d_T$ gives zero by commutation of the two test insertions.
Consequently $G_n\subseteq R_n$ by [`generated_le`](Relations.lean#L127) and
[`Stage.descend`](Columns.lean#L44) proves consistency throughout $G_n$.

[`Syzygies`](Relations.lean#L138) means $R_n=G_n$ at every $n$. A syzygy here is a
linear relation between leading derivative columns. Because
[`finite_relations`](Relations.lean#L158) holds, the nonnegative integer
$\dim R_n-\dim G_n$ detects equality exactly. See [`defect`](Relations.lean#L163),
[`defect_zero`](Relations.lean#L166) and [`syzygies_iff`](Relations.lean#L175). One can still have
consistency for particular data without knowing the general
equality.

## Keeping both power bounds and symmetries

Choose a retraction $q_n$ of the full label space onto $C_n$.
The subspace is stable under parity and reflections. On the
current components use the direction signs in [`reflVec`](Splitting.lean#L30).
They cancel the signs of the derivatives by [`divD_refl`](Splitting.lean#L37) and
[`divS_refl`](Splitting.lean#L115). Averaging a linear retraction by these symmetries
preserves its image constraint and its identity on $C_n$.
This gives [`exists_split`](Splitting.lean#L68), including the semilinear
reflections.

Let $A$ be the prescribed readout and $B$ an admissible
covariant input. Define [`patch`](Recursion.lean#L31) by
$$
 V\longmapsto A(q_nV)+B(V-q_nV).
$$
It agrees with $T$ at all old levels, sends derivatives to the
prescribed values, and agrees with $B$ on $\ker q_n$. The
covariance on $C_n$ follows from the readout formula. Only this
covariance is used for $A$. For $V\in E_m$ with $m\le n+1$
the old value has its original bound. For $m\ge n+2$ the first
term has the $n+2$ bound by [`Prescribes.good`](Recursion.lean#L66), and the second
argument lies in $E_m$. The passage to a higher bound is
[`good_raise`](Relations.lean#L30), which uses the freedom in $\epsilon$.
Together [`patch_sym`](Recursion.lean#L43), [`patch_good`](Recursion.lean#L80) and [`patch_stage`](Recursion.lean#L92) give
the forward direction of [`step_iff`](Recursion.lean#L110). The reverse direction
follows from [`must_consist`](Recursion.lean#L101).

## All levels

Given [`Splits`](Recursion.lean#L132) and covariant [`Seeds`](Recursion.lean#L138), start with the zeroth
input on $E_1$ and use input $n+1$ on
$E_{n+2}\cap\ker q_n$. There is no condition requiring agreement
of the seeds elsewhere. Under [`Syzygies`](Relations.lean#L138), [`Syzygies.tower`](Recursion.lean#L152)
carries out the recursion and [`Tower.glue`](Extension.lean#L42) takes the stabilized
values. Each individual coefficient is fixed at a finite step.
No bound uniform over all engineering dimensions is used.

The resulting prescription satisfies [`Matches`](Extension.lean#L34).
Any two solutions agreeing through $E_{n+1}$ must agree on $C_n$
by [`Compatible.agree_cover`](Extension.lean#L100), then on its complement by the new
input. This yields [`Matches.agree`](Extension.lean#L108), [`matches_unique`](Extension.lean#L121) and
[`Syzygies.unique`](Extension.lean#L136). Uniqueness concerns the tables for the
chosen splittings and data. The splittings are auxiliary choices.
