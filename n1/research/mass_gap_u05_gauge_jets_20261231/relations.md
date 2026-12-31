# Vanishing of the obstruction in all dimensions

Let $R_n,G_n$ be as in [the problem](task.md). In this section
$U\equiv V$ means $U-V\in G_n$. An axis of the current counts as
an extra index. Define [`Operators.T`](Currents.lean#L112) by
$$
 (T_j U)_k=N_j U_k+[k=j]U_k.
$$
By [`Operators.T_div`](Currents.lean#L145) one has $dT_j=N_j d$. This proves
[`Operators.T_rel`](Currents.lean#L155). On a curl with directions $a,b$ this action
replaces its input $V$ by $(N_j+[a=j]+[b=j])V$. Consequently
[`Operators.T_curl`](Currents.lean#L179) and [`Operators.T_gen`](Currents.lean#L194) show that it acts
on relation classes. The $T_j$ commute by [`Operators.T_comm`](Currents.lean#L163).

## Four steps suffice for one axis

Say $U\in R_n$ is supported on $\{i\}\cup I$ with $i\notin I$.
Then
$$
 D_i U_i=dU-\sum_{k\in I}D_k U_k\in W(I,n+2)
$$
by [`Supported.isolate`](Currents.lean#L57). If $U_i\in W(I,n)$, its lower part
can be removed by a lower current, and each term $D_k V$ can be
removed by subtracting $e_iD_k V-e_kD_i V$. The latter change
affects only one other component, in $I$. [`allowed_lift`](Currents.lean#L71) and
[`remove_column`](Currents.lean#L100) therefore give a congruent relation supported
on $I$.

Fix $j$ and start with all four axes.

1. The $j$ component of $(T_j-1)U$ is $N_j U_j$. Taking $I$
   to be the three other axes, [`Operators.diagonal`](Diagonal.lean#L100) puts this
   component in $W(I,n)$. Remove it.
2. In any relation now supported away from $j$, choose a remaining
   axis $i$ and call the other remaining axes $I$. Applying $T_j$
   puts $N_j U_i$ in the $i$ component. Both $j$ and $i$ are outside
   $I$, so [`Operators.shear`](Diagonal.lean#L129) puts this component in $W(I,n)$.
   Remove it without changing the vanishing of the $j$ component.
3. Iterate. [`Operators.prune`](Spectrum.lean#L51) proves this by induction on the
   size of the support, with [`Operators.transfer`](Spectrum.lean#L45) accounting for
   the intervening subtractions.

After three such removals the support is empty. This gives
[`Operators.annihilate`](Spectrum.lean#L73) for each of the four axes,
$$
 T_j^3(T_j-1)U\equiv0 .
$$

## The total count cannot fit

If the quotient contained a nonzero class, choose one. For a fixed
$j$ either applying $T_j$ kills the class, or we can apply it and
keep a nonzero class. After at most three applications the surviving
class is fixed by $T_j$. Stopping just before a zero gives an
eigenvalue 0. In both cases the eigenvalue is in $\{0,1\}$.
[`Operators.find_bit`](Spectrum.lean#L102) makes the argument using only congruences.
Earlier eigenvalue equations survive by [`Operators.stable`](Spectrum.lean#L96).
Thus [`Operators.find_on`](Spectrum.lean#L119) and [`Operators.bits`](Spectrum.lean#L139) give one
$U\notin G_n$ with $T_j U\equiv b_j U$ simultaneously, where
$\sum_j b_j\le4$. This avoids an assumption of diagonalizability.

Let $Q$ count gluino letters componentwise. Every raw word has
weight twice its spacetime index count plus three times its
gluino count. The exact word identity [`balance_word`](Weights.lean#L280) gives
[`balance_raw`](Weights.lean#L289) and [`X_weight`](Action.lean#L205) modulo lower levels. The current
index adds one by [`Operators.total`](Spectrum.lean#L156). For $n>0$ we get
[`Operators.leading`](Spectrum.lean#L161),
$$
 \sum_j T_j U+\tfrac32 Q U\equiv(n/2+1)U .
$$
The [gluino contraction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/Contraction.lean#L155) gives
$QU\equiv0$ for every relation. Compare [`Operators.balance`](Spectrum.lean#L172) with
[`Operators.sum_eigen`](Spectrum.lean#L149). If $n>6$, the scalar $n/2+1$ exceeds
4. The difference is nonzero, so $U\equiv0$, a contradiction.
This proves [`Operators.high`](Spectrum.lean#L179).

## The endpoint

At $n=6$ the numerical argument allows equality. After setting
the gluinos to zero any surviving word has at most one curvature
letter, since two would cost at least eight. The sum of the identity
and the three adjoint half turns is zero on a single color vector
by [`single_turn`](Low.lean#L29) and [`color_single`](Low.lean#L40). On an invariant polynomial
it is four times the identity. Therefore [`pure_trace`](Low.lean#L53) and
[`pure_low`](Low.lean#L74) give zero for the entire pure part. By [`low_labels`](Low.lean#L81)
this includes every lower level.

The [positive-degree theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/Contraction.lean#L166) now
applies to the whole relation. Combining both ranges gives
[`Operators.exactness`](Low.lean#L87), [`syzygies`](Exactness.lean#L41), [`pure_relations`](Exactness.lean#L48),
[`relations_equal`](Exactness.lean#L43) and [`defect_vanish`](Exactness.lean#L46). This is an exact
statement about leading linear relations on the smooth quotient.
