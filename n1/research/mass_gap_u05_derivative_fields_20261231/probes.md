# Separated measurements and one linear derivative

Fix a programme $P$, a selection $s$ and the ordered fields $Y$.
A [`Probe`](Separated.lean#L27) $p$ consists of the arity $k$, a marked slot $j$, a
label tuple $V$ and a test tuple $f$ with compact, pairwise disjoint
supports. All arities, spectators and slot positions are allowed.
Let $p^\mu$ replace $f_j$ by its **positive** coordinate derivative.
The support can only shrink by [`support_mono`](WeakForm.lean#L26).

Write $a_p(U;i,N)$ for [`read`](Separated.lean#L40). It uses `corrAO` on the original
ordered list with $U$ at $j$, at the selected period index $s.p(i)$
and spacing index $s.c(N)$. The desired derivative reading is

$$
 b_p^\mu(U;i,N)=-a_{p^\mu}(U;i,N).
$$

[`Tiny`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/XiSymmetry.lean#L246) for $F$ means that for every
$\epsilon>0$, eventually in $i$, eventually in $N$,
$\lVert F(i,N)\rVert<\epsilon$. The threshold for $N$ can depend
on $i$. No diagonal sequence replaces the nested quantifiers.
These tests do not need an inner limit at any fixed $i$.

## Off the diagonals

Given one realization `LatticeOpen.Words P O Y G`, put

$$
 T(U)(p)=\int G_k(x;V[j\gets U])\prod_l f_l(x_l)\,dx,\qquad
 B_\mu(U)(p)=-T(U)(p^\mu).
$$

The Lean maps [`table`](Separated.lean#L59) and [`target`](Separated.lean#L61) are complex linear. The
separated word condition gives [`row_tiny`](Separated.lean#L64) and [`want_tiny`](Separated.lean#L108).
The readings at each fixed label differ from these maps by tiny errors.

1. For a kernel $g$ smooth off the diagonals, $g(x)\prod_l f_l(x_l)$
   has compact support. On the product of the closed supports the
   points are pairwise distinct. Outside, the product is locally zero.
   Thus [`density_smooth`](WeakForm.lean#L129) gives global smoothness of the product
   without imposing contact values on $g$.
2. In direction $e_{j,\mu}$ the derivative splits into a kernel term
   and a test term by [`density_rule`](WeakForm.lean#L138). Its integral vanishes by
   [`integral_direction`](WeakForm.lean#L106). Thus [`by_parts`](WeakForm.lean#L162) identifies the kernel
   derivative with the negative test derivative.
3. Subtract the proposed insertion. Its continuous difference from
   the coordinate derivative integrates to zero against every
   separated test product. [`Split.zero_of_sep`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/Split/Fields/Words.lean#L92)
   identifies that difference with zero at every injective configuration.
   [`weak_iff`](WeakForm.lean#L172) proves both directions, on the path that moves
   only $x_j$ by $t e_\mu$.

Consequently [`pointwise_iff`](Separated.lean#L79) gives $T D_\mu=B_\mu$ exactly when
the point condition holds. By [`insertion_iff`](Separated.lean#L130) this is equivalent to

$$
 \forall U,p,\qquad a_p(D_\mu U;i,N)-b_p^\mu(U;i,N)
 \text{ is tiny}.
$$

For an already specified choice of operators, [`goal_iff`](Leaves.lean#L51) is this
test with the quantifiers of the open list. In the direction from
the test to the open leaf, [`goal_of_rule`](Leaves.lean#L48) works **for every**
realization of the words. The reverse direction uses the given
realization, avoiding a vacuous necessity claim.

## One operator at every level

Write $E_n$ for `Label.dim n`. For a single selection and direction,
suppose for every $n$ and $U\in E_n$ that there is some $W\in E_{n+2}$
with $T(W)=B_\mu(U)$. No consistency between choices of $W$ is needed.

Choose a linear lift $S_n$ on a basis of $E_n$, extended to all labels,
and any projection $p_n$ onto $E_n$. Starting with $Q_0=S_0$, use
[`build_step`](Lifts.lean#L48) to set

$$
 Q_{n+1}U=Q_n p_n U+S_{n+1}(U-p_n U).
$$

Applying $T$ gives $B_\mu(U)$ on $E_{n+1}$. The two terms have
the right dimensions, and $Q_{n+1}$ agrees with $Q_n$ on $E_n$.
The projections need no compatibility. Each label eventually belongs
to all later levels. Taking the stable value gives [`filtered_lift`](Lifts.lean#L79),
a single linear operator satisfying [`Raises`](Lifts.lean#L74) on all levels.
This gives the step from separate fits to [`operator_iff`](Separated.lean#L181).

Finally [`table_ker`](Separated.lean#L204) identifies $\ker T$ with the original
`FieldNodes.null G`. [`preserves_null`](Separated.lean#L228) ensures the induced action
on the quotient exists. [`unique_modulo`](Separated.lean#L222) proves its uniqueness
even when there are many lifts. This argument permits dependence on
the selection. The [ordinary profile construction](profiles.md)
addresses the stronger problem of one choice for all selections.
