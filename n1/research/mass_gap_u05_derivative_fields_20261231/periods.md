# Testing the quotient with independent periods

The [ordered criterion](minors.md) concerns one selected limit with
known limiting entries. Here an ordinary field must have a single
relation that works across periods. The entries need not have outer
limits. The distinction affects how to form a determinant.

For $A$ as in [ordinary profiles](profiles.md), a [`Context`](ProfileTests.lean#L40) is
a marked ordinary word with spectators in $A$ and separated tests.
Write $a_p(F;i,N)$ for the result of inserting $F$ in the marked slot.
The hypothesis [`Windows`](ProfileTests.lean#L80) is the following for each context and
each admissible good family, with no common constant required.

* For all sufficiently large $i$, $a_p(F;i,N)$ tends to $x(i)$ as
  $N$ tends to infinity.
* For all sufficiently large $i$, $\lVert x(i)\rVert\le C$.

For a fixed list of $k$ such families $F_a$, stack these responses in
a row $Z_p(i,N)$. Its inner limits $v_p(i)$ are eventually in a compact
set depending on $p$ by [`Windows.boxes`](ProfileTests.lean#L85).

## Order of quantifiers

Choose $k$ contexts $p_j$ **allowing repetitions**, and $k$ strictly
increasing period maps $\ell_j$. Use [`sampleMatrix`](PeriodLimits.lean#L133) to form

$$
 M_{ja}(i,N)=a_{p_j}(F_a;\ell_j(i),N).
$$

Every row uses the same spacing index $N$, and every entry of a
given row uses the same period. Different rows can use different
periods. The condition [`Thin`](PeriodLimits.lean#L139) says $\det M$ is tiny for every such
choice. In particular the $\ell_j$ are fixed before testing
smallness. The threshold for $N$ may depend on $i$.

The key equivalence [`thin_iff`](PeriodLimits.lean#L190) says precisely

$$
 \mathrm{Thin}(Z)\quad\Longleftrightarrow\quad
 \exists c\in\mathbb C^k,\ c\ne0,\quad
 \forall p,\quad
 \lim_{i\to\infty}\lim_{N\to\infty} Z_p(i,N)c=0.
$$

The right side requires the same complex column $c$ for all periods
and all contexts. Its product with the row is bilinear. By
[`ordinary_iff`](ProfileTests.lean#L104) this is exactly dependence in the ordinary quotient
by $Z=\mathrm{OneMap.null}(tr,A)$.

## Proof

A [`Cluster`](PeriodLimits.lean#L63) consists of one context, a strictly increasing period
subsequence and its limiting inner row. The compactness in [`Boxed`](PeriodLimits.lean#L25)
implies that the displayed zero limit for a fixed $c$ is equivalent
to every cluster row killing $c$, by [`cluster_iff`](PeriodLimits.lean#L74).

Take any $k$ cluster rows. Each carries its own period subsequence.
By [`tiny_cluster`](PeriodLimits.lean#L92) the measurements differ from these prescribed
rows by tiny errors. The determinant converges in the same sense.
Thus thinness forces the determinant of *every* such tuple to vanish.
By [`singular_iff`](PeriodLimits.lean#L109) there is a common nonzero annihilating column.
This proves [`Thin.relation`](PeriodLimits.lean#L142).

Conversely, fix a tuple $p_j,\ell_j$. The inner determinant limit
follows by continuity and finiteness from [`Boxed.thin_limit`](PeriodLimits.lean#L152). All
cluster matrices of the resulting inner matrices have a common
nonzero null column. They lie in a finite product of compact row
sets, so their determinants being zero forces convergence to zero.
This gives [`thin_of_relation`](PeriodLimits.lean#L168). It uses no estimates uniform over
the set of all contexts.

The [two-column example](checks.md) proves that requiring all the
period maps to be equal would lose one implication.

## The two sizes required for a schedule

At each level take $d_n=$ [`freeSize`](Saturation.lean#L188).

* [`SmallMinors`](ProfileTests.lean#L121) requires thinness for every $d_n+1$ admissible good
  families. It gives the upper dimension bound by [`small_iff`](ProfileTests.lean#L129).
* [`LargeMinor`](ProfileTests.lean#L125) requires some $d_n$ labels in $E_n$ for a covariant
  schedule with a determinant that is **not** tiny. Equivalently, for
  fixed choices of labels, contexts and increasing maps, there is a
  fixed $\epsilon>0$ and arbitrarily large $i$, then arbitrarily large
  $N$, at which $|\det M|\ge\epsilon$. See [`large_witness`](ProfileTests.lean#L142) and
  [`large_iff`](ProfileTests.lean#L134).

In [`Data`](ProfileTests.lean#L173) the attaining schedule can vary with the level and must
send $E_n$ into $A$. Under stability and windows, [`data_iff`](ProfileTests.lean#L245) proves
that these two tests are necessary and sufficient for one complete
covariant schedule. [`one_schedule`](ProfileTests.lean#L196) chooses it and the four
derivative operators before the remaining parameter $t$ of the
programme. For an already admitted covariant prescription,
[`fixed_iff`](ProfileTests.lean#L287) and [`fixed_uniform`](ProfileTests.lean#L299) require its own fields to realize
the lower bound and leave that prescription unchanged.

Neither test is a claim about the sign of a single finite-lattice
determinant. In particular, nonvanishing somewhere at each finite
cutoff would allow the determinant to tend to zero.
