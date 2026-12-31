# From one-row estimates to ordered even words

[Statement and notation](README.md) · [Entry](SeaRoster/Result.lean) · [Sources](SOURCES.md)

All field algebra below is at a fixed regulator. Work first on the support of the original gauge factor. The bounds for density-weighted coefficients extend by zero off it. Integrate once at the end.

## 1. Projected exterior words

Let $f$ be an ordered list of $k$ rows. For a tuple $p$ of $k$ native heights let $W_p(m)$ denote the unnormalized field word with rows $f_i E_{p_i}$. On an unaltered roster, summation over all tuples restores the original coefficient. Expand the projected rows in the specified orthonormal eigenframe, using the original field ket and the original occupied readout. Each term assigns a basis column to every inserted row. A repeated column kills the exterior product by alternation. A zero component kills the scalar multiplier. Thus

* a nonzero coefficient requires an injection of slots into columns at their specified heights,
* the injection can use only columns visible to the assigned rows.

These conclusions hold at every mass, including singular configurations at zero. They precede any expansion into contractions. See [Rank](SeaRoster/Rank.lean), [Complete](SeaRoster/Complete.lean) and [Visible](SeaRoster/Visible.lean).

Write $k=2d$. For $m>0$ use the actual inverse at that mass. The charge intertwining of the height projections and commutation with the raw covariance force equal heights on the two ends of each nonzero contraction. Write $B$ for this diagonal labeled line, in the original ordering. With two final rows $u,v$ following a list $f$ of length $2j$, the normalized expansion satisfies

$$
P_B(f,u,v)=B(v,u)P_B(f)-\sum_{i<2j} B(v,f_i)P_B(f[i\leftarrow u]),\qquad P_B(\varnothing)=1 .
$$

Labels follow their rows in every term. Moving $u$ into the vacated position absorbs the other permutation signs. This is the occupied field contact identity applied to the last slot. Multiplying by the vacuum gives $W_p(m)$. Induction also shows that multiplying every line by one scalar for each of its two slots multiplies the expansion by the product over all slots. See [Diagonal](SeaRoster/Diagonal.lean), [Expansion](SeaRoster/Expansion.lean), [Polynomials](SeaRoster/Polynomials.lean) and [Homogeneity](SeaRoster/Homogeneity.lean).

## 2. A continuous representative at zero

Write $s_c=\sqrt{1-c^2}$ and $r_m(c)=\sqrt{c^2+m^2s_c^2}$. Choose any height-respecting injection when one exists. The vacuum is the product, over the whole frame, of $r_m(c_j)^{1/2}$ by the fourth-root Gram formula and the physical orientation. Remove the columns used by the injection. The product $Q_p(m)$ over the remaining columns is continuous, nonnegative and nondecreasing on $[0,t]$. The multiplicities removed at every height are fixed by the tuple. For positive mass,

$$
p_m=Q_p(m)\prod_i r_m(p_i)^{1/2},\qquad
W_p(m)=Q_p(m)P_{\widetilde B_m}(f),\qquad
\widetilde B_m(c,c)=r_m(c)B_m(c,c).
$$

The normalized line at the right is precisely the continuous contact plus centered reading in [SeaFour](../overlap_d01_four_measurements_20261231/SeaFour/Line.lean). Its value at the origin of a kernel line is assigned by the one-sided angle limit. The original occupied word is continuous by its finite construction. Taking any positive grid tending to zero proves the formula at zero, without inversion there. An unused zero column forces the value to vanish. When no injection exists, use the identically zero **whole** word. See [Factor](SeaRoster/Factor.lean), [Regular](SeaRoster/Regular.lean), [Exact](SeaRoster/Exact.lean).

For a path with cost $C$ and variation multiplier $v$, both the supremum and every ordered mesh variation are bounded by $C$ and $vC$, respectively. The product rule follows by telescoping two values, so costs multiply and multipliers add. Each raw normalized line on a diagonal block costs at most

$$
r_t(c)(1+\omega_c)\|fE_c\|\|hE_c\|,\qquad \omega_c=s_c/r_t(c),
$$

with multiplier 3. The charge partner has the same projected norm. The spare vacuum contributes cost $Q_p(t)$ with multiplier 1. Every matching uses all slots once. Recombining the radial factors gives $p_t$, independently of the matching. Thus the cost for the original projected word, including the gauge factor, is bounded by $g p_t$ times the unsigned recursion with diagonal entries $(1+\omega_c)\|fE_c\|\|hE_c\|$ and multiplier $1+3d$. This calculation uses the absolute recursion **after** deciding whether the complete word has a column injection. See [MatrixPath](SeaRoster/MatrixPath.lean), [Native](SeaRoster/Native.lean) and [Price](SeaRoster/Price.lean).

## 3. Joint selection and counting

Set $A_c=\sum_i\|F_i E_c\|^2$ and $E=\sum_c\omega_c^2 A_c$. Then $\sum_c A_c\le D_*$ and $E=\sum_i\|F_i K_t\|^2$. By row synthesis and Cauchy, $\|fE_c\|^2\le A_c$ even after seeing every label. Replace the unsigned entries by $\mathbf 1_{c=e}w_c$. For raw words take $w_c=(1+\omega_c)A_c$. For individual centered matching terms at $t$, the exact diagonal line bound gives $w_c=\omega_c A_c$. This latter argument uses the positive-mass inverse directly and does not require the injection test. See [Frame](SeaRoster/Frame.lean), [Mirror](SeaRoster/Mirror.lean), [Centered](SeaRoster/Centered.lean).

Let $T=\sum_c w_c$ and $H\ge\sum_{c\ge b}w_c$. Sum the unsigned recursion over tuples having at least $2s-1$ high slots, with the unrestricted convention at $s=0$. Nonzero terms have an even high count. Write the result as $F_{d,s}$. Peeling off the last pair gives $2d-1$ possible partners and a bijection of each labeled choice with the smaller tuple and the two erased labels. For $s>0$ we may charge the erased pair as an arbitrary pair if the remaining budget is already met, or as a marked high pair if one less is needed. Hence

$$
F_{d,s}\le (2d-1)(T F_{d-1,s}+H F_{d-1,s-1}),
\qquad F_{d,0}\le(2d-1)!!T^d.
$$

An impossible budget contributes zero. Equivalently mark $s$ high pairs among the $d$ pairs. Pascal's identity yields

$$
F_{d,s}\le (2d-1)!!\binom ds H^s T^{d-s}\qquad (0\le s\le d).
$$

This is counting over all tuples after pointwise domination. There is no factorization hypothesis on the selected rows. The label rearrangements, including the replacement of an earlier row by the penultimate row, are in [Coordinates](SeaRoster/Coordinates.lean), [Choice](SeaRoster/Choice.lean), [Children](SeaRoster/Children.lean) and [Binomial](SeaRoster/Binomial.lean).

## 4. One integration and the remaining support

Take $d=s+2$. The centered choice gives $H=D_*/b$ and $T^2\le D_* E$. The raw choice gives $H=(1+1/b)D_*$ and $T^2\le 2D_*(D_*+E)$. Both follow from $\omega_c\le 1/b$ on high labels and weighted Cauchy. The signed singleton identity integrates $g p_t E$ for these same rows against the same measure. Thus the two constants in the [statement](README.md) follow immediately. The vacuum part for raw fields uses the prescribed link marginal. A separate mesh per tuple still has the same pointwise bound before integration. For a moving divisor, $Z_0/Z_m$ has cost one and multiplier one, by positivity and monotonicity of the physical vacuum. Multiplication by $Z_t/Z_0$ finishes the estimate. See [Singleton](SeaRoster/Singleton.lean), [Action](SeaRoster/Action.lean), [Sampling](SeaRoster/Sampling.lean) and [Normalization](SeaRoster/Normalization.lean).

If a raw tuple fails the high test, its high count is at most $2s-2$. It therefore has at least six low slots. The injection from Section 1 forces six **distinct** visible low columns if the coefficient is nonzero. [Six](SeaRoster/Six.lean) and [Cut](SeaRoster/Cut.lean) prove the resulting reduction of the full sum.

A first energy moment alone does not bound an arbitrary product of three low line envelopes. On an event of probability $1/M^2$ let all three envelopes equal $M$ and make them zero elsewhere. Each square has expectation one, but the product has expectation $M$. This is a limitation of that moment argument. Whether an actual ordered low word on the interacting law obeys a better estimate is a separate problem.
