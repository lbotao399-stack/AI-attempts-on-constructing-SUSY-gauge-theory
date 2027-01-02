# From measured thin fields to one simultaneous approximation

We use equations (1), (2) and (24)–(27) of [Schedule generation](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md). Fix a homogeneous label $v$ of dimension $w\ge5$, a test $f$ supported compactly inside the positive open region $U$, and a finite list $L$ of allowed exterior words. The grade in the code is $k=2w$. The list, including the exact exterior words, stays fixed throughout this argument.

## The infimum uses one polynomial

Let $W$ be the limiting word functional and $\theta$ the word reflection from the positive side. The kernel $W(\theta u\,v)$ for forward words has a Hilbert realization $\rho$ by [existence](TargetThinQuotient/Realize.lean). That argument uses the positive forms and their Hermitian symmetry. The identity auxiliary action in the kernel construction has no physical significance.

For any interior word $t$ form the column $B(t)=(\rho(tu))_{u\in L}$ in a finite product with the sup norm. In the code the coordinates are positions, so repeated words are allowed. Extend $B$ by linearity to finite formal sums. Let $S$ be the span of such columns on words of length at most four in lower grades, including the unit, with the support and separation conditions of [lower](TargetThinQuotient/Lower.lean). Let $Q$ be the quotient map by $S$. The column is formed **before** taking the span. With one real coordinate of the norm for each spectator, [uniform](TargetThinQuotient/Lower.lean) and [exact_inf](TargetThinQuotient/Infimum.lean) give

$$
 \|QB(t)\| = \inf_E \max_{u\in L}\|[(t-E)u]\|.
$$

Every element of $S$ comes from a finite sum $E$. An independent choice of $E$ in each coordinate could give a strictly smaller error. With two coordinates and only the line spanned by $(1,1)$, the vector $(1,0)$ has independent errors zero and simultaneous error $1/2$. The empty list gives the zero seminorm.

The quotient can be non-Hausdorff. A strictly larger tolerance is sufficient to extract a genuine $E$ by [extract](TargetThinQuotient/Slack.lean). Consequently vanishing of the seminorm is equivalent to the estimate with any prescribed positive tolerances approaching zero when there is no separate constraint on the coefficients of $E$. [characterization](TargetThinQuotient/Characterization.lean) proves this for the existential scale in the original estimate. The quantitative argument below keeps the specified scale $M=M_{0,q}$.

## What is measured

For each cell $j$ write $T_j$ for the map from the coefficient space $B_0$ to the polynomial on the common thin profile. The code requests linearity only after pairing each output, in the presence of each spectator, against all forward words. The same test defines equality of polynomials. By [read_eq](TargetThinQuotient/Tested.lean) it gives equality of the columns. Indeed the difference in each coordinate is a finite combination of forward vectors and is orthogonal to each of them. The argument needs no density statement.

Write $P=\exp(C(1+\log\log X_q)^3)$ and use a nonnegative constant $A$ for fixed normalization and lifting costs. Set

$$
 \kappa=P M^{-(w+1)+8/100},\qquad D=P A M^{w-4+1/100}.
$$

Fix free columns $a_i$, null columns $n_i$ and fixed representatives $u_i$ with $u_i-a_i$ in the span of the null columns. The two original lists together must span $B_0$. The [cell comparisons](TargetThinQuotient/Compare.lean) require the following data for every cell, uniformly in $j$.

1. For each $i$ in the free list, there is an $e$ of norm at most $\delta_q$ such that $T_j(u_i+e)$ equals an allowed lower polynomial plus a residual with reflected norm at most $\kappa$ in every coordinate. In §8 this is the top component of the tuned insertion in (25).
2. For each $i$ in the null list, there is an $e$ of norm at most $\delta_q$ such that $T_j(n_i+e)$ equals an allowed lower polynomial under the same bra tests. The scalar term is allowed here.
3. For the actual local summand $z_j$ of the profile decomposition, there is a $y$ of norm at most $PD$ such that $z_j-T_j(y)$ is lower up to a residual of norm at most $\kappa D$ in every coordinate.

The corrections and polynomials can vary with $q,j,i$. In a fixed comparison the lower polynomial must work in the entire product. The [grid condition](TargetThinQuotient/Grid.lean) requests at most $AM^4$ cells and equality of the target with their sum modulo lower columns. These are pre-quotient statements. The analytical construction of the columns with these properties, including their uniformity as the number of cells grows, is a separate input.

## Stability and powers

The adjusted lists $u,n$ still span by [adjusted](TargetThinQuotient/Spanning.lean). Finite-dimensional surjectivity of synthesis gives a constant $K>0$ such that every vector has an expansion in these lists with sum of absolute coefficients at most $K$ times its norm. [coefficients](TargetThinQuotient/Coefficients.lean) derives this even for redundant lists.

Put $A_j=QB T_j$. This linear map is continuous by finite dimensionality. By the first two comparisons, every unperturbed column has image of norm at most $\kappa+\delta_q\|A_j\|$. Hence

$$
 \|A_j\|\le K(\kappa+\delta_q\|A_j\|),\qquad
 \|A_j\|\le 2K\kappa \quad(K\delta_q\le1/2).
$$

This is [recover](TargetThinQuotient/Recover.lean). Only convergence $\delta_q\to0$ is required. The third comparison now bounds each projected local column by $(1+2KP)\kappa D$. For $P\ge1$, [collect](TargetThinQuotient/Collect.lean) and [rate_identity](TargetThinQuotient/Rates.lean) bound the target by

$$
 AM^4(1+2KP)\kappa D \le A^2(1+2K)P^3M^{-91/100}.
$$

If $X_q\to\infty$ and $\log M\ge cX_q$ eventually for some $c>0$, then $P^3\le M^\eta$ eventually for each fixed $\eta>0$ by [power](TargetThinQuotient/Schedule.lean). With $\eta=1/100$, [quantitative](TargetThinQuotient/Quantitative.lean) obtains an actual lower polynomial at rate $M^{-9/10}$ by increasing the constant by one. This slack gives (1). It does not assert optimality.

## Interface to the selected lattice

[original_estimate](TargetThinQuotient/WordData.lean) keeps the same schedule while allowing different finite coefficient systems for different tests. [to_measurements](TargetThinQuotient/Selected.lean) uses the two ordered limits and the actual reference identities to recover the lattice test. [generation](TargetThinQuotient/Root.lean) also needs the fitted low span and the projection laws. Its bound is $26+\dim(\mathrm{lowSpan})$. The free calculation in §7, the interacting tuning and the volume estimate in §6, the realization of the null equations and the common physical data are not inferred from the seminorm calculation.
