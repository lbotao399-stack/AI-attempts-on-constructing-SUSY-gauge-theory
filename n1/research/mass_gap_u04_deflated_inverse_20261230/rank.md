# From an elementary symmetric sum to best rank errors

## 1. An adjacent-degree inequality

Take a finite set $I$ and nonnegative real $x_i$. For $S\subset I$ let $x_S=\prod_{i\in S}x_i$. Write

$$
 T_q=\sum_{|S|\le q}x_S,\qquad d_k=\min_{|S|\le k}\left(1+\sum_{i\notin S}x_i\right).
$$

In particular $T_0=1$, also for an empty index set. The zero-degree term matters. We claim

$$
 T_{k+1}\le d_k T_k\le (k+1)T_{k+1}.
 \tag{1}
$$

For a fractional deletion $0\le z_i\le1$ of budget $\sum_i z_i\le k$, define $G(z)=1+\sum_i x_i(1-z_i)$. Count the incidences $(S,i)$ with $|S|\le k$ and $i\notin S$ by their union. This gives the [identity](WardDeflatedGrowth.lean)

$$
 \sum_{|S|\le k} x_S\left(1+\sum_{i\notin S}x_i(1-z_i)\right)
 =T_k+\sum_{|V|\le k+1}x_V\sum_{i\in V}(1-z_i).
$$

The left side is at most $G(z)T_k$. On the right every set of size $k+1$ receives coefficient at least one. Thus $T_{k+1}\le G(z)T_k$, in particular for the integral minimizing deletion. For the other inequality **set $z=0$**. Now the left side is at least $d_k T_k$. On the right the coefficient is $1+|V|$ below the top layer and $k+1$ at the top. This proves (1). See [integral deletion](WardDeflatedIntegralCut.lean) and [the product theorem](WardDeflatedProduct.lean).

Multiplying, including the vacuous product at $q=0$, gives

$$
 1\le T_q\le\prod_{k<q}d_k\le q!\,T_q. \tag{2}
$$

The symmetric sum becomes constant for $q\ge |I|$ and every new factor then equals one. For fixed $q$ the upper constant is optimal over finite systems. Take $n$ slots of weight one. The product $\prod_{k<q}(n+1-k)$ and $\sum_{j\le q}\binom nj$ have leading coefficients $1$ and $1/q!$. For $q=16$, already $n=65536$ violates the proposed upper constant $46^8$ in (2), by [exact integer arithmetic](check_residual.py). Also $16!<47^8$. This sharpness assertion concerns arbitrary finite spectra. No assertion of realization by that specific lattice is needed.

## 2. The same quantity by three optimizations

For every $k$,

$$
 d_k=\min_z G(z)=\max_{t\ge0}\left(1+\sum_i\min(x_i,t)-kt\right).
 \tag{3}
$$

Here $z$ ranges over the fractional budget above. Each $x_i(1-z_i)+t z_i$ is at least $\min(x_i,t)$. For equality, delete $k$ largest slots and set $t$ equal to the next largest. Ties permit any filling of the quota. If the budget covers all slots, take $t=0$. The [weak bound](WardDeflatedDual.lean) and [attainment](WardDeflatedThreshold.lean) use no ordering varying measurably in an external parameter.

Let $B=U\operatorname{diag}(v_i)U^\dagger$ be self-adjoint, $U$ unitary, and put $x_i=v_i^2$. Then

$$
 1+\min_{\operatorname{rank}Y\le k}\|B-Y\|_F^2=d_k. \tag{4}
$$

For an arbitrary competitor project orthogonally onto its range by $P$. On dropping the range component, the squared error is at least $\|(1-P)B\|_F^2$. Set $z_i=(U^\dagger P U)_{ii}$. The two orthogonal projections give $0\le z_i\le1$ and $\sum_i z_i=\operatorname{rank}Y$. The last lower bound on the squared error equals $\sum_i x_i(1-z_i)$. Apply (3), then attain equality by retaining the chosen spectral slots in $Y$. See [projection weights](WardDeflatedWeights.lean), [the unrestricted lower bound](WardDeflatedApproximate.lean) and [attainment](WardDeflatedAttain.lean).

The Lean definition uses distance to the set of rank at most $k$ in the Frobenius norm. This makes continuity in $B$ immediate from the [distance inequality](WardDeflatedDistance.lean). It works through eigenvalue collisions.

## 3. Apply to the true inverse

For $B=b^2(A^\dagger A)^{-1}$ at positive mass on admitted fields, $v_i=b^2/h_i$ and $x_i=b^4/h_i^2$. In the undivided cofactor sum each term factors as

$$
 b^{4|S|}\prod_{i\notin S}h_i^2=p_m^8 x_S.
$$

Equations (2) and (4) give $R/p_m\le\Delta\le(16!)^{1/8}R/p_m$. See [normalization](WardDeflatedNormalize.lean), [the inverse product](WardDeflatedRankProduct.lean) and [the pointwise comparison](WardDeflatedComparison.lean). In the column argument the positive eigenvalues of $B$ and its singular values agree as multisets. [Transfer](WardDeflatedTransfer.lean) proves equality of the symmetric sums using the generating polynomial, so a matching of eigenvector choices is unnecessary.
