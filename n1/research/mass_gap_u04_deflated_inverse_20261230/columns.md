# A projected-column identity with a unit skip

This argument works for any complex square matrix $M$ in a finite nonzero dimension. It needs neither an invertible residual nor distinct singular values. Let $y_i$ be the squared singular values, $e_j(M)$ the elementary symmetric polynomials in $y$, and $T_q(M)=\sum_{j=0}^q e_j(M)$, setting $e_0=1$ and $e_j=0$ beyond the dimension.

## 1. Each step

Put $a(M)=1+\|M\|_F^2$, $c_i=M e_i^{\rm coord}$ and $w_i=\|c_i\|^2$. Introduce one extra label $\varnothing$ with $w_\varnothing=1$. A label $i$ changes $M$ to $M_i=(I-c_i c_i^\dagger/w_i)M$ when $w_i>0$ and $i$ is a column. Keep $M_\varnothing=M$ and make no change at a zero column. The [probabilities](WardDeflatedDraw.lean) $w_i/a(M)$ sum to one.

Start at $M_0=B$. Each time **before** the update, multiply the record by $a(M_k)$. Along every path of $q$ labels,

$$
 \operatorname{rank}(B-M_k)\le k,\qquad
 Z=\prod_{k<q}a(M_k)\ge\prod_{k<q}\left(1+
 \inf_{\operatorname{rank}Y\le k}\|B-Y\|_F^2\right).
 \tag{1}
$$

Indeed, every increment has rank at most one, including at a repeated label. See [rank and contraction](WardDeflatedRankOne.lean) and [the path bound](WardDeflatedPathwise.lean). On the physical input, [the rank comparison](rank.md) makes (1) a pointwise upper certificate for $T_q(B)$. This includes paths of probability zero.

## 2. Physical columns recover every coefficient

For $t\ge0$ write $S=I+tM^\dagger M$, $F_M(t)=\det S=\prod_i(1+t y_i)$. For $w_i>0$ the rank-one change inside the determinant is $-tM^\dagger c_i c_i^\dagger M/w_i$. The [determinant lemma](WardDeflatedDetStep.lean) gives

$$
 w_i F_{M_i}(t)=F_M(t)\,
    c_i^\dagger\left(I-tMS^{-1}M^\dagger\right)c_i. \tag{2}
$$

The [weighted identity](WardDeflatedGain.lean) remains true when $w_i=0$ since both sides vanish. Sum (2) over columns only. The sum of quadratic forms is a trace. Diagonalizing $M^\dagger M$ gives

$$
 t\sum_{i\in I}w_iF_{M_i}(t)
 =F_M(t)\sum_j\frac{t y_j}{1+t y_j}
 =\sum_{S'\subset I}|S'|\,t^{|S'|}\prod_{j\in S'}y_j. \tag{3}
$$

This is [counted_series](WardDeflatedDifferentiate.lean). Extraction of the coefficients through degree $r+1$ on both sides gives

$$
 \sum_i w_iT_r(M_i)=\sum_{j=1}^{r+1}j e_j(M).
$$

The formal proof uses [finite interpolation](WardDeflatedRecover.lean) with dimension plus two nodes, which also covers a padded highest coefficient. Taking differences or using [distribution](WardDeflatedCumulative.lean) yields, for every $f$,

$$
 \sum_i w_i\sum_{j\ge0} f(j)e_j(M_i)
 =\sum_{j\ge1} j f(j-1)e_j(M). \tag{4}
$$

See [weighted_columns](WardDeflatedWeighted.lean). All polynomials terminate. The argument uses the original column basis without sampling eigenvectors.

## 3. The record and the rooted estimate

Write $H_q(M)=\mathbb E_{\rm path} Z$ for $q$ steps starting from $M$. Weighting by $a(M)$ cancels the current probability denominator. Including the unit skip gives exactly

$$
 H_0(M)=1,\qquad H_{q+1}(M)=H_q(M)+\sum_i w_i H_q(M_i).
$$

Writing $(q)_j=q(q-1)\cdots(q-j+1)$ with $(q)_0=1$ and zeros for $j>q$, (4) gives

$$
 \boxed{\displaystyle H_q(M)=\sum_{j=0}^q (q)_j e_j(M).} \tag{5}
$$

The coefficient recursion is $(q+1)_j=(q)_j+j(q)_{j-1}$ for $j>0$. See [mean_exact](WardDeflatedExact.lean). The simpler bound $H_q\le q! T_q$ also has an [independent induction](WardDeflatedAverage.lean) from the cumulative identity. By [Jensen](WardDeflatedEstimator.lean),

$$
 (\mathbb E_{\rm path}Z^{1/8})^8\le H_q(M)\le q!\,T_q(M).
$$

For $q=16$, Markov's inequality yields

$$
 \mathbb P_{\rm path}\{Z^{1/8}>51\,T_{16}(M)^{1/8}\}
 \le 16!/51^8<1/2.
$$

At $M=B$ the opposite bound $Z^{1/8}\ge R/p_m$ always holds. Lean checks [the tail inequality](WardDeflatedConfidence.lean) and [the interval on the original support](WardDeflatedPhysical.lean). For $r$ independent repetitions conditional on that configuration, retain the minimum. By multiplication of the failure probabilities the failure is at most $(16!/51^8)^r<2^{-r}$. This last amplification is a written corollary.

The mean in (5) is **unrooted**. There is no deterministic upper factor for an arbitrary path. For $B=\operatorname{diag}(L,0)$ the all-skip record is $(1+L^2)^q$, whereas $T_q=1+L^2$ for $q\ge1$. The all-skip path has probability $(1+L^2)^{-q}$. The same record occurs whenever the first $q-1$ draws skip, since the last label does not affect its own recorded cost. Uniform random column labels without the prescribed weighting would leave probability at least $2^{-q}$ of missing the first column and violate the factorial mean bound as $L$ grows for $q>1$.

## 4. Integrating without choices at a zero pivot

The map $c\mapsto cc^\dagger/\|c\|^2$ need not have a limit at zero. The formal proof takes the finite sum of **probability times estimate**. For a nonzero pivot its one-step factors and the new residual are continuous. At a zero pivot the summand vanishes, and along matrices tending to it the current probability tends to zero. The remaining record is locally bounded since every projection contracts the Frobenius norm, hence $Z\le a(M_0)^q$. See [the bound](WardDeflatedBounded.lean) and [the induction](WardDeflatedContinuity.lean). This proves continuity even with many adaptive zero columns.

For integration the [extended inverse](WardDeflatedExtension.lean) uses $m^2 I+(1-m^2)A_0^\dagger A_0$ with the continuous U01 massless extension $A_0$. It is strictly positive at $0<m\le1$ and agrees with $A^\dagger A$ wherever $g\ne0$. This gives continuous functions on a compact configuration space at each finite cutoff. [Original](WardDeflatedOriginal.lean) and [Sampled](WardDeflatedSampled.lean) pass through the original positive marginal and its exact denominator. No measurable singular frame or choice of an optimal correction is integrated.
