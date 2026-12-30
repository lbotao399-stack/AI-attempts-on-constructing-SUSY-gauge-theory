# Stress tests and what they rule out

## A compensated scalar with an unbounded deficit

This example tests the implication from the scalar disk alone. It is a synthetic algebraic probability space. It makes no claim of realization by an admissible lattice gauge configuration. Compare the [hidden-binomial obstruction](../post100_actual_physical_source19_20261230/B1/U1-851-critical-distinct-height-polynomial-disk-hidden-binomial-pressure-obstruction-dec30.md) and [its quadratic variant](../post100_actual_physical_source28_20261230/U13/U13-1716-B1-hidden-binomial-quadratic-pressure-bounded-higher-scalar-obstruction-dec30.md).

Let $R\to\infty$ be an integer, $K=2^R$, $M=K^4$, $m=0$, $u=v=s^2=1/(KR)^2$. Give each of $M$ independent quartets two equiprobable states, four unit slots or four zero slots at zero mass. Use two slots of each chirality in each quartet. Both choices can be represented abstractly by $D=I$ or $D=0$ and have zero chiral imbalance. The shifted quartet weight is $1$ or $u$ respectively, with response $0$ or $1$. Then

$$
Z_s/Z_0=(1+u)^M,\qquad
\mathbb P_s(\text{zero quartet at }m=0)=p=\frac{u}{1+u},\qquad Y\sim\mathrm{Bin}(M,p).
$$

For the squared-mass coordinate $z$, $M\log(1+z)-Mz$ is bounded in magnitude by $M u^2/(2(1-u))$ on $|z|\le u$, using the absolutely convergent log series. The linear coefficient $M$ cancels in the comparison, $0\le B=M(\log(1+u)-p)\le Mu^2/2$ and $Mu^2=R^{-4}$. The inequality for $B$ follows by integrating $x/(1+x)^2$ from zero to $u$. Nevertheless

$$
\log D=M\big(p+\log(1-(1-e^{-1})p)\big)\ge Mp/4\ge K^2/(8R^2).
$$

Use $e^{-1}>1/3$, $\log(1-r)\ge-r/(1-r)$ and $p\le1/6$ here. Directly $P_2(b)/Z_0=(\sqrt{1+b^4}+b^2)^M$. It diverges for every fixed $b/\sqrt u>0$. The quartets can be revealed one at a time. Every conditional branch has zero mean response increment but the total variance and the exponential price both diverge. The example persists in the presence of arbitrary deterministic unit quartets, with the corresponding elementary pressure factor.

Thus positive ordinary weights, the circle relation, evenness, index neutrality, bounded compensated mass dependence and zero drift do not suffice. A supplier needs information on the actual interacting law beyond those facts. The example does not disprove such an estimate.

## Why a linear cost can matter

A separate two-atom calculation illustrates the sign. Suppose $Y=M$ with probability $1/M$ and $Y=0$ otherwise, $M\ge2$. Then $\bar Y=1$, $D=e(1-1/M+e^{-M}/M)\le e$, but $\operatorname{Var}Y=M-1$. At the singleton split take $z=Y$ and regular component $-1$. The [positive-excess bound](WardResolventExcess.lean) pays a constant. The sufficient bound based on the full second moment grows. Reversing the sign of the centered response would produce an exponentially large price. This diagnostic concerns the inequalities on a finite probability space.

## Reproduction data

[`check_rational.py`](check_rational.py) uses exact fractions and positive Taylor bounds through degree 32, with a geometric upper tail, argument halving, squaring and reciprocal bounds. It checks the two scalar inequalities, strict interior and endpoint constants, physical interpolation, and four partitions of each of 60 synthetic laws including null cells. Polynomial derivatives are obtained by multiplying the factors over quartets and differentiating the resulting coefficients. It also checks the numerical inequalities used for the hidden example at 25 scales. The run made 30,352 exact comparisons.

[`check_original.py`](check_original.py) verifies the digest of the existing [AP operator builder](../mass_gap_u04_actual_ward_gram_20261230/check_overlap.py) and reconstructs eight configurations on side two. The two resonant flat backgrounds have eight zero slots each. The code checks rank before snapping squared singular values below $10^{-22}$ to zero and rounding overshoots at one. It compares actual matrix solves, traces of the resolvent and its square, positive determinant and mass response with the scalar formulas. For normalized diagnostics it gives the eight backgrounds three choices of atomic base weights, held fixed when taking derivatives, with five starting masses and six shifts. This tests 90 finite mixtures. These are **not** a quadrature for the interacting Haar law.

A first binary64 difference of the large residual at $A=10^5$ lost precision from its constant term. The script checks the uncentered slope separately, subtracts the constant before differencing the residual and evaluates its linear part in extended precision. The original tolerance $10^{-8}$ is unchanged. The run made 21,039 numerical checks. The largest scaled equality error was $6.15\times10^{-12}$ or less. These diagnostics supplement the finite Lean proof.
