# Two separations with exactly the same ordinary partition polynomial

This is an analytical stress test, extending the [hidden-binomial example](../mass_gap_u04_positive_resolvent_20261230/checks.md). The finite laws below use abstract balanced quartets. No claim is made that their spectra or probabilities occur on admitted SU(2) gauge configurations.

## A common mass family

Take an integer $R\ge4$, $a=2^{-R}$, $K=a^{-4}$ quartets, $b=a/R$, $v=b^2$, and $m^2=v^3$. Write $X=Kv\to\infty$. Thus $Kv^2=R^{-4}$ and $Km^2\to0$. A quartet of four equal squared heights $\lambda$ at zero mass has ordinary weight $\lambda+(1-\lambda)z$ at squared mass $z$.

The three heights $0,1/2,1$ used below can be represented by $D=0,(I+i\sigma_1\otimes I_2)/2,I$ on four slots respectively. Use chirality $\sigma_3\otimes I_2$ and charge matrix $I_2\otimes\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. Then $D+D^\dagger=2D^\dagger D$ and the mass pencil after charge multiplication is skew with the displayed nonnegative quartet Pfaffian for positive real mass. A zero quartet is balanced between chiralities.

- Law A has all $K$ quartets at $1/2$.
- Law B independently chooses height zero or one with probability $1/2$ in each quartet.
- Law $M_d$ chooses the whole B experiment with probability $d$ and otherwise uses A. The mixture is formed before inserting the physical weight.

For every $d\in[0,1]$ the exact ordinary polynomial is $Z_{\sqrt z}=2^{-K}(1+z)^K$. Thus the mixture parameter remains $d$ at every positive mass. For $|z|\le4v$ the log after subtracting $Kz$ from the log ratio at zero has absolute value at most $K(4v)^2/(2(1-4v))\le9/R^4$. This covers both squared masses in every required cell, with uniformly bounded residual even on a complex disk.

## Full and restricted pressure

On A, $h=(1+m^2)/2$. The full pressure ratio is $(1+v^2/h^2)^{K/2}\le\exp(2Kv^2)$. The restricted ratio is between one and this expression.

On B after inserting the mass-$m$ weight, the number $L$ of formerly zero quartets has law $\mathrm{Bin}(K,p)$ with $p=m^2/(1+m^2)$. The full ratio is exactly

$$
\left(\frac{\sqrt{1+v^2}+\sqrt{m^4+v^2}}{1+m^2}\right)^K .
$$

With $d=X^{-4}$ the full ratio for $M_d$ diverges. Even the fifth term of $(1+v)^K$, multiplied by $d/(1+m^2)^K$, grows at least as a fixed positive multiple of $X$. Replacing $b$ by any fixed positive multiple $\lambda b$ changes this lower bound by $\lambda^{10}$.

For B the **restricted** ratio is of order $X^4$. To see this, condition on $L$ and put $y=v/m^2\ge1$. In the positive degree sum, allow all the unit choices without restriction. The resulting upper bound after taking the eighth root is

$$
e^{Kv^2/2}\left(\sum_{i=0}^{\min(16,4L)}\binom{4L}i y^{2i}\right)^{1/8}.
$$

For $L<4$ the root is at most $(2y)^L$. These terms in expectation cost at most $\sum_{l=0}^3(2X)^l$ apart from the common exponential. For $L\ge4$ the root is bounded by $17^{1/8}(4L)^2 y^4$. Use $L^2\le16\binom L4$ there and $\mathbb E\binom L4=\binom K4 p^4$ to obtain $O(X^4)$, with an absolute constant. Conversely, taking exactly four formerly zero quartets and all sixteen of their slots contributes at least

$$
\Pr(L=4)y^4=\frac{\binom K4 v^4}{(1+m^2)^K}\ge c X^4
$$

for an absolute $c>0$.

Consequences follow at the very same threshold.

* For $d=X^{-4}$ the restricted ratio and the [probability sum](probabilities.md) stay bounded while full pressure diverges at every fixed positive radius factor.
* For $d=X^{-3}$ the restricted ratio and the probability sum diverge. The two mixtures have exactly the same ordinary partition function at every mass, the same compensated disk and zero chiral imbalance. Even knowing all unrestricted mass derivatives cannot distinguish them.

These examples demonstrate the need for information about restricted configurations. They say nothing adverse about the actual interacting trajectory.

## Escape to late scales

For $L=4$ the count at index $j$ is
$$
16\,\frac{z_j}{m^4+z_j}+(4K-16)\frac{z_j}{1+z_j},\qquad z_j=v^2 2^{-j}.
$$

At $j=R$ the deficit from 16 in the first term is at most $16v^4 2^R$, whereas the second term is at least $K v^2 2^{-R}$ for these sizes. The latter dominates. Thus the first admissible index tends to infinity. The contribution of $L=4$ to the restricted ratio of $M_{X^{-4}}$ stays bounded away from zero. By the pointwise and cell inequalities, the tail of the corresponding probability table has the same property. In particular a uniformly summable scale-by-scale bound is not a necessary consequence of a uniform bound on the table total.

[The exact script](check_separation.py) checks polynomial equalities, fourth factorial moments, the inequalities for the two mixtures and the moving crossing at 61 scales. The asymptotic arguments above are written proofs.
