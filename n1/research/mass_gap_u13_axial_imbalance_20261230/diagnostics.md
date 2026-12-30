# What the finite checks test

These tests are falsification checks for the [proof](README.md). None samples the interacting gauge law or validates an analytic primitive.

## Why the scale in the probability test is necessary

Consider a family with dimensionless mass coordinates, radius of order one and normalized polynomials
$$
 Z_{L,N}(x,y)=(1+x^2/L)^N(1+y^2/L)^N,\qquad
 N=L^2,\quad L\longrightarrow\infty .
$$
All coefficients are nonnegative and occur at even degree. Under the positive diagonal at $r$ take independent $X,Y\sim\operatorname{Binomial}(N,p)$ with $p=r^2/(L+r^2)$ and assign $\nu=4(X-Y)$. Then
$$
 \frac{Z_{L,N}(re^z,re^{-z})}{Z_{L,N}(r,r)}
    =\mathbb E e^{z\nu/2},\qquad
 V_r=32Np(1-p).
$$
This realizes the exact selection law including divisibility by four. It is an algebraic model, with no claim to be a gauge-field example. Take $G=1$ and $b_{20}=b_{02}=N/L$. The higher scalar has bounded absolute coefficient norm on any fixed sufficiently small polydisk. Indeed the terms of degree $2j$ for $j\ge2$ in either variable have modulus $N/(jL^j)$, and $N=L^2$.

At $r=L^{-1}$ the probability of nonzero index is at most $2Np=O(L^{-1})$. Yet $V_r\sim32/L$, so $V_r/r^2$ is unbounded. At any small fixed probe $R>0$ the variance grows like $32LR^2$. In fact **every** list of bounded length loses all its mass. The characteristic modulus for $X-Y$ is $(1-2p(1-p)(1-\cos\theta))^N$. The integral on $[-\pi,\pi]$ is $O((Np(1-p))^{-1/2})$ by $1-\cos\theta\ge 2\theta^2/\pi^2$ and $1-x\le e^{-x}$. Fourier inversion bounds every atom by this same order.

A constant coarse record has exactly the same marginal at all masses. Even so, the Hellinger affinity of the full pair of binomial counts at $R\sqrt{1\pm r_0}$, $0<r_0<1$, is
$$
 \big(\sqrt{p_+p_-}+\sqrt{(1-p_+)(1-p_-)}\big)^{2N}.
$$
It tends to zero because the squared difference of the square roots of the two success probabilities is of order $1/L$. These are the positive laws in the algebraic example. In particular a fixed-level comparison alone supplies neither probe tightness nor full-law overlap.

For the control sequence $N=L$ the pure coefficients are bounded and $V_r\le32r^2$ at every positive $r$. A different simple check puts all mass on $\nu=\pm8k$. Then $c_m=1$ for every $k$ while $V_m=64k^2$. This last example is about the loss alone, without the ray assumptions.

## Independent tests

* [check_exact.py](check_exact.py) makes 13,681 exact checks. Sixteen four-slot matrices include one-sided kernels of both signs, balanced zero modes, unit modes and rational nonreal spectral pairs with spin mixing. Forty-nine mass pairs per matrix include zero, negative entries, one and values above one. Direct Pfaffian expansion checks the joint contact border as well as the split. The auxiliary columns can be chosen rational because the factors on the two members of a charge pair need only have the specified product. The scalar checks use integer arithmetic in $\mathbb Z[\phi]$ on 2,184 finite laws. These include asymmetric laws and index two.
* [check_laws.py](check_laws.py) makes 16,253 scalar checks. It compares both kernel computations, the existence of a large frequency, the loss estimates, positive response bounds and the two sequences above. It uses the direct binomial formula up to $L=2^{33}$ with stable logarithms.
* [check_affinity.py](check_affinity.py) makes 6,263 checks. It evaluates the normalized geometric-mean integral and the direct product in (11) separately, checks both exponential bounds, tests the marked projection inequality with large recorded values, and compares coarse and full laws in the binomial example.
* [check_original.py](check_original.py) makes 7,432 numerical checks, with 1,326 pivoted skew eliminations. The [pinned link builder](../mass_gap_u04_actual_ward_gram_20261230/check_overlap.py) uses the original side-two AP lattice, the dense Hermitian Wilson spectral sign and the original plaquette collar. Of eight 192-slot fields, six have no massless zero modes and two have eight. All eight have index zero. For each field there are four positive masses, including one and a value above one, and nine imbalance parameters including genuinely complex ones. Each calculation checks the Pfaffian phase against the ordinary diagonal, its log modulus, the two-sided exponential transport, skewness and the determinant. A separate $384\times384$ border is compared in 96 cases, including unit mass.

For the last script there are also **nine algebraic controls**, with 36 slots and independent orthogonal changes preserving charge within each chirality. Eight have nonzero index, including $\pm18$. One is balanced with a large kernel. These are not asserted to be link configurations. The raw charge Pfaffian sign is $(-1)^{\#\text{12-slot blocks}}$ in the numerical order. The 16-block lattice and the three-block controls therefore have opposite signs. The script checks both signs and compares the positive diagonal relative to its own unit charge orientation. No absolute value is used to erase an orientation discrepancy. The largest scaled error in the recorded run was $1.93\times10^{-13}$ with a rejection threshold of $10^{-8}$.
