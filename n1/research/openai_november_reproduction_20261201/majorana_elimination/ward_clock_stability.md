# Precision needed to infer a centered Ward sign from shorter thermal arcs

Use the [two-sided transfer estimate](ward_short_clocks.md) at $q=4$, $k=N/3-4$, $n=N-8=3k+4$. This calculation determines what positive thermal transfer and the two coherent spin projections can imply by themselves. It gives opposite signed numerators with the **same** strictly positive Ward denominator, and a third model with zero numerator and strictly positive denominator at the tested mass. The [earlier spin-moment construction][older] treats exact matching against a specified positive-mass reference and its exponentially decaying physical amplitude. Here the current at the target has an order-one floor, its determinant has an inverse-power floor, and the centered mass ratio is controlled in physical units.

## Positive thermal models with a common current

Take $k\ge32$, integer $h\ge1$, $r=2^{-n/k}$ and $z_\ell=2^{-\ell/k}$ for $0\le\ell\le 2h$. Let $a_\ell$ be the monomial coefficients of
$$
 \left[\frac{(1-u)(u-r)}{2(1+r)}\right]^h .
$$
They alternate in sign since the two roots are positive. Their absolute sum equals the absolute value at $u=-1$, namely one. Put $b_\ell=|a_\ell|+{\bf1}_{\ell=1}$. The model parameter is $\varepsilon=-1,0,1$. For the forward spin $\sigma=\pm1$, assign the positive matrix on the two ordered source labels (electric, magnetic)
$$
 M_{\sigma,\ell}=\tfrac12\operatorname{diag}
    (b_\ell+\sigma\varepsilon a_\ell,\ b_\ell-\sigma\varepsilon a_\ell).
$$
At physical lag $q+p$ the two spin Grams are
$$
 G_\sigma(p)=\sum_{\substack{0\le\ell\le2h\\\text{transfer atoms}}}
 [z_\ell^p M_{\sigma,\ell}+z_\ell^{n-p} M_{-\sigma,\ell}^T]. \tag{1}
$$
Here $\sigma$ is the spin of the forward entry in the ordinary ordered trace. Reversal sends it to the opposite spin. This form can be realized by one even state of transfer eigenvalue one and one odd state of transfer eigenvalue $z_\ell$ per nonzero diagonal channel and orientation. Use the same list of states in all three models, allowing a zero mark, so the thermal partition is identical. Between the even and odd states place the indicated forward matrix element in one spin component, with its conjugate in the reflected component under the coherent adjoint. Each state supplies only one of the electric or magnetic marks. Squaring the entries and absorbing the common partition and the fixed padding factors into the source amplitudes gives (1) exactly. In particular the forward padded weight is $z_\ell^{q-2}$ at lag $q$, while reversing the two states adds the factor $z_\ell^n$. All state and weight sums are finite. The regulator's full Wilson transfer would impose additional constraints on these matrix elements.

Define the two real readings
$$
 F(p)=\sum_{\substack{0\le\ell\le2h\\\text{transfer atoms}}} a_\ell z_\ell^p
 =\left[\frac{(1-2^{-p/k})(2^{-p/k}-r)}{2(1+r)}\right]^h,
 \qquad A(p)=F(p)-F(n-p).
$$
Write $p_0(p)=\sum_\ell b_\ell(z_\ell^p+z_\ell^{n-p})$, with the same transfer atoms. Each full-current spin square in (1) is $p_0(p)$ in every model. Its cross with the electric source is $(p_0(p)+\sigma\varepsilon A(p))/2$. For $D$ the centered difference in $p$ at $k$, the [full projections][ward] give
$$
 c=(0,2p_0(k)),\quad d=(2Dp_0,0),\quad
 \tau=(Dp_0,\varepsilon DA),\quad
 \delta=-2p_0(k)Dp_0,\quad P=-2\varepsilon (Dp_0)(DA). \tag{2}
$$
These are determinants of completed correlations with independent products. The orientation convention can interchange the names of the two sign models. The common denominator and the magnitudes below are fixed.

## A physical-unit margin and two short-time accuracy regimes

Since $b_1\ge1$, $1/2\le p_0(k)\le4$ and
$$
 -Dp_0=\sum_{\substack{0\le\ell\le2h\\\text{transfer atoms}}}
 b_\ell\sinh(\ell\log2/k)(z_\ell^k-z_\ell^{n-k})
 \ge\frac{\log2}{4k}.
$$
Let $u=2^{-x/k}$ and put $g(x)=(1-u)(u-r)/(2(1+r))$, so $F=g^h$. On $k-1\le x\le k+1$ one has $12/25\le u\le13/25$ and $1/10\le r\le1/8$. Substitution gives
$$
 g(x)\ge 1/16,\qquad
 -g'(x)=\frac{\log2}{k}\frac{u(1+r-2u)}{2(1+r)}>\frac{1}{200k}.
$$
The stated powers of two are bounded, for example, by raising the rational endpoints to the 32nd power. At $n-k-1\le x\le n-k+1$, $u=2r\,2^{-w/k}$ with $|w|\le1$, so $r<u<(1+r)/2$. Both centered differences of $F$ are negative. Thus
$$
 -DA=-DF(k)-DF(n-k)\ge\frac{h16^{1-h}}{200k},
 \qquad \delta\ge\frac{\log2}{4k},\qquad
 N\left|\frac{P}{\delta}\right|\ge\frac{3h16^{1-h}}{800}
 \quad (\varepsilon=\pm1). \tag{3}
$$

For $0\le p\le d\le k$, $1-2^{-p/k}\le(\log2)d/k$ and $2^{-(n-p)/k}-r=r(2^{p/k}-1)\le2r(\log2)d/k$. The other factor in $g$ is bounded by one in each case. Hence all matrix entries at the first $d+1$ lags, and their reflected lags, differ among models by at most $2(d/k)^h$. All full-current readings agree at **every** lag. The positive endpoint Gram norms are bounded uniformly because $\sum b_\ell=2$.

* For any fixed $0\le\alpha<1$ and $L>0$, take $d\le k^\alpha$ and a fixed integer $h>L/(1-\alpha)$. The short readings differ by $o(k^{-L})$. At $t=N/3$, (3) separates two opposite signs by fixed nonzero margins in the physical-unit ratios. The $\varepsilon=0$ model has $P=0$ with that same $\delta>0$. Thus positivity and short-lag data to this fixed accuracy can be compatible both with a regular zero and with failure of the vanishing-residual condition at the tested mass.
* For any $d=o(k)$ take $h=\lfloor\log_2 k\rfloor$. The short differences decay faster than every inverse power of $k$, while the two nonzero numerators have opposite signs and $|P|>h/(800k^6)$ by (2)–(3). In this second regime the physical-unit lower margin itself decreases with $k$.

These statements concern positive transfer models. A negative sign on the original Wilson–Majorana family requires microscopic information or sufficiently precise values of its own mixed readings. The [rational replay](check_ward_clock_stability.py) encloses the root $2^{-1/k}$ between adjacent dyadics and evaluates (2) on both arcs. At $N=108,204,396,780$ and $h=2$ it gives $2^{-6}\le N|P/\delta|<2^{-5}$ in each nonzero model. At $h=\lfloor\log_2 k\rfloor$ the respective lower dyadic exponents are $-16,-19,-23,-26$.

[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_electric_response_20261128/physical/original_electric_magnetic_derivative_gram.md
[older]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/970fb05d94ac4d4f9ab425f48efd70874cf90d6e/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/short_lag_spin_twins.md
