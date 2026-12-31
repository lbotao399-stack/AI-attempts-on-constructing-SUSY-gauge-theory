# Which orders carry the finite partition

For $0\le m\le1$, let $J$ denote a random integer in $\{0,\ldots,p\}$
with law

$$
 \pi_m(j)=\frac{m^j[z^j]Z(z)}{Z(m)} .
$$

This law is on Taylor orders. It is distinct from a probability
measure on gauge fields. [Coefficient positivity](rank.md) and the
[normalization identity](Occupation.lean) give a probability law
for the physical ensemble. Its atom at zero is $Z(0)/Z(m)$.
[SignedShare](SignedShare.lean) identifies each probability as
$\pi_m(0)B_jm^j/j!$ with the globally ordered massless moment $B_j$.
Before integration one can take the absolute value of the whole
weighted reading at each order with no change in that coefficient.

## Pressure and the original one-point function

For a positive mass the [mode sum](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/Resolution.lean) is

$$
 \mathcal N(U,m)
 =m\Re\operatorname{tr}((1-D)D_m^{-1})
 =\sum_i\frac{m^2(1-\lambda_i)}{\lambda_i+m^2(1-\lambda_i)}.
$$

The [pointwise derivative](PressureSlope.lean) gives
$2mP_U'(m)=\mathcal N(U,m)P_U(m)$. Cancellation takes place
only on active fields at strictly positive mass. Elsewhere both
sides vanish. [Integrating the Euler derivative](EulerIntegral.lean)
uses finite coefficient sums. The [soft count](Mean.lean) under the
original massive gauge ensemble therefore satisfies

$$
 \operatorname{softCount}(m)=2mZ'(m)/Z(m)=2\,\mathbb E_{\pi_m}J .
$$

The [two-mass comparison](Comparison.lean) for $0\le t\le m$ and
$i\le j$ is $\pi_t(j)\pi_m(i)\le\pi_t(i)\pi_m(j)$.
Summing the signed difference against $F(j)-F(i)$ for an increasing
$F$ proves [stochastic monotonicity](Monotonicity.lean). In particular
the soft count is increasing in the weak sense on $0<m\le1$.

Every denominator in the mode sum is at most one. Thus
[the stencil estimate](volume.md) forces a [mean lower bound](PressureFloor.lean)
$\operatorname{softCount}(m)\ge24m^2 n^4/199$ at every even $n\ge4$.
The [original relation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/OneSite.lean)
$a(1-m)\operatorname{softCount}(m)=4L^4mP_+(a,\beta,m)$
then gives

$$
 a^3 P_+(a,\beta,m)\ \ge\ 6(1-m)m/199 .
$$

In particular [the real bare reading at mass $a^2$](BareFloor.lean)
eventually exceeds every fixed constant. This is a finite-cutoff
ultraviolet contribution. It does not show positivity of a
renormalized separated chiral scalar.

## How much can truncation recover

For $d\ge0$ positivity [bounds the partial sum](Truncated.lean) by

$$
 \Pr_{\pi_m}(J\le d)\le 2^d Z(m/2)/Z(m).
$$

Write $w=n^4m^2/100$. The [partition estimate](VolumeWeight.lean)
gives $Z(m/2)/Z(m)\le e^{-2w}$ for even $n\ge4$.
Since $2^d\le e^d$, the [share is at most $e^{-w}$](SmallOrders.lean)
whenever $d\le w$.

For $m=a\rho$ with $\rho\ge0$, $\rho^2\ge a$ and $m\le1$, one
has $aw\ge L^4/100$. At fixed period $a\log(1/a)\to0$.
[ThinOrders](ThinOrders.lean) proves that, for any fixed
integer $\ell\ge0$, the total share is at most $a^\ell$
eventually, simultaneously for all such masses and all allowed
cutoffs $d$. This covers a window whose length grows at least as
fast as a positive multiple of $1/a$. The comparison is relative
to the entire positive partition. A signed connected reading
after normalization is a separate problem.
