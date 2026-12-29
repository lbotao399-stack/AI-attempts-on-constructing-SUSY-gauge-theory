# Uniform control of every low vector on the irregular sites

Use [Tilt (1)](tilt.md). All balls here are in microscopic
lattice units on the original torus. For the low projector use
$$
                 h=a^{511/512},\qquad
                 E=\mathbf1_{[0,h^2]}(D^\dagger D).
$$
We keep every height, including zero, up to and including $h$.
Set $T=\lfloor y^{1/8}\rfloor$ and $R_0=\lfloor\sqrt T\rfloor$
for $y=x_N$. At each site $x$ take $\mathcal B_x$ to consist
of all positive faces with a vertex in $B_{2R_0}(x)$.
Following [Windows §1](../../mass_gap_d01_rough_overlap_concentration_20261229/windows.md),
write
$$
 H_1=\left\{x\,\middle|\,
 \sum_{\substack{p\in\mathcal B_x,\ r_p\ge64\tau\\\mathrm{positive\ faces}}}
                E_p\ge168/25\right\}.
$$
The constants satisfy $168/25<27/4$ and
$(99/100)(3/\pi^2)(168/25)>2+1/64$, using $\pi<22/7$.
Since $z/\log(1/a)\to3/\pi^2$ at fixed period on the plateau,
$$
                   \mathbf1_{H_1}(x)\le a^{2+1/64} Z_{\mathcal B_x}.
                                                                   \tag{1}
$$

## 1. A trace over all microscopic coordinates

On an original height $c$ the squared singular value of $K_m$
is $(1-c^2)/(c^2+m^2(1-c^2))$ by
[Source (3)](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md).
Since $m\le a\le h$ and $h^2\le1/2$ eventually,
$$
                          E\le4h^2 K_m K_m^\dagger .
$$
Define the nonnegative trace $M=\operatorname{Tr}(E\mathbf1_{H_1}E)$.
Use (1) and [Tilt (1)](tilt.md) at each prescribed site and only
then sum over the $12(d/a)^4$ spin-color-site coordinates. Thus
$$
 \begin{aligned}
  \mathbb E_m M&\le 48(d/a)^4 h^2 a^{2+1/64}P_N
                     \le P_N a^{3/256},\\
  \mathbb P_m(M>a^{1/256})&\le P_N a^{1/128}.
 \end{aligned}                                                     \tag{2}
$$
In particular outside this event **all** $v=Ev$ satisfy
$\|\mathbf1_{H_1}v\|^2\le a^{1/256}\|v\|^2$.
Using a union bound on the face event alone would have left
the four-volume cost unpaid. It is the local inverse reading
that gives the two additional powers of $h$.

## 2. Localization of the complementary estimate

Partition the lattice into product boxes $I$ of side lengths
between $T$ and $2T$, by dividing each cyclic coordinate and
absorbing the last remainder. The side of the physical period
in lattice sites is $d/a$. Use cutoffs $0\le\chi_I\le1$
identically one on $I$, zero at distance at least $T$,
with Lipschitz constants $1/T$ in graph distance. At most
a fixed number are nonzero at any site.

For $x\notin H_1$ use
[Concentration (1)](../../mass_gap_d01_rough_overlap_concentration_20261229/concentration.md)
at radius $R_0$, inner radius one and $A_0=1$.
Indeed $64\tau R_0^2\to0$ and the deficit margin is at least
$27/4-168/25$. The required balls lift. Use its fixed
$\alpha>0$, decreasing it to at most one.
For any spinor $w$ split at singular height $1/R_0$.
The small-ball estimate on the lower part and spectral
calculus on the rest give
$$
 \|w(x)\|^2\le
         2C^2 R_0^{-2\alpha}\|w\|^2+2R_0^2\|Dw\|^2 .              \tag{3}
$$
This application does not require $\chi_I v$ to be spectrally low.

We need the square sum over all the localizations. By
[Overlap §2](../../mass_gap_d01_localized_overlap_energy_20261229/overlap.md)
the absolute kernel of $D$ has bounded row and column sums
with a squared-distance weight. Directly, the series for
$(H_0^\dagger H_0)^{-1/2}$ about the upper end $49$ has
a geometric tail since $H_0^\dagger H_0\ge1/2$. Its degree
$j$ truncation followed by $H_0$ has range $2j+1$.
This gives a uniform exponential kernel bound and the claimed
moments by polynomial growth of lattice balls. For two sites
$x,z$, bounded overlap gives
$$
  \sum_{\substack{I\\\mathrm{boxes}}}|\chi_I(x)-\chi_I(z)|^2
             \le C\,\operatorname{dist}(x,z)^2/T^2 .
$$
For each output $x$ apply Cauchy–Schwarz to the commutator
kernel with weight $\|D(x,z)\|$, use the row sum, sum over $I$
and $x$, then use the column moment. Consequently
$$
 \begin{aligned}
 \sum_{\substack{I\\\mathrm{boxes}}}\|[D,\chi_I]v\|^2
        &\le C T^{-2}\|v\|^2,\\
 \sum_{\substack{I\\\mathrm{boxes}}}\|D\chi_I v\|^2
        &\le C(h^2+T^{-2})\|v\|^2 \quad(v=Ev).
 \end{aligned}                                                     \tag{4}
$$

On any draw suppose a site set $\mathcal A$ has at most $k$
members in each box. Apply (3) to $w=\chi_I v$ at
$x\in I\cap(\mathcal A\setminus H_1)$. Summing with (4) gives
$$
 \boxed{\displaystyle
 \|\mathbf1_\mathcal A v\|^2\le
 \left[M+Ck\{R_0^{-2\alpha}+R_0^2(h^2+T^{-2})\}\right]\|v\|^2
 \le\left[M+Ck y^{-\alpha/8}\right]\|v\|^2,\quad v=Ev .}             \tag{5}
$$
The set may depend on the entire history, as may the vector.
No factor counting boxes or singular heights occurs. The
concentration input includes the cubical index and local
gauge estimates stated in its
[scope review](../../mass_gap_d01_rough_overlap_concentration_20261229/PEER_SCOPE.md).
The next step is to obtain this **per-box** count on the full law.
