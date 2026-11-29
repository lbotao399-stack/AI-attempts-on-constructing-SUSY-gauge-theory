# Sharp onset and a uniform margin for the full compact Ward endpoints

Let $\varepsilon=1/2592$. For the original full Wilson–Majorana Ward quotient at $t=N/3$,
$$
 \boxed{\ \mathfrak m_{N,0}(-\varepsilon)<-2^{-48},
    \qquad \mathfrak m_{N,0}(\varepsilon)>2^{-48}
    \qquad(3\mid N,\ N\ge39).\ }                                      \tag{1}
$$
Here the subscript denotes the compact $g\downarrow0$ limit at fixed $N$. The complete reference determinant is positive on the intervening mass interval. Thus **every** prescribed period $N\ge39$ admits a zero in the cap, whereas every prescribed period $6\le N\le36$ has none. At each individual period these assertions and strict endpoint margins hold also for the original interacting signed Haar law at all sufficiently small positive $g$ at that period. For every $N\ge42$ the pure electric and pure magnetic prescriptions each also have at least one mass zero. Their fixed-period determinant positivity is established in the [probe-dependence calculation](probe_root_dependence.md).

The [fixed-mass reference theorem, (4)–(5)](../../b08_massive_endpoints_20261128/reference/fixed_mass_reference_endpoints.md) already identifies the large-$N$ endpoint limit. Its §5 leaves the numerical period threshold undetermined. The proof below establishes the threshold and the absolute margin (1) using bounds on both signs of the complete finite Fourier sum.

## The lower endpoint

Use $w,b,\omega_b,\omega_f,p,a,r,x,y,z,E,B,D$ from the [periodic reference determinant, (4)–(15)](../../b08_physical/determinant/all_period_reference_determinant.md). In the following mode sums the $\boldsymbol k=0$ term includes the separate compact harmonic curvature in (12)–(13). The lower endpoint numerator involves the two scalar sums $\sum p Ea Dz$ and $\sum p Ba Dz$. Their other factors are positive by (31) of that source. At $m=-\varepsilon$ the zero mode in $\sum p Ba Dz$ equals
$$
 \frac{6}{N^4}(b-b^{-1})U,\qquad
 b=1-\varepsilon,\qquad
 U=\frac{b^{N-t-1}+b^{t-1}}{2(1+b^N)} .
$$
Its electric counterpart is twice this value. Since $b^{-1}-b>2\varepsilon$ and $U\ge b^t/4$, both terms are less than $-2^{-10}b^t/N^4$.

For a nonzero mode put $d_i=1-\cos k_i$, so $w=\sum_i d_i$ over the three spatial axes and $S^2=2w-\sum_i d_i^2$. If this mode has $a>0$, the scalar numerator (32) gives
$$
 2w^2\ge w^2+\sum_i d_i^2>2\varepsilon(1+w)-\varepsilon^2,
 \qquad w>1/52 .
$$
For either mass endpoint,
$$
 \cosh\omega_f-1
 =\frac{m^2+2(1+m)w+w^2-\sum_i d_i^2}{2(1+m+w)}
 \ge\frac{(1+m)w}{1+m+w}\ge w/8 .
$$
At the lower endpoint $w>1/52$ improves this to $\cosh\omega_f-1>1/54$, by monotonicity in $w$. From $\cosh\omega_b=1+w$ it follows that $\omega_b,\omega_f>19/100$. Indeed for $v=19/100$, $\cosh v-1\le v^2/[2(1-v^2/12)]<1/54$, by the term ratios in its power series.

For a positive scalar mode the contribution to either sum is bounded by
$$
 \frac{2^{17}}{N^3}e^{-t(\omega_b+\omega_f)}.                          \tag{2}
$$
For the details, in the two-image formula factor $3/[N^3 b\sinh\omega_b(1-e^{-N\omega_b})(1+e^{-N\omega_f})]$ from $pDz$. What remains is the sum of the difference-image product times $\sinh\omega_b\cosh\omega_f$, and the sum-image product times $\cosh\omega_b\sinh\omega_f$, as in (15). Each product has modulus at most $4e^{-t(\omega_b+\omega_f)}$. Here $|a|\le1$, $B\le E\le3\sinh^2\omega_b$, $b>1/2$, $1-e^{-N\omega_b}>1/2$, $\sinh\omega_b<7$, $\cosh\omega_b\le7$ and $\sinh\omega_f<\cosh\omega_f<6$ from (4). Thus the prefactor including $E$ is bounded by $252/N^3$, and the image coefficient by $336$ before the exponential. Their product is smaller than $2^{17}/N^3$.

After summing (2) over the grid, all positive contributions together cost at most $2^{17}e^{-19N/150}$. Since $(1-\varepsilon)^t\ge e^{-N/7500}$ and $19/150-1/7500>1/8$, their ratio to the stated zero-mode floor is smaller than $2^{27}N^4e^{-N/8}$. This is decreasing for $N\ge384$, and at $384$ is below $1/2$ by $384<2^9$ and $e^{3/4}>2$. Consequently
$$
 \sum p Ea Dz,\quad \sum p Ba Dz
 <-2^{-11}(1-\varepsilon)^t/N^4\qquad(N\ge384).                     \tag{3}
$$

**The 114 intervening periods.** For each $N=42,45,\ldots,381$ the [ball checker](check_all_period_negative_endpoint.py) establishes both inequalities (3). It evaluates the original signed mode sums with 104-bit Arb balls, including the preceding zero mode, over all signed permutations of sorted mode labels from zero through $\min(54,\lfloor N/2\rfloor)$. For a centered spatial integer momentum let $l$ be its maximum absolute label. Then $w\ge8l^2/N^2$ by $\sin(\pi l/N)\ge2l/N$, and
$$
 N\omega_b=2N\operatorname{arsinh}\sqrt{w/2}\ge2l,\qquad
 N\omega_f\ge2N\operatorname{arsinh}(\sqrt w/4)\ge l .
$$
For the first inequality the derivative of $\operatorname{arsinh}$ is at least $1/2$ up to $\sqrt3$. For the second it is at least $4/5$ up to $\sqrt6/4$. Thus the *entire positive part* of an omitted suffix with $l\ge55$ costs at most $2^{17}e^{-55}<2^{-56}$ by (2). A complete spatial grid costs zero omission error. The checker adds the proper upper error to each sum and compares with (3). Reproduce with python-flint 0.9.0 using `python3 -B check_all_period_negative_endpoint.py`.

## Uniform quotient bounds

At either endpoint let $F_0=|\log(1+m)|$ be the zero-momentum fermion energy. Subtracting $\cosh F_0-1=m^2/[2(1+m)]$ from (4) gives $\omega_f\ge F_0$, because $2(1+m)^2-m^2>0$ and $w^2-\sum_i d_i^2\ge0$. For $h=N/6$, (15) gives $Dz\le \coth(\omega_f h)Dx$, including the zero mode interpreted by (12). The ratio bound follows termwise from $\tanh(\omega_f h)\le1$. For $N\ge39$, $F_0\ge\varepsilon/(1+\varepsilon)=1/2593$, and $\coth(F_0h)\le 1+1/(F_0h)<400$. Therefore
$$
 |\tau_{2,0}|<400(-\tau_{1,0}),\qquad |c_{1,0}|\le c_{2,0},\qquad
 0<\delta_{N,0}\le401c_{2,0}(-\tau_{1,0}).                              \tag{4}
$$

A common bound for the complete positive second row at both endpoints is
$$
 c_{2,0}<2^{27}N^{-4}e^{-tF_0}.                                          \tag{5}
$$
Indeed $r\le\sqrt{32}<6$ by $\cosh\omega_f-1\ge w/8$. The clover strength in the two-image upper bound is at most $E+B+2Br\le42\sinh^2\omega_b$. For each nonzero momentum $1-e^{-N\omega_b}>1/2$. The same image factors as in (2) bound the row by $2016N^{-3}\sinh\omega_b\,e^{-t\omega_b-tF_0}$. Since $w\le6\pi^2l^2/N^2$, $N\sinh\omega_b\le\sqrt{48}\pi l<24l$. There are at most $24l^2+2\le26l^2$ labels at level $l\ge1$, with $e^{-t\omega_b}\le e^{-2l/3}<(3/5)^l$. The zero row $36U/N^4$ costs at most $72e^{-tF_0}/N^4$ at both endpoints. Summing the shell bounds proves (5), using $\sum_{l\ge1}l^3q^l=q(1+4q+q^2)/(1-q)^4$ at $q=3/5$.

By the [source numerator identity (31)](../../b08_physical/determinant/all_period_reference_determinant.md), the coefficient multiplying $\sum p Ba Dz$ in the full numerator equals $-\tau_{1,0}>0$, while the other scalar sum has positive coefficient $\sum pB(Dx+rDy)$. At $-\varepsilon$, (3)–(5) give $-\mathfrak m_{N,0}>2^{-11-27}/401>2^{-48}$ for $N\ge42$. The [period-39 endpoint enclosure](finite_ward_endpoints.md) gives the same bound there. At $+\varepsilon$ all the scalar summands are nonnegative. The magnetic zero-mode term alone exceeds $2^{-12}e^{-tF_0}/N^4$ by $U\ge(1+m)^{-t}/[4(1+m)]$ and $b-b^{-1}>\varepsilon$ at $b=1+\varepsilon$. Equations (4)–(5) now give the positive bound in (1).

For each split probe, its numerator is the corresponding signed sum in (3) times the same strictly positive factor $\sum pBr Dy$. This proves the endpoint signs above and below zero at each $N\ge42$. At $N=39$ the magnetic probe has no mass root on the cap, as certified [directly](split_probe_roots.md). The previous [periods 9–36 exclusion](finite_ward_endpoints.md) and [period-six contact](period_six_contact.md) complete the full-probe onset. The fixed-period compact convergence is uniform with one mass derivative. Positivity of the relevant reference determinant on the compact interval, (1), and the intermediate value theorem yield the full signed Haar assertion at each period. The positive-coupling threshold can still depend on $N$; a uniform comparison at $g_N^2=K_0/\log N$ is open.
