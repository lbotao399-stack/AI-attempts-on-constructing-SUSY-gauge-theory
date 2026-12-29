# Large boxes above the flavor threshold

Take any of the models in [Limits](sqcd_limits.md) with $n>3d$. The first limit is always $g\downarrow0$ at fixed even side $N$. We now take $N\to\infty$ in its **full leading law**, including the antiperiodic Pfaffian and periodic massless zero-mode factors. The two one-loop prescriptions have the same second limit despite giving different finite-box weights. The first distinction between them is an explicit inverse logarithm.

## 1. Limit and an observable with a closed distribution

Use $F_N,\mathcal C,\mathcal J_N$ and the definitions of $M,d\Sigma$ in [Limits (1), (5)](sqcd_limits.md#1-inputs-constants-and-observables). Put
$$
   L=\log N,\qquad \rho=N^{-2/3}L^{-1/6},\qquad u=N^2\rho^2,\qquad
   \mathfrak c_N=\frac{\det' K_{\rm per}}{N^2\det K_{\rm AP}}.
$$
The first-limit value $z_0$ of $g\phi$ has law proportional to the integrand in $\mathcal J_N$. Set $Z=z_0/\rho$ and now write $\lambda_i$ for the eigenvalues of $M(Z)$. Define
$$
 \begin{aligned}
        T(Z)&=\frac{\operatorname{tr} M(Z)^3}{16\pi^2},\\
        \mathcal J_\infty&=\int_{\mathcal C}
                        e^{-T(Z)}\frac{d\Sigma(Z)}{\sqrt{\det M(Z)}}.
 \end{aligned}                                                          \tag{1}
$$

**Theorem.** The integral in (1) is positive and finite. In total variation, including after multiplication by any fixed polynomial weight in $\|Z\|$, the law of $Z$ tends to
$$
        d\nu_\infty=\mathcal J_\infty^{-1}
                   e^{-T(Z)}\frac{d\Sigma(Z)}{\sqrt{\det M(Z)}} .
                                                                        \tag{2}
$$
In particular,
$$
 \begin{aligned}
        \mathcal J_N&\sim \rho^{2n-6d}(\mathfrak c_N u)^{2d}\mathcal J_\infty,
           &\mathfrak c_N&\longrightarrow\mathfrak c=0.11494357\ldots,\\
        T&\ \sim\ {\rm Gamma}((n-d)/3,\ \text{rate }1)
                          &&\text{under }\nu_\infty.                   \tag{3}
 \end{aligned}
$$
The decimal is for orientation. A convergent integral for the constant is given below. The Gamma variable is independent of the direction $Z/\|Z\|$. It follows at once that the mixing does not disappear. For example the relative variance of $\operatorname{tr}M^3$ is $3/(n-d)$. Dropping the spin boundary signs would change the finite normalization problem.

Here is the first correction. Write $A=3/(64\pi^2)$, and use $B=1/K$, $X=F(1+\alpha K^2)^2$ in the notation of [Matching](sqcd_matching.md). With $r=|p|$ near the origin, $\theta=p/r$, put
$$
 \begin{aligned}
    \delta_0(\theta)&=(2-\textstyle\sum_\mu\theta_\mu^4)/4,\\
    b_\alpha&=2\int_{\rm BZ}
       \left\{\frac{B^3-X^3}{3}
               -{\bf1}_{r<1}\frac{\delta_0(\theta)}{r^4}\right\}
                                                  \frac{d^4p}{(2\pi)^4},\\
    W_L(Z)&=\sum_i\lambda_i^3
             \left(\frac A3\log L+b_\alpha-A\log\lambda_i\right).
 \end{aligned}                                                          \tag{4}
$$
Combine the terms in braces before integrating. The integral converges absolutely in this form. For the rescaled probability measure $\nu_N$ and any bounded measurable test $f$ or one bounded by a fixed polynomial in $\|Z\|$,
$$
 \begin{aligned}
  \frac{\mathcal J_N}{\rho^{2n-6d}(\mathfrak c_N u)^{2d}\mathcal J_\infty}
      &=1-\nu_\infty(W_L)/L+O((1+\log L)^2/L^2),\\
  \nu_N(f)&=\nu_\infty(f)-\operatorname{Cov}_{\nu_\infty}(f,W_L)/L
                                      +O_f((1+\log L)^2/L^2).
 \end{aligned}                                                          \tag{5}
$$
The error depends on the test envelope. In particular
$$
            b_{\alpha_*}-b_0=-\tfrac23\int_{\rm BZ}
                          (X_{\alpha_*}^3-F^3)\frac{d^4p}{(2\pi)^4}<0.
                                                                        \tag{6}
$$
For the same $N$, the shift in the mean $T$ from the original vertex to the filtered one has leading coefficient $-16\pi^2(b_{\alpha_*}-b_0)(n-d)/3$ times $1/L$. This compares two varying bare prescriptions **in the order of limits specified above**.

## 2. Separating the two momentum grids

Define the residual
$$
 R_\alpha(x)=2\int_{\rm BZ}[\log(1+xB)-\log(1+xX)]\frac{d^4p}{(2\pi)^4}
                                      -2I_1 x+I_2 x^2 .
$$
For every fixed $x_0$ and uniformly on $0\le x\le x_0$,
$$
 \begin{aligned}
    \log F_N(x)&=-N^4 R_\alpha(x)+2A_N(x)+O_{x_0}(N^{-2}),\\
    A_N(x)&=\sum_{\rm AP}\log(1+x/K)
                  -\sum_{{\rm per},\,p\ne0}\log(1+x/K).
 \end{aligned}                                                          \tag{7}
$$
To see the error, the only sum left to compare with its integral is the AP sum of
$$
   D_x(p)=\log(1+xX)-\log(1+xB)
         =\log\left(1-(B-X)\frac{K x}{K+x}\right).
$$
On the punctured small ball $\partial^j(B-X)=O_j(r^{-j})$, with $\partial^j$ any momentum derivative of order $j$. This follows from [Matching (7)](sqcd_matching.md#3-sign-and-infrared-behavior) by Taylor expansion in polar coordinates, since $K/r^2$ is bounded away from zero and $(\omega-1)/r^4$ is smooth in radius and direction. Also $\partial^j(Kx/(K+x))=O_j(r^{2-j})$ uniformly in $x\ge0$, by rescaling each annulus and using $x/r^2$ as parameter. Hence $\partial^jD_x=O_j(r^{2-j})$ there. Away from zero use smoothness for bounded $x$. Extend by zero at the puncture. A dyadic smooth partition and eight integrations by parts on each annulus of radius $r$ bound its Fourier coefficient at $k$ by $C r^6(1+r|k|)^{-8}$. Summing gives $C(1+|k|)^{-6}$. The alias sum at nonzero multiples of $N$ multiplied by $N^4$ is $O(N^{-2})$. This proves (7). Estimating the two logarithms separately against their integrals would not give this error.

For $x\ge x_0$ with $x_0$ chosen sufficiently large, the simple bound
$$
                         F_N(x)\le e^{-c N^4 x^2}                       \tag{8}
$$
is uniform. Drop the periodic denominator and use $\log(1+xX)\le\log(1+x)+\log(1+X)$. The AP average of the last term is bounded by shell counting near zero using $X\le C/r^2$ there. The negative $-I_2 x^2$ dominates by strict positivity of both matched $I_2$.

## 3. A finite determinant constant

Put $v=N^2 x$ and take the lattice heat trace difference
$$
         H_N(t)=\sum_{\rm per}e^{-tN^2 K}-\sum_{\rm AP}e^{-tN^2 K}.
$$
We use the bounds
$$
   |H_N(t)|\le Ct\ (0<t\le1),\qquad
   |H_N(t)-1|\le C e^{-ct}\ (t\ge1).                                 \tag{9}
$$
For the first put $s=N^2t$ and $f_s=e^{-s K}$. Its derivatives of order eight have $L^1$ norm at most $Cs^2$ for $s\ge1$, by the quadratic lower bound on $K$ and $O(r)$ first derivatives at zero. For $s\le1$ the bound is $Cs$. The difference of the two sums retains only the nonzero aliases, so is bounded by $C N^{4-8}$ times that norm. This gives (9). For $t\ge1$ use $N^2 K\ge c|j+\sigma|^2$ on the centered integer grids with shift $\sigma=0$ or $\mathbf1/2$, separating the periodic zero. At each $t>0$, dominated convergence on those grids gives
$$
         H(t)=\sum_{j\in\mathbb Z^4}
           \left(e^{-4\pi^2 t|j|^2}-e^{-4\pi^2 t|j+\mathbf1/2|^2}\right).
$$
For $v>0$ direct subtraction of the log determinants gives
$$
 \begin{aligned}
   A_N(x)&=\log(\mathfrak c_N v)+D_N(v),
       &D_N(v)&=\int_0^\infty e^{-v t}H_N(t)\,\frac{dt}{t},\\
   \log\mathfrak c_N
       &=-\int_0^\infty (H_N(t)-1+e^{-t})\,\frac{dt}{t},
       &\log\mathfrak c&=-\int_0^\infty (H(t)-1+e^{-t})\,\frac{dt}{t}.
 \end{aligned}                                                          \tag{10}
$$
Here $D_N(v)$ denotes only the log determinant difference in this section. Apply the scalar integral for a difference of logarithms and retain the periodic zero as $\log x$. Then send $v\downarrow0$ using $\log v=\int(e^{-t}-e^{-vt})\,dt/t$ and $A_N(0)=0$. The bounds (9) justify these operations and $\mathfrak c_N\to\mathfrak c>0$.

For completeness an evaluation of the last constant uses Jacobi's four-square identity. With the nome $e^{-4\pi^2 t}$, $H=\vartheta_3^4-\vartheta_2^4=\vartheta_4^4$. The coefficient at $j\ge1$ is $(-1)^j 8\sum_{k\mid j,\,4\nmid k}k$. Summing the divisor series and subtracting twice its odd part gives the Mellin integral for $H-1$ at $\operatorname{Re}s>2$,
$$
 \Gamma(s)\,(4\pi^2)^{-s}\,
       8(-1+6\cdot2^{-s}-8\cdot 2^{-2s})\zeta(s)\zeta(s-1).
$$
Adding $\Gamma(s)$ continues the integral for $H-1+e^{-t}$ to zero by (9). The bracket multiplying $\Gamma$ now vanishes there. Differentiating using $\zeta(0)=-1/2$, $\zeta(-1)=-1/12$ and $\zeta'(0)=-\log(2\pi)/2$ gives
$$
                 \log\mathfrak c=-\log(2\pi)-\tfrac{10}3\log2
                                                  -12\zeta'(-1).
$$
The limit proof requires only the integral in (10).

For $v\ge1$, $|D_N(v)|\le C/v$. For $v\le1$ the combined formula $A_N=\int(1-e^{-v t})(1-H_N(t))\,dt/t$ is $O(v)$. We conclude, uniformly in $\lambda\ge0$ and for $u\ge1$,
$$
 \left|\frac{e^{2A_N(\rho^2\lambda)}}{(\mathfrak c_N u)^2}
                                  -\lambda^2\right|
                   \le C(1+\lambda)/u .                               \tag{11}
$$
In particular this is an absolute estimate at a vanishing mass eigenvalue. A relative error there would be unbounded.


## 4. The small-mass expansion with an integrable remainder

In [Matching (5)](sqcd_matching.md#2-derivation-with-the-actual-half-overlap), after subtracting the two local terms and dividing by $x^3$, the integrand is $2\int_X^B t^2/(1+xt)\,dt$. In $r<1$ remove
$$
                        2\delta_0(\theta)\frac{r^{-4}}{1+x/r^2}.
$$
For small $r$ the width is $B-X=\delta_0+O(r^2)$ and both endpoints are $r^{-2}+O(1)$. The difference after removal is bounded by $C r^{-2}$ using the derivative of $t^2/(1+xt)$, and its $x$ derivative by $C r^{-4}$ using that of $t^3/(1+xt)^2$. Indeed on these endpoints the two $t$ derivatives are bounded by $C t$ and $C t^2$. The resulting integral differs from its value at $x=0$ by $O(x(1+|\log x|))$ by splitting at $\sqrt x$. Off this ball of radius one the error is $O(x)$. The removed term integrates to $A\log((1+x)/x)$ since the spherical mean of $\delta_0$ is $3/8$. Thus
$$
       R_\alpha(x)=x^3\left\{A\log(1/x)+b_\alpha
                                    +O(x(1+|\log x|))\right\}.         \tag{12}
$$
Identity (6) follows directly, with integrand at most $C r^{-2}$ in modulus near the origin. By strict positivity in Matching and (12) there is a uniform lower bound on $0<x\le1$ of $c x^3(1+\log(1/x))$, and on $1\le x\le x_0$ of $c x^2$.

Consequently for $\lambda\ge1$ and $x=\rho^2\lambda\le x_0$,
$$
                        N^4 R_\alpha(x)\ge c'\lambda^2.               \tag{13}
$$
Indeed for $x\le1$, $x(1+\log(1/x))$ increases and $N^4\rho^6(1+\log(1/\rho^2))$ stays bounded below. The other interval is immediate. For $x\ge x_0$ use (8) directly.

## 5. Integration up to the singular cone

Write $\mathcal S_1$ for the unit section of $\mathcal C$. It satisfies
$$
        \int_{\mathcal S_1}(\det M(\theta))^{-5/2}\,d\Sigma(\theta)<\infty .
                                                                        \tag{14}
$$
Indeed take any fixed even side in [Limits (5)](sqcd_limits.md#3-above-the-threshold) on $1\le\|z\|\le2$. All the $F_N$ have a positive lower bound on the resulting compact mass range. The radial power in that measure is $2n-6d-1>-1$. This justifies even the stronger singular denominator near the origin. Also $\operatorname{tr} M(Z)\asymp\|Z\|^2$ since $C_E>0$.

Changing variables $z_0=\rho Z$ gives the scaled Jacobian and denominator factor $\rho^{2n-6d}$. After extracting $(\mathfrak c_N u)^{2d}$ the remaining density against $d\Sigma$ is
$$
       (\det M(Z))^{-5/2}
                  \prod_{i=1}^d\frac{F_N(\rho^2\lambda_i)}
                                      {(\mathfrak c_N u)^2}.
$$
By (7)–(8), (11) and (13), the product is bounded by $C(1+\|Z\|)^k e^{-c\|Z\|^4}$ for some fixed $k$. This is integrable even with the full singular denominator by (14). For fixed $Z\in\mathcal C$, (11) gives the factors $\lambda_i^2$ and (12) gives
$$
            N^4R_\alpha(\rho^2\lambda_i)\to
                            \tfrac43 A\lambda_i^3=\lambda_i^3/(16\pi^2).
$$
The product cancels two powers of $\det M$, yielding (1)–(3) by dominated convergence. The radial Jacobian in (2) is $r^{2n-2d-1}dr$ and $T(r\theta)=r^6 T(\theta)$ with $T(\theta)$ bounded above and below by positive constants. Transforming to $T$ proves the Gamma and independence statements.

For (5) restrict first to $\max_i\rho^2\lambda_i\le x_1$ for a fixed small $x_1$. The omitted tails in either measure, with polynomial moments, are $O(e^{-c/\rho^4})$ after weakening the constant. By (11) and (13) replacing each grid factor by $\lambda_i^2$ costs $O(1/u)$ in integrated absolute error. The alias errors in (7) cost $O(N^{-2})$. Moreover (12) gives
$$
        \sum_i N^4 R_\alpha(\rho^2\lambda_i)
             = T(Z)+W_L(Z)/L+O\big(\rho^2(1+\|Z\|)^k\big).
$$
Here one uses $\lambda^4|\log\lambda|$ bounded near zero and $N^4\rho^6=1/L$. For the exponential, interpolate linearly between the exact left side and $T$. Throughout the interpolation the exponent cost is bounded below by $c\|Z\|^4-C$ by (13) and (1). Taylor's formula with integral remainder therefore costs at most $C(1+\log L)^2/L^2$ after integration against the common envelope, also for any indicated tests. This proves the first line of (5) and the same expansion with an insertion. Dividing proves the second line.

The proof compares the two sequential limits of the compact model. Neither the factor $N^4 R_\alpha$ nor the inserted functions of $Z$ were used as a postulated finite-lattice potential. In particular the nonzero result in (1) is compatible with a scalar mean that diverges at the first step and a spectrum of masses going to zero in **lattice** units at the second.


## 6. Reproducible finite readings

[The numerical routines](sqcd_volume.py) evaluate (10) by a Poisson switch and (4) by radial subtraction, independently of the finite momentum products. To reproduce the subtraction on the chart $p=s\pi(1,t_1,t_2,t_3)$, $0<s,t_i<1$, set $r_0=\|(1,t)\|$. With the four chart choices and reflections included the singular term to remove is $8\delta_0/(\pi^4 r_0^4 s)$. Subtract it through $s=1$ and add back the angular integral of $8\delta_0\log(\pi r_0)/(\pi^4 r_0^4)$. The numerical values are $b_0\simeq0.00342071623$ and $b_{\alpha_*}\simeq-0.00002862056$. Their ordering has the analytic proof (6).

For $U(1)$ with two pairs the measure in [Limits section 10](sqcd_limits.md#10-checks-by-a-different-integration-order) reduces to $F_N(t)\,dt$ up to normalization. The following are numerical expectations of $T=(t/\rho^2)^3/(16\pi^2)$ and $T^2$ using that exact finite product.

| $N$ | Original mean | Original second moment | Filtered mean | Filtered second moment |
|---:|---:|---:|---:|---:|
| 8 | 0.8713 | 2.3209 | 1.4539 | 6.5036 |
| 16 | 1.0174 | 2.7087 | 1.4452 | 5.4654 |
| 32 | 1.0879 | 2.8049 | 1.4024 | 4.6623 |
| 64 | 1.1223 | 2.7929 | 1.3611 | 4.1142 |
| Limit from (3) | 1 | 2 | 1 | 2 |

The difference is substantial even at $64$. In particular a monotonic extrapolation of the first column would be misleading. The [finite checks](check_sqcd_volume.py) compare two quadrature orders, the heat integral with the zeta value, and several finite grid errors in (7). They do not certify the decimal digits or convergence rates.
