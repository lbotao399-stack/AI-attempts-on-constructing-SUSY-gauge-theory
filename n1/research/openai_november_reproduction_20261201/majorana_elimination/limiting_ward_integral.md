# The sign of the limiting compact Ward correction

Wilson–Majorana B08, [Issue 107][issue], input [49c5d130][input]. Human operator Li Botao, OpenAI Codex. Use the limiting integral in [equations (1), (3), (4)][limit], with its original Pfaffian winding density and spin projections. The November calibration fixes the marked density at each cutoff and the chiral reading retains its vacuum normalization. [Massive calibration][qcd] · [Chiral marked reading][su5]

The common limit of $N^4\ell_N(\mu/N^4)$ for bounded $\mu$ is strictly positive. The first inverse-logarithmic coefficient of the fitted bare root has the opposite sign: multiply $-\ell_N$ by the inverse mass slope, whose limit is one in this window. The simultaneous running-coupling remainder remains open.

## Resolving the central twist

For a spatial momentum $x=2\pi n+\theta_s$, $n\in\mathbb Z^3$, write $q=|x|$, $t=\theta_0$, and $L=(q^4+\sum_{i\;\mathrm{spatial\ axes}}x_i^4)/8$. The single-mode winding ratio and the complete mode reading in the limiting integral are
$$
 H=\frac{\cosh q+\cos t}{\cosh q-\cos t},\qquad
 R=\frac{2q\cosh(q/3)\sinh q}{\sinh^2q+\sin^2t}.
$$
If $G=\cosh q-\cos t$ and $F=\cosh q+\cos t$, then $H^2R=2q\cosh(q/3)\sinh(q)F/G^3$. This expression clears the antiperiodic resonance at $(\theta_s,t)=(0,\pi)$. The integrand before the factor $4/|S^3|$ is the normalized winding density times the sum of $(L-\beta_\chi)R$ over the shifted momenta, times $2/(3\mathcal N)$, where $\mathcal N$ is the sum of the neutral readings with central entry $3/2$. The normalization of the winding density divides the product of $H^2$ by $16$ times the nonzero neutral-mode product at the origin.

Average the four assignments of the time coordinate to the components of $\theta=ru$, with $r=|\theta|$, $|u|=1$. For each assignment put $a=u_t^2$ and $b=1-a$. The zero spatial integer mode has
$$
 H^2/16=r^{-4}\big[1+(b-a)r^2/3+O(r^4)\big],\qquad
 R=2b\big[1+(3a-b)r^2/9+O(r^4)\big].
$$
The opposite nonzero integer modes have even Taylor series collectively. Their normalized density has quadratic coefficient $d_s b+d_t a$. Their sum of $(L-\beta_\chi)R$ starts at $3\beta_\chi/2$ with quadratic coefficient $c_s b+c_t a$. In the following four sums the momentum is $x=2\pi n$, $n\ne0$, $t=0$, and primes differentiate $R(q,0)$ in $q$:
$$
\begin{aligned}
 d_s&=\frac16\sum_{n\ne0\;\mathrm{momenta}}
 \left(\frac{4\cosh q}{\sinh^2q}-\frac{8}{q\sinh q}\right),
 &d_t&=-2\sum_{n\ne0\;\mathrm{momenta}}\frac{\cosh q}{\sinh^2q},\\
 c_s&=\frac16\sum_{n\ne0\;\mathrm{momenta}}
 \left[(L-\beta_\chi)(R''+2R'/q)+8LR'/q+4q^2 R\right],
 &c_t&=-\sum_{n\ne0\;\mathrm{momenta}}(L-\beta_\chi)R/\sinh^2q .
\end{aligned}
$$
The spatial coefficients are one sixth of the three-dimensional Laplacian by cubic symmetry, using $x\cdot\nabla L=4L$ and $\Delta L=4q^2$. Fourth derivatives of the nonzero-mode functions near the origin have a summable polynomial times exponential majorant by their winding formulas. Thus the Taylor remainders above are uniform in direction.

The coefficient of $r^{-4}$ cancels because the four values of $a$ average to $1/4$. Their variance is $v=\sum_{i\;\mathrm{four\ axes}}u_i^4/4-1/16$. The resulting coefficient of $r^{-2}$ is
$$
 \frac{2}{3\mathcal N}\left[\frac{3c_s+c_t}{4}
       +2\beta_\chi\left(d_t-d_s-\frac29\right)v\right].
$$
The remainder after subtracting this term is uniformly bounded. At $v=0$ the coefficient lies in $(-6.145,-6.144)$ and at $v=3/16$ it lies in $(-21.954,-21.953)$. The uniform spherical mean has $v=1/16$ in this affine formula, since the mean of each fourth coordinate power on $S^3$ is $1/8$. It lies in $(-11.414,-11.413)$. In the original measure a ball of radius $\rho$ therefore contributes twice this mean times $\rho^2$, with error $O(\rho^4)$. For the interval sums group momenta by signs and permutations through coordinate cutoff 20. Each omitted summand for the norm, lifted norm, $d_s,d_t$ and the constant and linear $\beta_\chi$ terms of $c_s,c_t$ has absolute value at most $200q^5e^{-2q/3}$ for $q\ge6$. This follows from $R\le6qe^{-2q/3}$, $|R'/R|\le3$, $|(R'/R)'|\le2$ and $L\le q^4/4$. The shell $k=\max_i|n_i|$ has at most $26k^2$ terms with $6k<q<11k$. The tail from $k=21$ is bounded by a geometric series starting at $26\cdot200\cdot11^5\,21^7/50^{21}$ with ratio $(22/21)^7/50$. [Central interval replay](check_limiting_ward_center.py)

## Analytic quadrature error on the full twist cube

Use $s=\pi z$, $v=(1,u_1,u_2,u_3)$ in this section, with $z,u_i\in[0,1]$ and $\theta=sv$. The radial coordinate $s$ is the maximum absolute coordinate. Sum over the 16 signs and the four choices of the maximal coordinate. The full integral becomes the integral on the unit four-cube of $(128/\pi)s^3$ times the preceding integrand averaged over the four assignments of time. This change respects the spherical subtraction because the excluded ball is invariant under these assignments.

Continue one of the four integration parameters to the filled Bernstein ellipse of parameter 2 about $[0,1]$, keeping the other three real. Its real part lies in $[-1/8,9/8]$, and the magnitude of its imaginary part is at most $3/8$. In particular $|s|<4$, $|\Re\theta_j|<3.54$, $|\Im\theta_s|<2.05$ in Euclidean spatial norm, and $|\Im t|<1.18$. The same absolute bounds hold when an angular parameter is in this ellipse and $s$ runs in the complex disk $|s|\le1/2$.

For $k=\max_i|n_i|\ge1$, choose $q=(x\cdot x)^{1/2}$ with positive real part. Its real part is at least $(|\Re x|^2-|\Im x|^2)^{1/2}>6k-5.6$. The positive lower bound under the square root follows from $2\pi-3.54>2.05$. Also $|\Im q|\le|\Im x|$, and $\|x\|_2<18k$. The two factors $1\pm e^{-q\pm it}$ in each winding numerator or denominator have perturbation at most $\chi=\exp(1.18-\Re q)$. For all nonzero modes $\chi<0.54$ and their sum is less than $2.25$. For $k\le2$ the [interval check](verify_ellipse.py) uses the directional lower bounds $6.28|n_j|-3.54$ at negative coordinates and $6.28n_j-0.4$ at positive coordinates; on the extra half-disk use $6.28|n_j|-0.6$ at both signs. For $k\ge3$ sum $26k^2\exp(6.78-6k)$. Since $4\log[(1+\chi)/(1-\chi)]\le12\chi$, direct summation of the logarithmic bounds for the modes with $k\le2$, followed by $12\chi$ for the tail, bounds the logarithm of the product magnitude by $19$. The normalized product of nonzero $H^2$ has magnitude at most $e^{19}$. Its real neutral denominator is at least one. The nonzero-mode product and sum are holomorphic by local uniform convergence.

From the exponential form of $R$ the bound on the same ellipse is $|R|\le180|q|e^{-2\Re q/3}$. Using $\|x\|_2<18k$ gives $|L-\beta_\chi|<30000k^4$. Hence the sum of absolute nonzero weighted readings is bounded by $1.2\cdot 10^{11}\sum_{k\ge1\;\mathrm{shells}}k^7/50^k<10^{11}$.

For the spatial zero integer mode, $q^2+t^2=s^2 A$ with $A=\sum_{i\;\mathrm{four\ coordinates}}v_i^2$ and $\Re A\ge55/64$. The identity
$$
 G=\frac{s^2 A}{2}\,
 \frac{\sinh((q+it)/2)}{(q+it)/2}\,
 \frac{\sinh((q-it)/2)}{(q-it)/2}
$$
holds also at vanishing arguments by continuation. Each argument has imaginary part bounded by $2.8$. Since $|\sinh(x+iy)|^2=\sinh^2 x+\sin^2 y$ for real $x,y$ and $\sin(2.8)/2.8>1/10$, one has $|G|>|s|^2/240$ away from $s=0$. All cleared central expressions are even in $q$ and holomorphic in $q^2$ there. For $|s|\ge1/2$ use $|G|^{-1}<960$, $|H|\le1+1920\cosh(1.18)$ and $|q|\le\|x\|_2<6.6$ in the cleared reading. The interval check gives a modulus bound $2\cdot10^{29}$ for the full integrand including its price, using $\mathcal N\ge3/2$. On the disk of radius $1/2$ the only possible pole after the $s^3$ Jacobian is simple. Its residue before the time average is proportional to $A^{-2}\beta_\chi(3/2-2+2v_t^2/A)$. Summing over the four time choices gives zero also for a complex angular parameter. The maximum modulus principle gives the same bound throughout the disk.

The Chebyshev coefficients of a one-variable function bounded by $2\cdot10^{29}$ on this ellipse are at most $4\cdot10^{29}2^{-j}$ in absolute value at order $j\ge1$, by the Cauchy coefficient bound after the Joukowski change of variable. The order-$h$ Gauss–Legendre rule integrates through degree $2h-1$. Integration and positive quadrature have sup-norm operator bound one. Telescoping the four coordinate replacements thus gives absolute error at most
$$
 64\cdot10^{29}2^{-2h}.                                                   \tag{1}
$$
At order 64 it is less than $2/10^8$. This bound is for the infinite-momentum, centrally paired continuum integrand.

## Enclosing the Gauss sum

The [node generator](gauss_nodes.py) brackets every Legendre root with a rational sign change of width $2^{-84}$. Two applications of Markov's inequality give $|P_h''|\le h^4$ on $[-1,1]$. On each bracket enclose the shifted positive weight $1/[(1-x^2)P_h'(x)^2]$. The output stores binary64 interval endpoints as exact hexadecimal numbers.

The [interval evaluator](ward_integral.cpp) computes the original winding density and centered weighted reading at every node. If the momentum cube ends at coordinate $K\ge5$, for each omitted shell $k\ge K+1$ we have $(2k-1)\pi\le q<12k$, $0\le (L-\beta_\chi)R\le(5/4)q^5e^{-2q/3}$, and $|\log H^2|\le10e^{-q}$. Use $e^\pi<24$, $e^{2\pi/3}<9$, $e^6>400$ and $e^4>50$. The aggregate winding-log tail has absolute value bounded by $6240\sum_{k>K\;\mathrm{shells}}k^2/400^k$. The bracket tail lies between zero and $(26\cdot5\cdot12^5\cdot9/4)\sum_{k>K\;\mathrm{shells}}k^7/50^k$. The first term and the next-to-first term ratio bound each full tail geometrically. Both the twisted product and its neutral normalization include this winding error.

Compile in nearest-rounding IEEE binary64 without fast math or fused contractions. The interval operations pad each rounded endpoint by one outward ulp. For a nonzero-mode momentum, write $j=\lfloor16q\rfloor$, $r=(q-j/16)/3$. The lookup interval for $e^{-j/48}$ is obtained by positive Taylor bounds and interval multiplication. For $0\le r\le1/48$, the degree-five Horner sum for $e^{-r}$ has truncation error at most $(1/48)^6/720$. Subtraction in the range reduction is exact by Sterbenz's lemma, including $j=0$ directly. Each Horner coefficient, division, addition and product has absolute roundoff below $2^{-51}$: all intermediate magnitudes are below two and the factors $r$ are below one. Their accumulated error, including rounding $r$, is below $64\cdot2^{-52}$. The total is below the evaluator's $2^{-41}$ radius. Entire sine and hyperbolic factors use 23 even Taylor orders with the first retained final term bounding the rest for squared argument below 49. The central enclosure uses $G=2\sinh^2(q/2)+2\sin^2(t/2)$ and the cleared expression for $H^2R$.

The original order-64 calculation used the coordinate momentum cutoff 8. The cluster completed order 64 at cutoff 11 and order 72 at cutoff 14, with 11,714,560 and 18,669,312 time-sector evaluations. Intersecting the three exact dyadic enclosures after adding (1) to each gives
$$
 399.9808330 < \lim_{\substack{N\to\infty\\3\mid N}} N^4\ell_N(\mu/N^4) < 399.9808418.
$$
The corresponding first coefficient for the fitted bare root has the opposite sign since the ordered slope tends to one. [Higher logarithmic coefficients in the same signed measure](compact_ward_log_coefficients.md).

[Bound inputs, Slurm job IDs and shard outputs](limiting_ward_certificate.json) · [Exact aggregation and node check](check_limiting_ward_certificate.py). For a serial order-72 replay use `python3 -IB gauss_nodes.py 72 > gauss72.txt`, compile with `g++ -O3 -std=c++17 -fno-fast-math -ffp-contract=off ward_integral.cpp -o ward_integral`, and run `./ward_integral gauss72.txt 72 14 0 1`. The cluster used 64 shards at this order. Distinct internal OpenAI Codex reviewers `scope_review` and `transfer_review` checked the analytic error and the original outward node calculation respectively.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/49c5d130a3fa33a6f1268fbf89eb42184f70aad7
[limit]: critical_holonomy_response_limit.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L153-L168
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
