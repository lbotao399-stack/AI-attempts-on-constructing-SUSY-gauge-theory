# Refinement bound for the first toron correction to the physical Ward zero

Let $m_{0,N}$ be the simple central bare zero of the [separated Ward estimator](separated_ward_refinement.md), with $t/N$ in a compact subinterval of $(0,1/2)$. For sufficiently large $N$ the [signed first inverse-logarithmic displacement](regular_ward_harmonic_finite_part.md) satisfies
$$
 \left|\lim_{g\downarrow0}\log(1/g)\,[m_{\rm WI,N}(g)-m_{0,N}]\right|
                  \le C N^{-4}.                        \tag{1}
$$
The scaled left side before taking absolute values has the explicit finite-part limit below. The $g$ limit in (1) is taken on each fixed torus.

**Uniform angular weight.** Use $\alpha=2\theta$ modulo $2\pi$ in each component and let $\rho=|\alpha|$ in the principal cube near each center. Write $P_m(\theta)$ for the flat Pfaffian and $W_N(\theta)$ for the complete angular density in the numerator of (1) of the [finite-part formula](regular_ward_harmonic_finite_part.md), divided by its denominator. For $|m|\le M/N^4$, uniformly in the four angles,
$$
 0\le W_N(\theta)\le C/\rho^4,
 \qquad W_N(\theta)=\frac{1+O(\rho)}{\pi^2\rho^4}\quad(0<\rho<1/4).       \tag{2}
$$
Indeed the pure ratio before squaring is $\prod_{k\ne0}\lambda(k)/\prod_k\lambda(k+\alpha/N)$, with periodic $k$ and $\lambda(k)=4\sum_j\sin^2(k_j/2)$. For the flat Pfaffian ratio the two conjugate charged colors contribute the square of $\prod_p D_m(p+\alpha/N)/\prod_p D_m(p)$, where $p$ has thermal time momentum, and $D_m=(m+W)^2+\sum_j\sin^2p_j$. The single neutral factor cancels. At a charged zero the upper bound holds by continuity of the Pfaffian polynomial.

For either positive symbol replace $D_m(p)$ or $\lambda(p)$ in its logarithm by that symbol plus $N^{-2}\chi(Np)$, with a fixed smooth nonnegative cutoff one for $|Np|\le 2$, zero for $|Np|\ge4$, in the principal momentum ball. Call the modified logarithm $f_N$. Its derivatives of each positive order $j$ cost $C_j(|p|+N^{-1})^{-j}$ near zero and are uniformly bounded elsewhere, by differentiating its positive denominator. In particular for $j>4$ the $L^1$ norm of a derivative of order $j$ is at most $C_jN^{j-4}$. The absolute Fourier coefficient at $N l$, for nonzero integer four-vector $l$, is therefore at most $C_jN^{-4}|l|^{-j}$. The full unnormalized sum of $f_N$ on a shifted grid equals $N^4$ times its Fourier series at these multiples, with phases $e^{il\cdot\alpha}$ and an additional unit thermal sign when appropriate. Take $j=7$. Its oscillation and its first angular derivative are uniformly bounded, with the constant Fourier coefficient cancelling in ratios.

Only a bounded number of actual modes lie in the cutoff ball. For the numerator of the fermion determinant ratio restoring a modified symbol can only lower its value; the central denominator is bounded below relative to its capped symbol because every thermal time momentum has magnitude at least $\pi/N$. For the inverse gauge determinant all but a nearest four-momentum are bounded by a fixed multiple of their capped-to-uncapped ratio, since their distances are at least $c/N$. The one omitted central numerator and the singular shifted denominator yield at most $CN^2/\rho^2$ in the unsquared gauge product. Near $\rho=0$, factor out just $1/\lambda(\alpha/N)$; the resulting gauge product equals one at zero, has bounded logarithmic derivative by the same capped proof, and is $1+O(\rho)$. For this step the capped lowest mode is kept in the *ratio* between the two capped sums: its central-to-shifted quotient is smooth as a function of $\alpha$ with bounded log derivative, and cancels when the uncapped lowest denominator is explicitly extracted. The fermion product likewise equals one at zero with bounded logarithmic derivative for $\rho<1/4$. Since $N^2\lambda(\alpha/N)=\rho^2[1+O(\rho^2/N^2)]$ and the regular normalization includes $1/(\pi^2N^4)$, these facts give (2).

**Central directional cancellation at the refined scale.** Put $L=1+\log N$. For $X=\chi,S$ let $C^{\rm reg}_{\gamma X}$ denote the regular temporal projection and $a_{\gamma X}$ its central weak-coupling limit. Let $H_0=-\delta F_0/N^4$ be the temporal harmonic susceptibility of the periodic spatial zero gauge mode, and put $D_0=m-m^2/(2(1+m))$; thus $H_0=O(N^{-4})$, $D_0=O(N^{-4})$. For $0<\rho<1/4$ one has
$$
 \begin{split}
 C^{\rm reg}_{\gamma\chi}-a_{\gamma\chi}
 &=H_0\left(\frac43\frac{|\boldsymbol\alpha|^2}{\rho^2}-1\right)
                  +O(N^{-4}\rho L),\\
 C^{\rm reg}_{\gamma S}-a_{\gamma S}
 &=D_0 H_0\left(\frac43\frac{|\boldsymbol\alpha|^2}{\rho^2}-1\right)
                  +O(N^{-8}\rho L).
 \end{split}                                                        \tag{3}
$$
For a mode with spatial integer label $n\ne0$, the explicit image formula in the [regular matrix bound](regular_flat_uniform_mass.md) and its first angular derivatives cost at most $C N^{-1}(1+|n|)^C e^{-c|n|}$ for $H(q)$. To differentiate, use $q=(2\pi n+\boldsymbol\alpha)/N$, $NE_f,NE_g\ge c|n|$, $|\partial_{\alpha_i}E_f|+|\partial_{\alpha_i}E_g|\le C/N$ from the dispersion formulas, and both image denominators bounded away from zero. The derivative of $N^4d_q$ costs at most $C(1+|n|)^4$. The resulting total angular changes are $C\rho N^{-4}$ for the susceptibility and $C\rho N^{-8}$ for the supercurrent.

For the spatial integer zero mode of a charged color, separate its single lowest temporal gauge frequency $\alpha_0/N$ in the $A$ kernel. Its contribution is
$$
 A_0=\frac{e^{it\alpha_0/N}}N\frac{M(\boldsymbol\alpha/N)}{\lambda(\alpha/N)}
     =\frac{2|\boldsymbol\alpha|^2}{N\rho^2}+O(\rho/N),
 \qquad |\delta A_0|\le C\rho/N^2.
$$
On the other temporal frequencies absolute summation gives $|A-A_0|\le C\rho^2/N$ and $|\delta(A-A_0)|\le C\rho^2L/N^2$: $M\le C\rho^2/N^2$ and the inverse denominator and its sine multiple are bounded by $CN^2/j^2$ and $CN/j$ on nonzero principal temporal integer shells. On the oppositely shifted thermal grid the fermion time sums give $|F|\le CN$, $|\delta F|\le CL$, $|\delta F-\delta F_0|\le C\rho L$. Indeed the phase derivative $t/N$ costs a bounded factor; differentiating the sine numerator and fermion denominator costs at most $C/(N|p|^2)$ before the normalized time summation, using $D_m\ge c|p|^2$ for small thermal $p$ and $|p_0|\ge c/N$. Away from the origin all derivatives are bounded. Hence the charged $H=-A\delta F-(\delta A)F$ differs from $-2|\boldsymbol\alpha|^2\delta F_0/(N\rho^2)$ by $C\rho L/N$. For this mode $|d_q-D_0|\le C\rho/N^4$ by the exact Wilson numerator and $|m|\le M/N^4$. The two charged directions carry total color weight $2/3$; the neutral regular mode at zero contributes zero. Subtracting the central harmonic gives (3).

On $\rho\ge1/4$, (2) and the [uniform regular-flat bounds](regular_flat_uniform_mass.md) give $C N^{-4}$ and $C N^{-8}$ control of the two angular integrands respectively, including their central subtractions. In the inner ball, permuting the four axes averages the directional parentheses in (3) to zero. The leading density $1/(\pi^2\rho^4)$ and symmetric cutoff are invariant under these permutations. The remaining singularity is bounded by $C N^{-4} L/\rho^3$ or $C N^{-8}L/\rho^3$, both integrable in four dimensions. The extra harmonic boundary term in the finite-part theorem obeys the same respective powers without the logarithm. Thus the actual signed first-order coefficients of $C_{\gamma\chi}$ and $C_{\gamma S}$ are bounded by $C N^{-4}L$ and $CN^{-8}L$. At the central bare root the slope of $a_{\gamma S}$ is $a_{\gamma\chi} b'_N(m_{0,N})\ge cN^{-4}$ by the [refined free response](separated_ward_refinement.md). The temporal mixing row has zero first coefficient. Division initially gives $C N^{-4} L$ for the ordered first coefficient.

## Removing the logarithm and the ordered limiting coefficient

Retaining the Fourier phases removes this logarithm, giving (1), and the bounded scaled coefficient has an explicit limit when $t/N\to\tau\in(0,1/2)$. In (3) the two logarithms came from taking absolute values of time-frequency sums of a sine over a quadratic denominator. Retain the phase $e^{2\pi i j t/N}$ instead. Its consecutive partial sums are bounded by $C_\tau$. On either half of the principal temporal grid the sampled amplitude $\sin p_0/[2u(\cosh E_f-\cos p_0)]$ is bounded by $CN$ and has total variation at most $CN$: away from the two nearest temporal grid points integrate the bound $C/|p_0|^2$ on its derivative, while the two nearest endpoints cost at most $CN$ by the thermal gap in the central angular region. The mode phase from the shift is constant across this geometric sum. Summation by parts, including its $1/N$ normalization, now gives $|\delta F|\le C$. In differentiating its phase the amplitude is this same bounded sum. All other differentiated terms were already absolutely bounded, so $|\delta F-\delta F_0|\le C\rho$. The identical argument for the gauge centered derivative with its lowest integer mode removed bounds $|\delta(A-A_0)|\le C\rho^2/N^2$: remove that index before summation, treat both new endpoints separately and use the remaining temporal gap. Hence (3) and its integrated bounds hold with $L=1$.

Let $\mu_* =\lim N^4 m_{0,N}$ and $h_*=\tfrac12+\sum_{n\ne0}H_n$ be the [explicit central limits](separated_ward_refinement.md). For $\xi\in\mathbb R^3$, $k=|\xi|>0$ and a unit complex temporal phase $x$, put
$$
 H(\xi,x)=k\bigl(e^{-2\tau k}+e^{-2(1-\tau)k}\bigr)
        \frac{1-e^{-2k}}{|1-e^{-2k}x^2|^2},\qquad
 d(\xi)=\frac{|\xi|^4+\sum_i\xi_i^4}{8} .
$$
This follows directly from the charged image formula: the gluon and fermion energies times $N$ both tend to $k$, the difference of their two inverse hyperbolic sines divided by $N$ tends to zero, and $DP=1-e^{-2k}$ at $r=s=e^{-k}$. For almost every angle define
$$
 S(\alpha)=\tfrac13\sum_{b=0,\pm1}\
   \sum_{\substack{n\in\mathbb Z^3\;(\mathrm{spatial\ modes})\\(n,b)\ne(0,0)}}
     [\mu_*+d(2\pi n+b\boldsymbol\alpha)]
        H(2\pi n+b\boldsymbol\alpha,e^{ib\alpha_0}).
$$
The neutral zero mode is removed in the regular covariance. The uniform shell estimates used above give $N^8 C^{\rm reg}_{\gamma S}(\theta,m_{0,N})\to S(\alpha)$ for almost every angle, by summable exponential domination. The central harmonic term times $N^8$ tends to $\mu_*/2$.

For clarity the continuum limit $W_\infty$ of the relative determinant density (2) has the following finite-product representation. With the same cutoff $\chi$, let $c_R(p)=|p|^2/(|p|^2+R^2\chi(p/R))$, and write $e_0$ for the temporal unit vector. At angles where the central and exceptional singularities are absent,
$$
 W_\infty(\theta)=\frac1{\pi^2}\lim_{R\to\infty}\left[
 \frac1{R^2}\frac{\prod_{n\ne0}c_R(2\pi n)}{\prod_n c_R(2\pi n+\alpha)}
 \frac{\prod_n c_R(2\pi n+\pi e_0+\alpha)}{\prod_n c_R(2\pi n+\pi e_0)}
 \right]^2 ,\qquad n\in\mathbb Z^4.
$$
Every product at fixed $R$ has only finitely many nonunit factors. To prove this, cap the two lattice symbols at radius $R/N$ by adding $(R/N)^2\chi(Np/R)$. For fixed $R\ge1$ and $N$ sufficiently large the order-$j>4$ derivative bound now has $L^1$ norm $C_j(N/R)^{j-4}$ with constants independent of $R,N$. The Poisson estimate for the angular oscillation of each complete capped log sum consequently costs at most $C_j R^{4-j}$. The uncapped-to-capped factors converge one by one to $c_R$, since $Nm_{0,N}\to0$ and the rescaled Wilson quadratic denominators tend to $|p|^2$. The only omitted gauge mode contributes exactly $1/R^2$ after extracting the factor $N^2$. Thus the limsup and liminf of the log of the lattice density differ by at most $C_j R^{4-j}$, and its limiting value differs from the log of this explicit finite product by the same bound. This proves existence of both limits. Equation (2) supplies uniform control near the excluded angles.

Writing $\mathop{\rm FP}\int$ for the same symmetric cutoff limit as in (1) of the [finite-part formula](regular_ward_harmonic_finite_part.md), one obtains
$$
 \boxed{\displaystyle
 \lim_{N\to\infty}N^4\lim_{g\downarrow0}\log(1/g)
       [m_{\rm WI,N}(g)-m_{0,N}]
       =-\frac{\mathop{\rm FP}\int W_\infty(\theta)S(2\theta)\,d^4\theta
                         -\mu_*/12}{h_*}.}
$$
The integration uses $[-\pi,\pi)^4$ and $2\theta$ reduced modulo $2\pi$. At each center subtract the permutation-mean-zero directional term in (3) with the leading density $1/(\pi^2\rho^4)$, whose integral over every symmetric annulus is zero. After scaling by $N^8$ the remainder is dominated by $C/\rho^3$ uniformly, using the improved phase estimates above. At other angles use (2) and the uniform regular-flat matrix bounds. Dominated convergence, $N^4a'_{\gamma S}(m_{0,N})\to h_*$ and (3) of the finite-part formula prove the displayed result. The ordered first toron correction to the additive bare mass therefore decays at least as $N^{-4}$.

## Exponentially convergent thermal determinant

The limiting weight above can be written without its four-dimensional regulator. Put $k_n=|2\pi n+\boldsymbol\alpha|$ for $n\in\mathbb Z^3$. Then
$$
 W_\infty(\theta)=\frac1{16\pi^2}
 \prod_{n\in\mathbb Z^3\setminus\{0\}}\tanh^4(\pi|n|)
 \prod_{n\in\mathbb Z^3}
 \left[\frac{1+2e^{-k_n}\cos\alpha_0+e^{-2k_n}}
 {1-2e^{-k_n}\cos\alpha_0+e^{-2k_n}}\right]^2.                  \tag{4}
$$
The logarithms of the two product tails are bounded by $C(1+R)^2 e^{-2\pi R}$ for $\max_i|n_i|>R$ and principal spatial $\boldsymbol\alpha$. The singular central factor and the zero of the determinant at the exceptional thermal angle are kept exactly.

For the finite products over time, factoring $2(\cosh E-\cos p_0)=e^E(1-e^{-E+ip_0})(1-e^{-E-ip_0})$ gives the charged numerator $u^N e^{NE_f}|1+e^{-NE_f+i\alpha_0}|^2$ and the gauge denominator $e^{NE_g}|1-e^{-NE_g+i\alpha_0}|^2$ at each spatial momentum. At the reference spatial zero the gauge product over its $N-1$ nonzero time frequencies is $N^2$, obtained by differentiating $x^N-1$ at $x=1$. This cancels the extracted factor $N^{-2}$ in the unsquared normalized gauge ratio. The reference thermal zero-spatial image factor tends to four. All the remaining image factors converge with summable exponential tails by the energy bounds, giving the factors in (4).

It remains to check the angular variation of the product of $u^N e^{N(E_f-E_g)}$. At bare zero the periodic spatial symbol $\log u$ is smooth. Near spatial zero the exact dispersions give $E_f-E_g=O(|q|^3)$ and derivatives of order $j$ bounded by $C_j|q|^{3-j}$. Indeed both arguments of the squared energy satisfy $\cosh E-1=|q|^2/2+O(|q|^4)$ with the corresponding smooth derivative bounds. Taking their positive square roots on dyadic annuli and applying the analytic series of $\operatorname{arcsinh}$ yields these bounds for the difference. A dyadic partition of the three-dimensional symbol then gives Fourier coefficients bounded by $C(1+|l|)^{-6}$: on radius $v$ integration by parts costs $C_Mv^6(1+v|l|)^{-M}$, summed for $M>6$. In $N$ times the unnormalized spatial sum its angular variation is therefore $O(N^4N^{-6})$. For $|m|\le M/N^4$ differentiate the symbol $\log u+E_f$ in $m$ off its isolated cusp. Its derivative is bounded uniformly: in $E_f=2\operatorname{arcsinh}(\sqrt{(m+w)^2+\sum_i\sin^2 q_i}/(2\sqrt u))$ the derivative of the square root is bounded by one. Away from spatial zero these derivatives are uniformly continuous for small $m$. The difference of their spatial *averages* on the untwisted and shifted grids consequently tends to zero uniformly; remove a ball of fixed small radius at cost bounded by its volume, and use ordinary Riemann convergence on its complement. Integrating in $m$ and multiplying by $N^4$ does not change this vanishing since $N^4|m|$ is bounded. This proves the asserted cancellation and (4). The [independent temporal product replay](verify_holonomy_mass_energy.py) compares these factorizations to the full four-frequency determinant on 48 finite grids.
