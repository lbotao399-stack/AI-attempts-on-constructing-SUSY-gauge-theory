# The full signed Ward projections at almost every macroscopic lattice time

Use the [original six-column theorem](critical_mass_true_unfiltered_ward_time.md) at $g^2=K/\log N$ on the compatible even refinements and $-b/\beta\le m\le0$, with fixed $0<b<b_{\rm pole}$. Write $D=c_1\tau_2-c_2\tau_1$ and $B=s_2\tau_1-s_1\tau_2$ for the original full-probe RC determinant and numerator at the same time and bare mass. For every closed interval $I\subset(0,1)$ of positive length and every $\epsilon>0$,

$$
 \sup_{-b/\beta\le m\le0}\frac1N\#\left\{t\in\mathbb Z:\;t/N\in I,\quad
         \min\big(|\tau_1(t;m)|,|D(t;m)|,|B(t;m)|\big)
                                      \le e^{-\epsilon N}\right\}\longrightarrow0 .       \tag{1}
$$

In particular each bare mass has a regular and nonzero fitted mass at all but $o(N)$ of those times, uniformly in the stated band. On these macroscopic intervals $N^{-1}\log|\mathfrak m_{N,t}|\to0$ in counting density, with zeros or undefined fits counted as exceptions. For every prescribed mass sequence there are integer times $t_N=N/3+o(N)$ at which all three absolute amplitudes have logarithm $o(N)$ and are smaller than every fixed inverse power of $N$. The fitted mass there is regular, nonzero, and has absolute logarithm $o(N)$.

**Analytic propagation from an integer set.** Let $F_N$ denote any of $\tau_1/g^2$, $D/g^4$, $B/g^4$. The [full spatial-profile thermal bound](critical_mass_full_current_spatial_profile.md), including the different finite half-slab placements, gives a common uniform upper $M$ for $|F_N(z)|$ on $d<\operatorname{Re} z<N-d$, $d$ a sufficiently large fixed integer. Each central difference uses the two shifted analytic functions. Products preserve the same uniform strip bound on increasing its constant. At each fixed integer $T>d$ these functions converge, uniformly in the stated mass, to their infinite-volume massless Wilson–Maxwell values. In common clover units, their respective large-$T$ limits after multiplying by $T^5,T^9,T^{13}$ are $-3/(4\pi^2)$, $9/(32\pi^4)$, and $189/(64\pi^4)$, by the six-column theorem. All three are nonzero.

Suppose along a subsequence at least $\delta N$ different lattice times in $NI$ have $|F_N(t)|\le e^{-\epsilon N}$. Map the strip to the unit disk by

$$
 w(z)=\tan\left[\frac\pi2\left(\frac{z-d}{N-2d}-\frac12\right)\right].             \tag{2}
$$

Its real images of these times lie in a fixed compact subinterval of $(-1,1)$ and consecutive selected images are at least $c/N$ apart. Choose $n=\lfloor\eta N\rfloor$ distinct images $w_1<\cdots<w_n$ with $0<\eta<\delta$. Let $p$ be the Lagrange interpolation polynomial of the values of $F_N$ there, in the disk coordinate. On the unit disk the modulus of each numerator factor is at most two. For the term indexed by $j$ the product of its denominator moduli is at least $(c/N)^{n-1}(j-1)!(n-j)!$. Summing the binomial coefficients gives, with a fixed constant,

$$
           \sup_{|w|<1}|p(w)|\le e^{-\epsilon N}(C N/n)^{n}
                                  \le e^{-\epsilon N/2} .              \tag{3}
$$

Take $\eta$ sufficiently small for the last inequality, since $\eta\log(C/\eta)\to0$. Divide $F_N-p$ by the product of the $n$ disk factors $(w-w_j)/(1-w_jw)$. The quotient is holomorphic and bounded by $M+1$: each factor has modulus one on the unit circle, and the bound follows by the maximum principle on concentric disks tending to it. For a fixed integer $T>d$, $1+w(T)$ is bounded above and below by fixed positive multiples of $(T-d)/N$ eventually. Uniformly for all nodes in their compact interval,

$$
 \left|\frac{w(T)-w_j}{1-w_jw(T)}\right|
                  \le\exp[-c_I(T-d)/N] .                             \tag{4}
$$

Indeed eventually $w(T)<w_j$ and one minus this positive modulus equals $(1-w_j)(1+w(T))/(1-w_jw(T))$. Consequently every fixed $T>d$ obeys

$$
       \limsup_N |F_N(T)|\le(M+1)e^{-c_I\eta(T-d)} .                 \tag{5}
$$

This contradicts the nonzero algebraic large-$T$ limit. Applying this argument to an arbitrary allegedly exceptional mass sequence proves uniformity of each separate counting bound. Their union has the same vanishing density. The common bare powers of $g$ have logarithm $o(N)$, giving (1) after an arbitrarily small reduction in $\epsilon$.

For the RC quotient apply (1) to $B,D$ and use their uniform strip upper. For the specified fraction choose successive intervals of radius $1/k$ about $1/3$ and thresholds $\epsilon=1/k$; each eventually contains a nonexceptional integer, uniformly in the choice of mass. A slow diagonal gives the stated $t_N$. The [strict-pole separated odd upper](critical_mass_subpole_separated_sources.md) applies uniformly throughout any compact interior time-fraction interval to every original source and both central-difference neighbors. All three bare amplitudes consequently decay faster than every inverse power there. The analytic argument does not force the prescribed single value $t=N/3$ to lie outside the exceptional set.
