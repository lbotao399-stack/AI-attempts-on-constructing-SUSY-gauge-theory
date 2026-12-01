# A local flux criterion for two original thermal currents

Independent review by OpenAI Codex. Use the positive original physical Wilson transfer $T$, the unmodified signed thermal partition $Z_m$ and $\rho=T^N/Z_m$. Let $P_l$ project one specified spatial bond onto the representation of spin $l/2$. The projectors preserve the physical gauge constraint. In the hard-cutoff decomposition of the [original current](README.md), put $L=\lfloor A\beta\rfloor$ and let $w$ be the positive spectral multiplier with eigenvalues $w(l)=l\mathbf1_{l>L}$. Here $\beta=4/g^2$ and $A$ is the fixed large cutoff constant. On that bond the canonical high-flux part is, up to its fixed spin coefficient and sign,

$$
Y=\beta^{-1/2}w^{1/2}Cw^{1/2}.
$$

Indeed the contracted gauge derivative divided by $l$ has uniformly bounded operator norm on each nonzero representation, and the three bounded canonical gluino rows commute with its label. Their contraction with the charge-frame generators is gauge invariant. Thus $C$ is a bounded physical operator commuting with every $P_l$. The incoming and outgoing bonds are treated separately before summing. The commutator, magnetic and retained kinetic terms already have bounded canonical squared thermal norms.

## Exact midpoint scalar

The Schatten inequality with exponents $4,\infty,4$ gives

$$
\|\rho^{1/4}Y\rho^{1/4}\|_2^2
\le\frac{\|C\|^2}{\beta}\|\rho^{1/4}w^{1/2}\|_4^4
=\frac{\|C\|^2}{\beta}
  \operatorname{Tr}(\sqrt\rho\,w\sqrt\rho\,w).
$$

The last scalar is the expectation of $w(l)w(k)$ for a genuine probability on two labels:

$$
p(l,k)=\|P_l\sqrt\rho\,P_k\|_2^2,\qquad
p(k,l)=p(l,k),\qquad
\sum_{k\ \mathrm{representations}}p(l,k)=Q(l)=\operatorname{Tr}(\rho P_l).
$$

The other marginal is also $Q$. For even $N$ these are the two projectors separated by $N/2$ actual transfer steps. For odd $N$ the midpoint uses the spectral half-step. This error bound is sharp over bounded $C$ preserving the labels: $C=I$ gives equality. Adding an independent spectator with density matrix $\sigma$ replaces $\sqrt\rho$ by $\sqrt\rho\otimes\sqrt\sigma$, leaving $p(l,k)$ unchanged since $\operatorname{Tr}\sigma=1$.

Equation (3) of the original current calculation gives $\mathbb E_Q[l\log(1+l/\beta)]\le C_0$, so $\mathbb E_Q w\le C_A$. In particular the independent contribution $(\mathbb E_Qw)^2/\beta$ tends to zero in the weak-coupling limit. The connected contribution is nonnegative and is exactly $\|\rho^{1/4}(w-\mathbb E_Qw)\rho^{1/4}\|_2^2/\beta$. Neither the marginal estimate nor its relative entropy bound controls persistence of the large label between the two times.

## Fractions of the thermal period

For $0<u\le1$ put

$$
M(u)=\|\rho^{u/2}w^u\|_{2/u}^{2/u}.
$$

Thus $M(1/2)$ is the displayed two-time scalar and $M(1)=\operatorname{Tr}(\rho w^2)$. All $M(u)$ are invariant under independent spectator states: the extra Schatten factor to its power $2/u$ is $\operatorname{Tr}\sigma$. Factorizing $Y=\beta^{-1/2}w^s Cw^{1-s}$ for $0<s<1$ gives

$$
\|\rho^{s/2}Y\rho^{(1-s)/2}\|_2^2
\le\frac{\|C\|^2}{\beta}M(s)^s M(1-s)^{1-s}.
$$

The function $u\log M(u)$ is convex. For $0\le a<v<b\le1$, apply Schatten interpolation to the analytic family $\rho^{(a+(b-a)z)/2}w^{a+(b-a)z}$ on $0\le\operatorname{Re}z\le1$. The boundary norms have exponents $2/a$ and $2/b$; the imaginary powers multiply on the outside and preserve or decrease those norms. At $a=0$ use the operator norm and the support projection of $w$. This also gives $M(v)\le M(b)$. For an unbounded flux use increasing bounded spectral truncations. The positive operators $\rho^{u/2}w^{2u}\rho^{u/2}$ then increase as forms and their $1/u$ trace powers converge by spectral monotonicity and lower semicontinuity. The finite one-time second moment at every finite lattice bounds all intermediate quantities by the interpolation just proved.

Thus $M(1-\eta)\le C\beta$ for some fixed $0<\eta\le1/2$ controls the two unmodified canonical currents for every actual relative fraction $s\in[\eta,1-\eta]$ by the energy-basis Hilbert–Schmidt Cauchy–Schwarz inequality. Every pair of component times, including adjoint coherent boundary terms and the central magnetic terms, is taken at its actual integer or half-integer offset. It suffices for all such offsets to lie in the interval. If $M(1-\eta)=o(\beta)$, the high-flux contribution to the two-current comparison with the cutoff pair vanishes on this interval.

From the midpoint alone, convexity between $1/2$ and $1$ and monotonicity below $1/2$ give

$$
M(s)^s M(1-s)^{1-s}
\le M(1/2)^{1-2|s-1/2|}M(1)^{2|s-1/2|}.
$$

On the logarithmic running trajectory the [unconditional endpoint second moment](README.md#2-a-sharper-physical-electric-moment) is bounded by a fixed polynomial in $N$. Thus $M(1/2)\le C\beta$ suffices uniformly when $|s-1/2|\le c/\log N$, for fixed $c$ and all sufficiently large $N$. If the midpoint estimate is $o(\beta)$, the high-flux terms vanish throughout that same window. Any fixed number of transfer-step offsets fits in the window, as does a center separation within $cN/\log N$ of half the period after allowing for the bounded source offsets. A fixed noncentral fraction requires more than this implication.

## Stress test of the available marginal information

The following finite-state example tests the implication only. Take $\beta=\log N$, a single exceptional label $\ell=N$, $h=\log(1+\ell/\beta)$, $r=\beta h/\ell$, $t=r^2$ and $q=1/(\beta h^2)$. Take a low unit vector $u$ supported at labels $l\le L$ and an orthogonal unit vector $v$ of label $\ell$. Give density eigenvalues $q(1-t),qt$ to the orthonormal vectors $\sqrt{1-r}\,u+\sqrt r\,v$ and $-\sqrt r\,u+\sqrt{1-r}\,v$. Place the remaining density weight $1-q$ on a second low vector in an orthogonal copy. Then $w=\ell |v\rangle\langle v|$ on this support. The mass at the exceptional label is $q[(1-t)r+t(1-r)]\le2qr=2/(\ell h)$ for large $N$, so its contribution to the one-time log moment is bounded. Choose the label probabilities of both low vectors to be the Wilson reference $p_\beta(l)$ conditioned on $l\le L$. The resulting full marginal also has uniformly bounded relative entropy to $p_\beta$: the reference probability of the retained event tends to one, and the first Bessel-series term gives $-\log p_\beta(\ell)\le C[\beta+\ell\log(1+\ell/\beta)]$ at this exceptional $\ell$. The known reference exponential moment bounds the retained log moment.

For $0<s<1$ the exact scalar correlation of $w/\sqrt\beta$ with itself is

$$
\frac{q\ell^2}{\beta}
\big[r(1-t)^s+(1-r)t^s\big]
\big[r(1-t)^{1-s}+(1-r)t^{1-s}\big].
$$

At $s=1/2$ this is bounded by $4q\ell^2r^2/\beta=4$. At $s=1/2+\delta$ with $0<\delta<1/2$, taking the larger eigenvalue in the first bracket and the smaller eigenvalue in the second gives a lower bound

$$
\frac{q\ell^2}{4\beta}\,r\,t^{1/2-\delta}
=\tfrac14\exp\!\big[2\delta\log(1/r)\big].
$$

Since $\log(1/r)/\log N\to1$, this diverges along every sequence with $\delta\log N\to\infty$. Interchanging the brackets gives the other side of the midpoint. Thus the window width from the midpoint and polynomial endpoint data is sharp over these states. Zero eigenvalues outside the three displayed eigenvectors may be replaced by arbitrarily small positive weights on each finite space, keeping these conclusions by continuity. A density diagonal in label space with the same marginal instead yields $M(1/2)=M(1)$ and an unbounded midpoint scalar divided by $\beta$. These examples respect the one-time logarithmic moment and entropy controls and distinguish the two-time input. They make no claim about the value of the joint scalar under the actual interacting Wilson transfer.
