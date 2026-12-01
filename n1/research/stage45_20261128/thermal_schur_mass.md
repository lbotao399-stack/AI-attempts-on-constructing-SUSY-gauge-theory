# Concentration of the thermal Wilson Schur mass coefficient

This supplements the signed-source problem in [C14][c14] and the [45-point program][stage]. It is a result for the transverse Gaussian reference at trivial link background. The link operator is the usual Wilson–Dirac operator coupled to SU(2) in the adjoint representation. The coefficient calculation keeps its complete spin and color spaces and the antiperiodic time seam.

## Claim

Let $V=N^4$, fix $0<\epsilon<1/2$, and put $\rho_N=N^{-1/2-\epsilon}$. Let $P$ retain all thermal free Fourier modes $p$ with $|p|\le\rho_N$, and $Q=I-P$. In particular the two lowest temporal momenta $(0,0,0,\pm\pi/N)$ belong to $P$ for large $N$. Set
$$
 D(g)=D_W(-\alpha g^2;\exp(g\,\operatorname{ad} A)),\qquad
 S(g)=P D(g)P-P D(g)Q[Q D(g)Q]^{-1}Q D(g)P .
$$
Here $A$ is a mean-zero real Gaussian link field. In the midpoint Fourier coordinates at nonzero periodic momentum $q$, each of its three colors has covariance $\hat q^{-2}\Pi(q)$, with $\hat q_\mu=2\sin(q_\mu/2)$ and $\Pi(q)=I-\hat q\hat q^T/\hat q^2$. Different colors are independent. No gauge zero modes are included. For fixed $N,A$, the inverse and Taylor series exist near $g=0$; write $K_N$ for the Hermitian part of the coefficient of $g^2$ in $S(g)+\alpha g^2 P$.

Let
$$
 \alpha_* = 2G_0+4 I_W,\quad
 G_0=\int_{\mathbb T^4}\frac{d^4q}{(2\pi)^4\hat q^2},\quad
 I_W=\int_{\mathbb T^4}\frac{d^4q}{(2\pi)^4(W(q)^2+\sum_\mu\sin^2 q_\mu)},\quad
 W(q)=\sum_\mu(1-\cos q_\mu).
$$
Then $\|\mathbb E K_N-\alpha_*P\|\to0$. If $d_N=\operatorname{rank}P$, for constants $C,c>0$ and each $\eta>0$,
$$
 \Pr\{\|K_N-\mathbb E K_N\|>\eta\}
 \le C d_N^2
 \exp\left[-c\min\left(\frac{\eta^2 N^4}{d_N^2(1+\log N)},
                         \frac{\eta N^2}{d_N}\right)\right].
 \tag{1}
$$
In particular $K_N-\alpha_*P\to0$ in operator norm in probability. The numerical value of $\alpha_*$ is about $0.6514$, consistent with the magnitude of the thin-link Wilson one-loop coefficient in [Costa et al., Eq. (55) and Table 2][mass]. The replay below certifies $0.640<\alpha_*<0.665$ with rational enclosures. The scalar Wilson tadpole alone tends to $3G_0$, about $0.4648$. The positive difference of about $0.1866$ comes from high/low kinetic mixing.

On a sequence $g^2=K/\log N$ for $K>0$, the Hermitian part of the *degree-two Taylor polynomial* of $S(g)$ divided by $g^2$ tends in probability to $(\alpha_*-\alpha)P$ in operator norm. Extending the sequence statement to the original compact theory requires a joint bound for the Taylor remainder, the high-block inverse at finite $g$, and the gauge law.

## Wilson and thermal Fourier calculations

Write $D(g)=D_0+gD_1+g^2(D_2-\alpha I)+O_{N,A}(g^3)$. At a thermal momentum $p$, $D_0=W(p)+i\sum_\mu\gamma_\mu\sin p_\mu$ with Hermitian Euclidean Clifford matrices. Denote $G_Q=(Q D_0Q)^{-1}$ on $Q$. At fixed $N$ the free inverse exists, since the thermal momenta have no origin. Since $P,Q$ commute with $D_0$,
$$
 K_N=\operatorname{Re}(P D_2P-PD_1 QG_QQD_1P).
 \tag{2}
$$
Here $\operatorname{Re} X=(X+X^*)/2$. Decompose $D_1=W_1+A_1$ into its Hermitian and skew-Hermitian parts and put $B_w=P W_1Q$, $B_a=P A_1Q$. With $G_H=\operatorname{Re}G_Q$ and $G_A=(G_Q-G_Q^*)/2$, the negative product in (2) has Hermitian part
$$
 B_aG_HB_a^*-B_wG_HB_w^*+B_wG_AB_a^*-B_aG_AB_w^* .
 \tag{3}
$$
The gain $B_aG_HB_a^*$ is nonnegative. If $u_\mu=1-\cos p_\mu$, then $W(p)^2+\sum \sin^2 p_\mu=2W(p)+2\sum_{\mu<\nu}u_\mu u_\nu$. Thus $0<G_H\le I/2$ and at a momentum $r\in Q$, $\|G_A(r)\|\le C/|r|\le C/\rho_N$, using the centered torus representative.

Write $L_b$ for cross product by the $b$th unit color vector. Thus $\sum_b L_b^2=-2 I_3$. With an incoming momentum $p$, gauge momentum $q$ and outgoing momentum $r=p+q$ modulo $2\pi$, the vertex is
$$
 (D_1)_{r,p}=V^{-1/2}\sum_{\mu,b}L_b A_\mu^b(q)
  \left[-i\sin(p_\mu+q_\mu/2)+\gamma_\mu\cos(p_\mu+q_\mu/2)\right].
 \tag{4}
$$
The signs follow from the forward hop $-(I-\gamma_\mu)T_\mu/2$ and backward hop $-(I+\gamma_\mu)T_\mu^*/2$, where $T_\mu$ is the adjoint forward transport with the thermal seam. Both incoming and outgoing momenta are thermal, so $q$ is periodic. Use an unwrapped representative for $p+q$ in this expression. A $2\pi$ change of the gauge momentum representative changes the midpoint component sign and its half-angle vertex sign together. Formula (4) is consequently well defined, including the even-$N$ Nyquist modes. Reversal of the vertex sends the Fourier gauge coefficient to its conjugate at $-q$ and preserves $p+q/2$ as an unwrapped angle. Since $L_b^*=-L_b$, the sine term belongs to $W_1$ and the cosine term to $A_1$.

At the incoming low leg, for each color,
$$
 \sum_\mu\sin(p_\mu+q_\mu/2) A_\mu(q)
 =\sum_\mu[\sin(p_\mu+q_\mu/2)-\sin(q_\mu/2)] A_\mu(q).
 \tag{5}
$$
The equality uses $\hat q\cdot A(q)=0$. The effective scalar Wilson vertex is therefore bounded by a constant times $\rho_N$ in its dependence on $A(q)$. Adjointness gives the same bound at the outgoing low leg. Equations (3) and (5) neutralize the inverse factor $\rho_N^{-1}$ in every mixed term. Thus all entries of the Hermitian second-order coefficient are finite sums, with a fixed number of color, polarization and spin indices, of quadratic Fourier sums with coefficients uniformly bounded in $N,p,p'$.

The mean is diagonal in thermal Fourier momentum by translation invariance. One can also see this by contracting gauge momenta, whose quadratic terms have total gauge momentum $p'-p$. For a diagonal entry the two-hop contribution has color factor $-\sum_b L_b^2=2I_3$. The mean is scalar on spin as well. To make this explicit set $r=p+q$, $c_\mu=\cos(p_\mu+q_\mu/2)$, $s_\mu=\sin(p_\mu+q_\mu/2)$, $a=W(r)/(W(r)^2+\sum\sin^2r_\mu)$ and $b_\mu=\sin r_\mu/(W(r)^2+\sum\sin^2r_\mu)$. The Hermitian part of the color-contracted product has scalar multiplier
$$
 a\left(\sum_\mu c_\mu^2\Pi_{\mu\mu}(q)-s^T\Pi(q)s\right)
      -2\sum_\mu b_\mu c_\mu(\Pi(q)s)_\mu .
 \tag{6}
$$
Indeed write the one-spin vertex as $c_\mu\gamma_\mu-is_\mu I$ and the inverse as $aI-i\sum_\mu b_\mu\gamma_\mu$. Symmetry of $\Pi$ and the Clifford anticommutator reduce identical parity products to the first two terms. The two mixed products with the skew inverse sum to the last term, again by the Clifford anticommutator. The Wick factor in the mean is $2/(V\hat q^2)$, restricted to $r\in Q$ and $q\ne0$. The diagonal tadpole comes from the second coefficient $L_{A_\mu(x)}^2/2$ of the adjoint transport and is
$$
 \frac{1}{V}\sum_{q\ne0}\sum_\mu\frac{\cos(p_\mu)\Pi_{\mu\mu}(q)}{\hat q^2}.
 \tag{7}
$$
In particular at the two lowest thermal momenta these formulas use $p_4=+\pi/N$ or $-\pi/N$ and exclude the whole retained thermal band from $r$. Neither external momentum has been replaced by a zero thermal mode.

On $|q|\ge\delta>0$ the multipliers converge uniformly for $p\in P$ to their $p=0$ expressions. For $|q|<\delta$, (3)–(5) give a uniform bound by $C/(V\hat q^2)$ on the summands. Their sum is at most $C\delta^2$ by integer-shell counting. This proves uniform convergence of the means by a Riemann sum, first at fixed $\delta$ and then $\delta\downarrow0$. At $p=0$ the tadpole gives $3G_0$, while $\Pi s=0$ makes the remaining multiplier the positive kinetic contribution. Put $x_\mu=\sin^2(q_\mu/2)$, $X=\sum x_\mu$ and $z=(X^2-\sum x_\mu^2)/X$. Its integral is
$$
 2\int\frac{W\,\sum_\mu \cos^2(q_\mu/2)\Pi_{\mu\mu}}{\hat q^2(W^2+\sum \sin^2q_\mu)}
 =\int\frac{3-z}{4X(1+z)}=4I_W-G_0 .
$$
The integrals use normalized Fourier measure. Here $\hat q^2=4X$, $W=2X$, and $W^2+\sum\sin^2q_\mu=4X(1+z)$. The integrand is positive except on a null set and the total is $\alpha_*$.

## Fluctuation bound

Whiten the periodic transverse Gaussian using $A(q)=\Pi(q)\xi(q)/|\hat q|$ for $q\ne0$, where $\xi$ is the unitary midpoint Fourier transform of a real standard Gaussian vector. Real and imaginary components of each matrix entry in (2) are real quadratic forms in that vector. Indeed each entry before whitening is a sum of terms
$$
 \frac1V\sum_q \overline{A_\mu^b(q)}\,F(q,p,p')\,A_\nu^{b'}(q+d),\qquad d=p'-p ,
$$
up to reversing $d$, with uniformly bounded $F$. The omitted zero momenta and the cut $Q$ simply multiply the coefficient by indicators. Signs from momentum wrapping have modulus one. The quadratic coefficient matrix on the full complex Fourier coordinates is a finite sum of weighted shifts. Its operator norm is at most $C/(V\min_{q\ne0}\hat q^2)\le C/N^2$. Its squared Hilbert-Schmidt norm is at most
$$
 \frac{C}{V^2}\sum_{q\ne0,q+d\ne0}\frac1{\hat q^2\widehat{q+d}^{\,2}}
 \le \frac{C}{V^2}\sum_{q\ne0}\frac1{(\hat q^2)^2}
 \le \frac{C(1+\log N)}{N^4}.
$$
The middle step is Cauchy–Schwarz. The final bound counts four-dimensional integer shells with $\hat q^2\ge16|j|^2/N^2$ in centered coordinates. Pullback by the unitary midpoint transform, extraction of real and imaginary parts on the real subspace, and symmetrization preserve these bounds up to absolute factors.

For a real symmetric coefficient matrix $F$ and standard real Gaussian $\xi$, orthogonal diagonalization gives
$$
 \log \mathbb E e^{s(\xi^TF\xi-\operatorname{tr}F)}
 =\sum_j[-s\lambda_j-\tfrac12\log(1-2s\lambda_j)]
 \le C s^2\|F\|_{\rm HS}^2,\qquad |s|\|F\|\le1/4 .
$$
Optimization of the resulting Markov bound gives the two tail scales in (1) for each entry with threshold $\eta/d_N$. Use the union bound and $\|M\|\le d_N\max_{ij}|M_{ij}|$. Since $d_N\le C(1+N\rho_N)^4\le C_\epsilon N^{2-4\epsilon}$ for large $N$, (1) tends to zero at fixed $\eta$.

Finally the free Hermitian part on $P$ is bounded by $C\rho_N^2$. Differentiating the covariant Wilson form $\sum_\mu (T_\mu-I)^*(T_\mu-I)/2$ gives $\|PW_1P\|\le C\rho_N\max_{\mu,x}|A_\mu(x)|$. The local Gaussian variances are uniformly bounded by $V^{-1}\sum_{q\ne0}1/\hat q^2$. A union bound gives $\max_{\mu,x}|A_\mu(x)|=O_{\mathbb P}(\sqrt{\log N})$. At the stated logarithmic coupling, both free and first-order terms divided by $g^2$ therefore vanish in probability. This proves the degree-two polynomial conclusion.

## Reproducible enclosures

The origin is an integrable singularity in both continuum integrals. For $G_0$, write $\phi(q)=\frac14\sum_\mu\cos q_\mu$ and $\hat q^2=8(1-\phi)$. Pair the two values related by the $\pi$ translation in every direction and expand the nonnegative even powers. This yields $G_0=\frac18\sum_{k\ge0}q_{2k}$, where $q_{2k}$ is the $2k$-step return probability of the nearest-neighbor walk in four dimensions. The exact count is
$$
 q_{2k}=\binom{2k}{k}s_4(k)8^{-2k},\qquad
 s_1(k)=1,\qquad s_d(k)=\sum_{j=0}^k\binom{k}{j}^2s_{d-1}(k-j).
$$
It follows by allocating $k$ pairs of positive and negative steps among the four axes. For $k\ge1$, $\phi^{2k}\le e^{-2k(1-|\phi|)}$. On the positive region use $1-\phi\ge |q|^2/(2\pi^2)$ in centered coordinates and on the negative region use the translated positive bound. Integrating the resulting Gaussian gives $q_{2k}\le\pi^2/(8k^2)$. Consequently the tail of $G_0$ past $k=512$ is bounded by $(22/7)^2/(64\cdot512)$.

For $I_W$ restrict by evenness to $[0,\pi]^4$ with measure $d^4q/\pi^4$. Its denominator is $4(\sum x_\mu+2\sum_{\mu<\nu}x_\mu x_\nu)$ and is increasing in each coordinate $q_\mu$, since $x_\mu=\sin^2(q_\mu/2)$. On a regular grid with $M$ cells per side the inverse denominator at upper corners gives a lower sum, and lower corners give an upper sum except at the origin. Use $x_\mu\ge q_\mu^2/\pi^2$ and enclose the origin cell in the positive orthant of the ball of radius $2\pi/M$. Its contribution to the integral is at most $\pi^2/(16M^2)$. The replay uses $M=96$. It encloses every squared sine in a rational interval by the alternating arctangent and cosine series, then takes reciprocal corners with directed integer rounding. The computed intervals, displayed to nine decimals, are
$$
 G_0\in(0.154883989,0.155185428),\qquad
 I_W\in(0.082658065,0.088415644),\qquad
 \alpha_*\in(0.640400240,0.664033434).
$$
The rational intervals in the code are the bounds before decimal display. The kinetic gain $4I_W-G_0$ lies between $0.175$ and $0.200$. The midpoint sum below is a numerical approximation, separate from the rational certification.

Run `OPENBLAS_NUM_THREADS=1 python3 -I -B verify_thermal_schur_mass.py` with NumPy and SciPy. The finite test keeps both lowest thermal momenta and all twelve spin and color components at each momentum. It compares the quadratic coefficient with exact direct Schur solves at three positive and negative coupling pairs on a noncommuting $3^4$ background. The coefficient has nonzero coupling between the two temporal momenta and nontrivial spin-color entries inside each momentum block for the sampled field. The agreement tests the implementation of the matrix identity and momentum conventions.

## Relation to signed sources and remaining estimate

The companion [compact Schur criterion](signed_schur.md) shows how the same sign of kinetic mixing enters a gauge-covariant split on every compact background. It also keeps the original canonical Wick shears. In contrast, the Fourier split here is only a gauge-fixed Gaussian reference. The coefficient result gives neither a uniform estimate for $Q D(g)Q$ nor a Taylor remainder bound at $g^2=K/\log N$. An interacting result requires control of the original compact-law probabilities, either through those estimates or a nonperturbative replacement, together with physical source scale and Ward mass matching. C14 remains partial.

[c14]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/14
[stage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72
[mass]: https://arxiv.org/html/2601.11345v1
