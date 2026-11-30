# Spin-resolved transfer weights and a four-time clover comparison

Issue 149, original Wilson–Majorana Ward rows. OpenAI Codex for Li Botao. Fix the positive endpoint $m=1/2592$, $M=\log(1+m)$, $h=\sinh M$, and $L=\lfloor\beta^{1/2048}\rfloor$ at $\beta=4\log N/K$, $K>0$. Order the two original planes as $(B,E)$ for plus temporal spin and $(E,B)$ for minus, writing $G_{11},G_{22}$ for the dominant and smaller integrated squared norms. The [unrestricted comparison (6)](positive_endpoint_quantitative_window.md#the-physical-inverse-with-its-time-decay-factor-retained) retains its error after every fixed time translation at $u\le L$.

## Physical spectral measures on the shrinking rest band

At separation $u$ let $dG_\sigma(u;E)$ denote the positive $2\times2$ thermal transfer measure whose integral is $G_\sigma(u)$. An additional unit of separation multiplies each transition by $e^{-E}$, with both orientations kept. Rescale energy to $s=u(E-M)$, multiply the second row and column by $u$, and divide the whole measure by $G_{11}(u)$. For every $u\to\infty$, $u\le L$, these matrix measures converge weakly, and with every fixed polynomial moment, to
$$
 \frac{s^3e^{-s}}{6}
 \begin{pmatrix}1&s/(2h)\\s/(2h)&s^2/(4h^2)\end{pmatrix}
 \mathbf1_{s\ge0}\,ds .                                                \tag{1}
$$
Indeed for fixed $a>-1$ and $j=\lfloor au\rfloor$ the Laplace moment with weight $\exp[-(j/u)s]$ is obtained from $G_\sigma(u+j)$ by multiplication by $e^{Mj}$ and the stated row, column and normalization factors. The uniform comparison applies through every fixed multiple of $L$, as in the rectangular proof of the [ground-gap upper rate](positive_endpoint_quantitative_window.md#upper-rate-for-the-true-evenodd-ground-energy-difference). Its three free weights have radial densities proportional to $r^3,r^4/(2h),r^5/(4h^2)$ near zero and $E-M=r+O_m(r^2)$, where $r$ is the photon spatial momentum radius. Thus these Laplace moments converge to those of (1). The same estimates for two slightly larger opposite tilts bound both exponential tails of the measures, using their positive diagonals and Cauchy–Schwarz for mixed entries. They allow $j/u$ to be replaced by $a$ in the limit and imply convergence of all polynomial moments. Equality of Laplace transforms on a real neighborhood of zero determines each quadratic-form limit. In particular the limit applies to each bounded energy interval in the scaled coordinate, since its endpoints carry zero mass.

## Cubic filter in one physical time step

For a transfer energy $E$ write $y=1-e^{-(E-M)}$. Put
$$
 \kappa=\frac{(1+m)^2+2(1+m)-1}{4(1+m)^2h},\qquad
 d_m=\frac{1/2+\kappa/(1+m)}{2h}.
$$
Use the real polynomial
$$
 Q_\sigma(y)=\frac{y+(1/2-\kappa)y^2+k_\sigma y^3}{2h},\qquad
 k_+=\tfrac12-d_m-\kappa+2\kappa^2,\quad
 k_-=\tfrac1{10}-d_m-\kappa+2\kappa^2 .
$$
Define $R_\sigma(u)$ as the squared spectral norm of the second plane minus $Q_\sigma(y)$ times the first:
$$
 R_\sigma(u)=\int
   (-Q_\sigma(y),1)\,dG_\sigma(u;E)\,(-Q_\sigma(y),1)^{T}.
$$
The polynomial is a combination of four time translates of the first plane, since $1-y=e^M e^{-E}$. The integral uses only entries at $u,u+1,\ldots,u+6$. It is nonnegative throughout the disjoint transfer range. In the unrestricted interacting positive-endpoint measure one has
$$
 \lim_{u\to\infty,\ u\le L}
 \frac{u^6R_+(u)}{G_{+,11}(u)}=\frac{18}{h^2},\qquad
 \lim_{u\to\infty,\ u\le L}
 \frac{u^6R_-(u)}{G_{-,11}(u)}=\frac{234}{5h^2}.                      \tag{2}
$$
With any other fixed cubic coefficient $k_\sigma+z$ and the same linear and quadratic terms, the corresponding limit increases by $9!z^2/(24h^2)$. Both values in (2) are strictly positive.

To compute the free weights take $n_i=k_i/r$ at spatial momentum $k$, set $s_4=\sum_{i\;{\rm spatial\ axes}}n_i^4$, $d_i=\sin k_i$ and $v'_i=\cos(k_i/2)v_i$ for a real unit lattice transverse polarization $v$. Let $e=\sinh E_{\rm g}$ and $H=\sinh E_{\rm f}$ be the photon and gluino pole factors, and $w=1+m+\sum_i(1-\cos k_i)-\cosh E_{\rm f}$. Use the [exact plane weights](subpole_microscopic_residue.md#the-sign-at-every-fixed-disjoint-gap) with $H^2-w^2=|d|^2$. Their mixed coefficient divided by the dominant square at that momentum is exactly
$$
 \frac{e}{H+w}\quad(\sigma=+),\qquad
 \frac{|d|^2-(d\cdot v')^2/|v'|^2}{(H+w)e}\quad(\sigma=-).
$$
The determinant of the two weights is $e^2|d\times v'|^2(d\cdot v')^2/H^2$ in either spin. Dividing the residual by the dominant square at a fixed momentum gives the sum of the squared difference between the displayed ratio and $Q_\sigma$ and the determinant divided by the dominant square squared.

The pole dispersions give uniformly in direction
$$
 \begin{aligned}
 e&=r+(1/8-s_4/24)r^3+O(r^5),&
 E_{\rm g}&=r-(1+s_4)r^3/24+O(r^5),\\
 E_{\rm f}&=M+\kappa r^2+O_m(r^4),&
 H+w&=2h[1+d_m r^2+O_m(r^4)],\\
 |d|^2&=r^2-(s_4/3)r^4+O(r^6),&
 d\cdot v'&=-\tfrac14 r^3\sum_{i\;{\rm spatial\ axes}}n_i^3v_i+O(r^5).
 \end{aligned}
$$
The first two follow from $\cosh E_{\rm g}=1+\sum_i(1-\cos k_i)$; the massive fermion pole has $2a\cosh E_{\rm f}=1+a^2+|d|^2$, $a=1+m+\sum_i(1-\cos k_i)$. The last identity uses $\sum_i2\sin(k_i/2)v_i=0$. It follows that after multiplying the mixed-to-dominant ratio minus $Q_\sigma(y)$ by $2h/r^3$, its limit is zero in plus spin and $-(s_4-3/5)/4$ in minus spin. Indeed the cubic coefficient of $y+(1/2-\kappa)y^2$ as a series in $r$ is $-3/8-s_4/24+\kappa-2\kappa^2$. The two choices of $k_\sigma$ subtract the complete angular mean.

In both projections the dominant square is $2r^2[1+O_m(r^2)]$ in these pole units. Dividing the normalized determinant term by $r^6$ gives $(\sum_i n_i^3v_i)^2/(64h^2)$ in the limit. The polarizations sum to the transverse plane projector. Their normalized angular mean of the square in its numerator is $2/105$, while the spherical variance of $s_4$ is $16/525$, by the [sphere moments](subpole_microscopic_residue.md#the-plane-combination-orthogonal-to-the-full-clover). The scaled sixth radial moment of $r^3e^{-ur}$ is $9!/3!$. Thus the two constants, after multiplying by $h^2$, are
$$
 \frac{9!}{3!}\frac{2/105}{64}=18,\qquad
 \frac{9!}{3!}\frac{2/105+16/525}{64}=\frac{234}{5}.
$$
The radial dominated-convergence argument uses $E-M\ge r/2$ near zero and a strictly positive energy excess off every fixed neighborhood of zero. Changing the cubic coefficient leaves the zero-mean rank-one error in (2) shifted by $-z$, proving the claimed excess. Each fixed-time polynomial entry on the physical measure, after division by $g^2e^{-Mu}$, differs from its free value by at most $C_m\beta^{-12/2048}$ through all six neighbors. Multiplication by $u^{10}$ still takes this error to zero. The leading diagonal is a positive constant times $g^2e^{-Mu}u^{-4}$ in this limit. This transfers (2) with its original normalizations.

In the basis consisting of the first plane and $u^3$ times this residual amplitude, the normalized limiting spectral density from (1) becomes
$$
 \frac{s^3e^{-s}}{6}
 \begin{pmatrix}1&0\\0&c_\sigma s^6/(60480h^2)\end{pmatrix}
 \mathbf1_{s\ge0}\,ds,\qquad c_+=18,\quad c_-=234/5 .
$$
The angular mean of the leading mixed error vanishes at every scaled radius by the choice of $k_\sigma$; its component orthogonal to the dominant amplitude contributes only to the second diagonal. The sixth radial moment is $60480$. At each fixed Laplace tilt in the proof of (1), $Q_\sigma$ is the same fixed polynomial in energy, and the translated-moment comparison still costs only $O_m(u^{10}\beta^{-12/2048})$ after dividing by the dominant norm. This proves the density statement and gives the two one-step physical losses at the end of the mesoscopic window:
$$
 L\left(1-e^M\frac{G_{\sigma,11}(L+1)}{G_{\sigma,11}(L)}\right)\to4,
 \qquad
 L\left(1-e^M\frac{R_\sigma(L+1)}{R_\sigma(L)}\right)\to10 .        \tag{3}
$$
For the second loss the exact extra multiplier $1-e^{-(E-M)}$ in the free integral raises the radial degree by one. The actual absolute error multiplied by $L^{11}$ still vanishes, which justifies the loss after subtraction.

## The remaining comparison at the prescribed gap

For $t=N/3$, on the actual band $|E-M|\le48/L$ the filter satisfies $|Q_\sigma(y)|\le C_m/L$. The [physical spectral-tail bound](positive_endpoint_quantitative_window.md#quantitative-lower-bound-and-spectral-width-at-physical-separation) applies also to each of the seven marked translates above, by taking the moment displacement $\lfloor N/6\rfloor-8$ instead of $\lfloor N/6\rfloor-2$. Relative to the smaller physical least eigenvalue $\lambda$ at $t$, each tail is at most $C_m L^6\exp[(8t-48(\lfloor N/6\rfloor-8))/L]$, hence at most $e^{-5N/L}$ eventually. Cauchy–Schwarz in the restricted matrix measure and the triangle inequality in the transfer norm give
$$
 \left|\sqrt{G_{\sigma,22}(t)/G_{\sigma,11}(t)}
      -\sqrt{R_\sigma(t)/G_{\sigma,11}(t)}\right|
 \le C_m/L+ C_m e^{-2N/L}.                                            \tag{4}
$$
Indeed the difference of the two norms is bounded by the norm of $Q_\sigma$ times the first amplitude. On the band use the uniform filter bound. On its complement expand $Q_\sigma^2$ into the seven shifts and use $G_{\sigma,11}\ge\lambda$. Thus an upper limit below $\sqrt2-1$ for each residual norm ratio at $t$ suffices for strict original numerator and determinant signs by the [original two-spin criterion](positive_endpoint_spin_derivatives.md#one-explicit-sufficient-sign-margin). Equation (2) identifies the residual on the mesoscopic cutoff family. The relative size of that residual at $t=N/3$ remains open.

If either of the original two products is nonpositive at arbitrarily large $N$, a reversal of the relative transfer slope is necessary between $L$ and $t$. More precisely, for each sufficiently large failing cutoff, there are a temporal spin and $j\in\{L,\ldots,t-1\}$ such that
$$
 \log\frac{R_\sigma(j+1)G_{\sigma,11}(j)}
 {R_\sigma(j)G_{\sigma,11}(j+1)}
 \ge \frac{6\log L-C_m}{t-L},\qquad
 L\log\frac{R_\sigma(L+1)G_{\sigma,11}(L)}
 {R_\sigma(L)G_{\sigma,11}(L+1)}\to-6 .                               \tag{5}
$$
Indeed the fixed norm-ratio bound $1/3<\sqrt2-1$ in both spins forces both strict signs along any subsequence satisfying it, by the cited physical sign criterion. Hence a sufficiently large failing cutoff has one original impurity norm ratio above $1/3$. Equation (4) gives $R_\sigma(t)/G_{\sigma,11}(t)>1/16$ at that cutoff. Equation (2) gives $R_\sigma(L)/G_{\sigma,11}(L)\le C_m L^{-6}$. Both positive transfer weights remain nonzero on the whole interval because they have positive mass at $L$. Telescoping the logarithm of the two ratios and applying the finite arithmetic mean bound yields the first inequality. The second follows from (3), uniformly over the two spin choices. [Exact dispersion and angular replay](check_threshold_transfer_filter.py)

## Sharp coefficient bounds for finite time sheets

At $m=1/2592$ write $a=1+m=e^M$. For real coefficients $q_j$ on the sheets $0\le j\le D$, the translated source has multiplier $\sum_j q_j e^{-jE}$. Agreement with $Q_\sigma(1-e^{M-E})$ through degree three in $E-M$ is equivalent to the four exact conditions
$$
 \sum_{j=0}^{D}j^r a^{-j}q_j
 =\frac{1}{2h}\big(0,-1,-2\kappa,-6(k_\sigma+\kappa-1/3)\big)_r,
 \qquad 0\le r\le3,\qquad 0^0=1 .                                      \tag{6}
$$
Indeed $2hQ_\sigma(1-e^{-x})=x-\kappa x^2+(k_\sigma+\kappa-1/3)x^3+O_m(x^4)$. For any fixed choice satisfying (6), equations (2)–(5) continue to hold for its residual. The change of multiplier is bounded by $C_{m,D}|E-M|^4 e^{(D+3)|E-M|}$ by Taylor's formula. The tilted moment argument at (1) bounds the squared norm of this change divided by $G_{11}(u)$ by $O_{m,D}(u^{-8})$. Cauchy–Schwarz gives a cross term of order $u^{-7}$ against the original residual. In the one-step difference the factor $1-e^{M-E}$ raises each of these orders by one, by the same tilted moments and the filtered sixth-moment limit used in (3). At the physical time the multiplier is bounded by $C_{m,D}/L$ on the same band, and the tail estimate applies to each fixed translate.

For the two neighboring measurements at $u=\lfloor N/3\rfloor$, impose $3\le u$ and $u+1+2D\le N-3$ so every contraction fits within disjoint time sheets. The minimum of $\sum_{j=0}^{D}|q_j|$ over **all** real filters satisfying (6) lies in $[b,b+1)$ with $b$ as follows. The third column gives the only sheets carrying nonzero coefficients.

| $N$ | $D$ | sheets | $b$, plus | $b$, minus |
|---:|---:|:---|---:|---:|
| 15 | 3 | $0,1,2,3$ | 17414253505 | 17414249354 |
| 36 | 10 | $0,2,7,10$ | 434601418 | 434601314 |
| 39 | 11 | $0,3,8,11$ | 316134702 | 316134626 |
| 42 | 12 | $0,3,9,12$ | 241445292 | 241445234 |
| 48 | 14 | $0,3,10,14$ | 155095143 | 155095106 |

For each set of four sheets solve (6) by Lagrange interpolation. Let $p$ be the cubic taking $p(j)=a^j\operatorname{sign}(q_j)$ on those four sheets. Exact rational evaluation gives $|a^{-j}p(j)|<1$ on every other integer $0\le j\le D$. For any other feasible coefficients $w_j$, (6) gives
$$
 \sum_j|w_j|\ \ge\ \sum_j w_j a^{-j}p(j)
 =\sum_j q_j a^{-j}p(j)=\sum_j|q_j|.
$$
Equality forces support on those four sheets and the Vandermonde matrix then fixes all four weights. The [coefficient and dual certificates](../physical_period/check_threshold_filter_sheets.py) check both spins and every integer sheet exactly.

If each ordered real input has an independent absolute uncertainty $\epsilon$, the worst possible output error in $R_\sigma(u)$ is exactly $\epsilon$ times
$$
 1+2\sum_j|q_j|+\sum_{\ell=0}^{2D}\left|\sum_{i+j=\ell}q_iq_j\right| .
$$
The last sum dominates $\max_{|z|=1}|\sum_jq_j z^j|^2$, hence its circular mean $\sum_j|q_j|^2$, hence $(\sum_j|q_j|)^2/(D+1)$. At $N=48$ this gives a lower amplification bound of $155095106^2/15>16\cdot10^{14}$ for every forward filter matching (6).

Translations on either side of the source allow $\lceil(3-u)/2\rceil\le j\le\lfloor(N-4-u)/2\rfloor$. These inequalities enforce disjointness for both neighboring squared residuals. A common shift by minus the earliest sheet makes all source translations nonnegative when the base separation is moved by twice the earliest sheet. Thus the construction uses only the original positive-time transfer quadratic forms. The same interpolation and cubic dual proof gives the sharp norm bounds on this entire interval:

| $N$ | all allowed $j$ | unique optimal sheets | $b$, plus | $b$, minus |
|---:|:---|:---|---:|---:|
| 15 | $-1,\ldots,3$ | $-1,0,2,3$ | 6531605260 | 6531603704 |
| 36 | $-4,\ldots,10$ | $-4,-1,6,10$ | 155334624 | 155334587 |
| 39 | $-5,\ldots,11$ | $-5,-1,7,11$ | 101977705 | 101977681 |
| 42 | $-5,\ldots,12$ | $-5,-1,8,12$ | 85298268 | 85298248 |
| 48 | $-6,\ldots,14$ | $-6,-1,9,14$ | 52192472 | 52192459 |

At $N=48$ the independent-entry amplification is therefore at least $52192459^2/21>129\cdot10^{12}$ even with every disjoint sheet available to the filter. On the fixed sheets $0,1944,3888,5832$ the exact weights satisfy $(1+\sum_j|q_j|)^2<18$ in both spins. For this choice the physical-time stencils first fit at period $17502$ among multiples of three. These bounds concern independent entry errors. Joint enclosures retaining source or gauge correlations have a different error budget.

The [worker](../physical_period/ward.cpp) with `WARD_PLANE_GRAM=all` computes all $8N$ ordered complex plane entries from the same four original and four electric solves. Each electric residual is bounded once per source column. The [postpass](../physical_period/certify.hpp) propagates it to every sink sheet. The [rational replay](../physical_period/replay_threshold_filter.py) combines coincident translated coefficients before enclosing the residual and adjacent slope. For example,

```sh
OMP_NUM_THREADS=4 WARD_PLANE_GRAM=all ./ward 15 30001501 1 2 0.00038580246913580245 1e-12 2048 >hot15.rows
python3 -B replay_threshold_filter.py hot15.rows --sheets 0 1 2 3
```

The [complete 120-row certificate](../physical_period/hot15_all_planes.xz) has archive SHA-256 `c8d71964884496054fcffb2303cbea9eefb36a70f1784e8eee8190719e59270a`. At $N=15$, on this single hot field at origin zero and $u=5$, the outward bounds give
$$
 10^{-14} R_+(5)\in[5.32,5.41],\quad
 10^{-14} R_-(5)\in[1.65,1.70],\quad
 10^6G_{+,11}(5)\in[-2.97,-2.94],\quad
 10^6G_{-,11}(5)\in[-37.16,-37.14].
$$
Replaying the same certified rows on the optimal sheets $-1,0,2,3$ gives $10^{-14}R_+(5)\in[-5.67,-5.65]$ and $10^{-14}R_-(5)\in[-9.31,-9.30]$. Thus even the sign depends on the filter on this fixed field. The positive transfer norms in (2) and (5) require the gauge integral. The [nonflat exact fixture](../physical_period/certify_check.py) encloses all 64 per-column complex contractions at $N=4$, $m=-1/2592$, and all 80 at $N=5$, $m=1/2592$. The period-36 archive with three sink times has insufficient rows to evaluate (6)'s residual.
