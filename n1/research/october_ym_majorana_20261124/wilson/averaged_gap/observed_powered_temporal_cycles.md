# Prescribing the traces of powers of all October temporal holonomies

Issue 149, Wilson–Majorana B08.3.4. Li Botao, human operator. OpenAI Codex, calculation on `a92c586a1bd5bb752fa0de3ff7bf5ccd915d6a14`. On the last October output of side $n$, prescribe the half fundamental trace of the $h$th power of each of the $k=n^3$ temporal cycle holonomies, for an integer $h\ge3$. All other outgoing coordinates and the original fine fields are integrated. At every choice of these $k$ real values, including $\pm1$, the following gives an explicit density for the marked experiment relative to its product Haar observation law. At the physical separation $t=N/3$ it gives an additive comparison in the original least-Gram units.

**Conditional character.** Write $T$ for one outgoing cycle product, $P_i$ for the corresponding predicted product at fixed preceding history and last tags, and $z$ for the last link noise stiffness. If $T$ has class angle $\theta$, the observation is $\cos(h\theta)=\cos\alpha$, $0\le\alpha\le\pi$. Extend class Haar from $[0,\pi]$ evenly to the circle, with density $2\sin^2\theta$ against normalized circle length. Averaging that density over the $h$ roots of $h\theta=\alpha$ modulo $2\pi$ gives one, since $h$ does not divide two. Thus the reference law of the observed half trace is the arcsine probability. For the character $\chi_j$ of the dimension-$j$ irreducible representation, multiply by the Haar density before averaging. The result is
$$
 \mathbb E_{\rm Haar}[\chi_j(T)\mid \cos(h\theta)=\cos\alpha]
 =\mathbf1_{h\mid j-1}\cos((j-1)\alpha/h)
  -\mathbf1_{h\mid j+1}\cos((j+1)\alpha/h).
 \tag{1}
$$
Indeed $2\sin^2\theta\,\chi_j(\theta)=\cos((j-1)\theta)-\cos((j+1)\theta)$, and the equally spaced roots annihilate each frequency indivisible by $h$. The opposite lift $-\alpha$ gives the same mean. Continuity defines the conditional version at both endpoints.

The [October last-step convolution](observed_temporal_holonomies.md) is $K_z^{*n}(T P_i^{-1})$. Integrating over the conjugacy class of $T$ sends its dimension-$j$ term to $(I_j(z)/I_1(z))^n\chi_j(T)\overline{\chi_j(P_i)}$ by Schur orthogonality. Here $I_j$ is the modified Bessel function. Substitute (1); the constant is one and the first possible nonconstant dimension is $h-1$. For $z>0$ write
$$
 A_d(z)=\sum_{\substack{1\le j<d\\\mathrm{consecutive\ Bessel\ orders}}}
             \operatorname{arsinh}((2j+1)/(2z)),\qquad
 r_d=\exp[-n\operatorname{arsinh}((2d+1)/(2z))].
$$
The [consecutive Bessel bound](terminal_cycle_sources.md) and $|\chi_j(P_i)|\le j$ bound the sum of absolute contributions from dimensions $j\ge d$ by
$$
 D_d=e^{-nA_d(z)}\left[\frac{d}{1-r_d}+\frac{r_d}{(1-r_d)^2}\right].       \tag{2}
$$
In (1) the two indicators are disjoint. At $z=0$ every conditional density equals one. For $z>0$ the convergence in (2) is uniform, including at the two endpoint observations. The first surviving dimension is attained whenever $\cos\alpha\ne0$: its coefficient in the character expansion in $P_i$ is $-\cos\alpha\,(I_{h-1}/I_1)^n$. When $\cos\alpha=0$ the first surviving dimension is $2h-1$.

**The two signed histories.** Conditional on the last tags the cycle noises are independent. Both sets of observations may be prescribed separately. Each history's likelihood differs from one by at most $(1+D_{h-1})^k-1$. For odd $h$ the [simultaneous temporal twist](observed_temporal_center_twist.md) improves this comparison for the actual vacuum, each original Ward mark, and the absolute two-history mark. Each marked integral is invariant under reversing all its predicted holonomies $P_i\mapsto -P_i$ in either history. Surviving even-dimensional characters change sign, and the nonconstant odd-dimensional terms start at $2h-1$ by (1). Set $D=D_{h-1}$ and $D'=D_{2h-1}$. In the two-sign average of the product, singleton terms have absolute sum at most $kD'$. The terms involving two or more nonconstant factors have total modulus at most $e^{kD}-1-kD$. Hence a single averaged history has error at most
$$
 kD'+\tfrac12(kD)^2 e^{kD}.                                              \tag{3}
$$
The absolute two-history likelihood error is bounded by $(1+\eta_1)(1+\eta_2)-1$ for the respective single-history bounds $\eta_1,\eta_2$. This is an estimate on each original raw marked integral in its own unrestricted absolute-integral units. For positive mass the raw vacuum product has the same relative estimate. If the common error is $\delta<1$, division by the observed vacuum product costs at most $2\delta/(1-\delta)$ times the unrestricted absolute integral divided by the unrestricted vacuum product.

**Physical period.** Take $m=1/2592$, $\beta=4\log N/K$ at fixed $K>0$, $t=N/3$, and $\ell=\lfloor\beta^p\rfloor$ at fixed $0<p<1/72$. Suppose both last sides obey $n\ge\gamma N$ for fixed $\gamma>0$, and both last stiffnesses obey $z\le C\beta$ for fixed $C>0$. For an odd integer sequence with $h/\sqrt{\beta/\ell}\to a>0$, at every collection of prescribed observed values the two normalized fitting polynomials differ from their unrestricted values by $o(\lambda^2)$ if
$$
                       \frac{\gamma a^2}{C}>\frac{2\log160}{3},             \tag{4}
$$
where $\lambda$ is the smaller of the least eigenvalues of the two unrestricted spin-plane Grams at $t$. In fact the upper logarithmic rate of the error in these units, at speed $N/\ell$, is at most $2\log160/3-\gamma a^2/C$.

To see this, monotonicity permits $z=C\beta$ in (2). Summing the linear terms of $\operatorname{arsinh}$ gives $A_{h-1}(C\beta)=h(h-2)/(2C\beta)+O_C(h^4/\beta^3)$ and $\ell A_{2h-1}(C\beta)\to 2a^2/C$. All remaining factors in (2)–(3) cost $O(\log N)$ in the exponent, since $r_{h-1}\to0$ and $kD\to0$. Thus (3) has upper log rate $-\gamma a^2/C$. The [absolute marked two-history bound](observed_temporal_center_twist.md) is $C_m g^4 e^{-2Mt}$ in unrestricted vacuum units, where $M=\log(1+m)$ and $g^2=4/\beta$. The [least Gram floor](positive_mass_ribbon_window.md), on the [entropy length](positive_mass_curl_entropy.md), is $c_m g^2 e^{-Mt}\ell^{-6}160^{-(t-\ell)/\ell}$. Dividing the former bound by the square of the latter gives (4). The physical sign still requires a lower margin for the unrestricted numerator and determinant.

At each fixed noncontact triple on the running-mass strips of the [center estimate](observed_temporal_center_twist.md), the absolute-to-signed ratio is at most $C_u\beta$. For fixed odd $h$ and $z\le C\beta$, both original signs are therefore positive for every observed assignment if $n\ge d\beta\log\beta$ with $d>7C/[h(h-2)]$. Indeed $\beta(kD_{h-1})^2\to0$ requires $dh(h-2)/(2C)>7/2$, and $\beta kD_{2h-1}\to0$ requires $2dh(h-1)/C>4$. The first inequality implies the second. Each bound decreases with $n$ beyond its stated threshold for sufficiently large $\beta$ (the denominator factors in (2) decrease, and so does $n^3e^{-nA}$ for $nA>3$). These two sign statements concern observed powers of complete cycles.

**Exact finite check.** Newton sums for the monic polynomial $2\cos(h\arccos(x/2))-2\cos\alpha$ evaluate (1) independently, using the weights $(4-x^2)/(2h)$ with multiplicity. The replay checked 6,720 conditional character means with rational values of $\cos\alpha$. At $n=4$, $z=91/25$, for $h=7,9,13$ the raw two-history density errors for every observation are below $2^{-11},2^{-27},2^{-66}$, respectively, even before the common twist. These rational bounds use the positive Bessel series to give $I_d/I_1\le(z/2)^{d-1}/d!$ and $I_{j+1}/I_j\le z/[2(j+1)]$ term by term. [Exact replay](check_powered_cycle_observations.py)
