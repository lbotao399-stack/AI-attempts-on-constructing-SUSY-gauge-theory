# A continuum construction for compact torus gauge groups

We give a direct result for the pure group $G=U(1)^r$ at **arbitrary fixed rank**. It uses compact Haar links, [the actual Wilson weight and smooth convolution collar](regulator.md#1-a-simultaneous-admissible-measure) and the real adjoint overlap. The useful estimate is independent of the number of sites. In particular no hypothesis on the rate of growth of the box relative to $1/g$ is needed for the linear smeared fields. The limiting supermultiplet, its local current and the four charges are [constructed separately](maxwell.md).

There is a scope choice. We take $g\downarrow0$ in canonical curvature units, as appropriate to the decoupled free vector multiplets. This proves a continuum and volume theorem for the local curvature and neutral spinor sector of the specified compact regulator. It does not identify a continuum coupling from charged Wilson lines at fixed bare $g$, include matter, or assert a nonabelian small-coupling Gaussian limit.

## 1. Statement in physical units

Take a hypercube of even period $N$ and spacing $a$, $L=Na$. Use the diagonal faithful representation, orthonormal generators $iE_{jj}/\sqrt2$ for $-2\operatorname{Re}\operatorname{tr}$ and the common $g$. Write $\Omega_{\mu\nu}(x)$ for the principal plaquette logarithm in those real coordinates, $\lambda$ for the $r$-column of adjoint spinors in the original order. Define
$$
 X=\Omega/g,\quad F_a(x)=X(x)/a^2,\qquad
 \chi_a(x)=\lambda(x)/(\sqrt2 a^{3/2}).
$$
Pair each with a smooth test by $a^4\sum_x$, using $\mu<\nu$ for curvature. Spin tests have the four antiperiodic shifts. All statements include finite products, complex linear combinations, and finite differences of any fixed order moved onto the corresponding tests.

**Theorem.** At fixed $L$, as $a\to0$ with any $g(a)\to0$, all these joint moments tend to the product of centered Gaussian curvature and oriented free Majorana moments. Use the Fourier series kernel $L^{-4}\sum_p e^{ip\cdot(x-y)}$ with multipliers
$$
 \begin{aligned}
 \langle F F\rangle(p)&=\frac{p\wedge\iota_p}{|p|^2},
       &p&\in(2\pi/L)\mathbb Z^4,\ p\ne0,\qquad \langle F F\rangle(0)=0,\\
 \langle\chi\chi^T\rangle(p)&=\frac{i\gamma\cdot p}{|p|^2} C^{-1},
       &p&\in(2\pi/L)(\mathbb Z+\tfrac12)^4 .
 \end{aligned}                                                              \tag{1}
$$
Each includes $\delta_{ij}$ on torus colors. The spin sign in (1) uses the **positive** Grassmann exponent. Next let $L\to\infty$ on fixed compact tests. The same formulas hold with Fourier integration $d^4p/(2\pi)^4$. The two limits also hold jointly for such tests as $L\to\infty,\ a\to0,\ g\to0$. Characteristic functions for arbitrary real linear curvature smears converge as well.

The precise gauge estimate is as follows. On the unit graph use the counting Euclidean norm on plaquette cochains and $P$ the orthogonal projection onto the real exact two-cochains, separately for each factor. If $G_P$ is the standard Gaussian on that subspace, for every $j\ge1$,
$$
 \left|\mathbb E\prod_{\ell=1}^j(f_\ell,X)
       -\mathbb E\prod_{\ell=1}^j(f_\ell,G_P)\right|
            \le C_{r,j} g^2 \prod_{\ell=1}^j\|f_\ell\|_2 .                   \tag{2}
$$
The constants depend on the fixed collar and rank but are **uniform in $N$**, for $0<g\le g_0(r)$. Real joint characteristic functions can equivalently be read from (2) and the uniform sub-Gaussian bound below. A joint smooth test that does not factor into one-field tests is allowed by Fourier expansion with a summable polynomial weight.

For a stronger statement on local products, at each cutoff Wick order any polynomial of $F_a,\chi_a$ and their fixed finite differences at a site **using the two free discrete covariances**. Products of these polynomials at mutually separated supports converge to the corresponding Wick correlations whenever
$$
                          g^2\,a^{-\sum_i w_i}\ \longrightarrow 0              \tag{3}
$$
for their engineering weights $w_i$ (curvature 2, spinor $3/2$, derivative 1). This sufficient bound is deliberately coarse. For example $g(a)=\exp[-\log^2(\ell/a)]$ with a fixed length $\ell>0$ works for the whole countable polynomial family. Conditions (2) and (3) have different purposes. No prescription for arbitrary coincident products of two already composite labels is inferred from separated convergence.

## 2. Exact Haar reduction, including magnetic flux

Use integer cellular coboundary $d$ on the cubical torus and the same letter for its real or circle version. The period of each Lie algebra coordinate is $b=2\pi\sqrt2$. The convolution weight has support in a single small plaquette chart. Indeed its first cap gives $\|1-L(U_p)\|_{\rm HS}\le 2\sqrt2/240$, and every individual principal coordinate has absolute value less than $b/12$. Thus $d\Omega$ is a multiple of $b$ of absolute value strictly below $b$ on every cube, and vanishes. The oriented sums through each coordinate two-torus are $b n_{\mu\nu}$ with $n_{\mu\nu}\in\mathbb Z$, independent of transverse position.

Conversely all real closed cochains with these periods lift to the plaquette coboundaries of circle links. To see this subtract the constant form $h^{\rm raw}_n=b n_{\mu\nu}/N^2$. At a nonzero Fourier mode with $q_\mu=e^{2\pi i k_\mu/N}-1$, closure is $q\wedge u=0$, hence $u=q\wedge\iota_{\bar q}u/|q|^2$. The zero mode of the difference vanishes by the periods. Thus the difference is real exact. The constant term has an explicit lift modulo $b$: in a single $\mu\nu$ plane take link coordinates $A_\nu=h x_\mu,\ A_\mu=-N h x_\nu$ on the last $\mu$ slice only for the latter, zero otherwise, with $h=b n/N^2$. The corner discrepancy is $-N^2h$. Add these constructions for all planes.

The pushforward of product probability Haar by the circle coboundary is Haar on its image by translation invariance. Lebesgue density on each affine sheet of the small logarithm chart is the same constant, since the chart is a local isometry and the sheets differ by translations in that subgroup. Haar on the kernel, including flat angles, integrates to one on curvature observables. The adjoint is trivial, so the oriented spin weight is independent of every link and has strictly positive empty integral by [regulator (4)](regulator.md). Consequently the **exact normalized** law of $X$ is the common division of the integrals
$$
 X\in E_0+h_n,\qquad E_0=\operatorname{im}d_{\mathbb R},\quad
 h_n=b n/(gN^2),\qquad \|h_n\|_2^2=b^2 |n|^2/g^2,\qquad n\in\mathbb Z^{6r},    \tag{4}
$$
with Lebesgue volume there and density $\exp[-\sum_p U_g(X_p)]$, where $X_p$ has $r$ components and
$$
 U_g(x)=\frac{2}{g^2}\sum_{j=1}^r(1-\cos(g x_j/\sqrt2))
                  -\log\frac{w(gx)}{w(0)} .                                \tag{5}
$$
Here $w$ is the compactly supported convolution in the lifted Lie coordinates and $U_g=+\infty$ when $w=0$. The use of a logarithm here is confined to convexity inside its positive set. Integrals and integrations by parts below use the smooth zero extension. The four-dimensional cancellation in $\|h_n\|^2$ gives uniform flux control.


## 3. Uniform convexity and three estimates

We give the details needed to keep the bound independent of dimension. Restrict first to real test vectors.

**Convexity and the collar.** On the lifted chart the cap before convolution is log concave. Its log is $-(1-u)^{-1}$ with $u=240^2\sum_j(1-\cos(\omega_j/\sqrt2))$ convex there, and the displayed outer function is concave decreasing. The positivity set in the chart is convex. There is no other adjoint constraint for a torus. Extension by zero is log concave, and the small support means that compact convolution is ordinary Euclidean convolution times a constant. Thus $w$ is even and log concave. The marginal fact used here and below follows by the following integral inequality. If $h((x+y)/2)\ge\sqrt{f(x)g(y)}$, then $\int h\ge\sqrt{\int f\int g}$. In dimension one normalize the two right densities to probability and match their cumulative distributions by the increasing map $T$. With $g(T)T'=f$, integrate using $u=(x+T(x))/2$ and $(1+T')/2\ge\sqrt{T'}$. The same proof on the interiors of the positivity intervals suffices for the log-concave slices here. Apply the one-dimensional inequality successively in the coordinates. Midpoint log concavity and continuity on the interior give full log concavity. In particular integrating a jointly log-concave function over any linear subspace leaves a log-concave marginal.

It follows from (5) that $U_g''\ge c I$ on its interior, for example with $c=1/2$ since the cosine there is close to one. Put $R_g(x)=U_g(x)-\|x\|^2/2$. For the singular-looking term one has
$$
 \sup_{w>0} w(\omega)
        \left(\|\nabla\log w(\omega)\|^2+\|\nabla^2\log w(\omega)\|^2\right)<\infty . \tag{6}
$$
Indeed cap derivatives through order two have size at most $C_\alpha$ times the cap to the power $\alpha$ for any fixed $\alpha<1$, by its exponential vanishing. Differentiate one factor of the convolution and apply Hölder with the other factor as measure, giving $|\partial^j w|\le C_\alpha w^\alpha$, $j=1,2$. Choose $\alpha=7/8$ and expand the logarithmic derivatives. This also explains why using a hard admissibility indicator would change the proof.

**Flux and linear probes.** In full plaquette space let $W_0(X)=\sum U_g(X_p)-c\|X\|^2/2$. It is convex and even. Define $I_n(f)$ by integrating $\exp[(f,X)-\sum U_g(X_p)]$ over sheet $n$ in (4). Completing the square in $E_0$ gives
$$
 \frac{I_n(f)}{I_0(0)}
       \le \exp\!\left(-\frac c2\|h_n\|^2+
                      (f,h_n)+\frac{\|P f\|^2}{2c}\right).                 \tag{7}
$$
In fact the remaining factor is the ratio at $h_n+P f/c$ and at zero of
$\int_{E_0}e^{-c\|Y\|^2/2-W_0(Y+v)}\,dY$. This marginal is even and log concave, with maximum at zero. At $f=0$ summing (7) over nonzero $n$ bounds the relative flux tail by $C_r e^{-c'/g^2}$. For normalized probes $\|f\|\le1$, the same sum with $\pm f$ still has this form by absorbing the linear term into half the quadratic. Since $|x|^j\le j!(e^x+e^{-x})$, this bounds all fixed absolute probe moments in the discarded sheets. Use the arithmetic-geometric mean on products. On the zero sheet all linear probes are centered and (7) gives a dimension-independent Gaussian moment bound.

**Local Hessian.** Under the normalized zero-sheet measure,
$$
                 \mathbb E_0\|R_g''(X_p)\|^2\le C_r g^4                       \tag{8}
$$
for each plaquette, independently of $N$. The Wilson part costs $C g^4\mathbb E_0\|X_p\|^4$ by the cosine bound and (7). For the collar part disintegrate the sheet at $X_p=x$. This projection is onto $\mathbb R^r$ since a single incident link realizes arbitrary plaquette values as a real variation. The factor from all other plaquettes is an even log-concave marginal $H_p(x)$, hence nonincreasing on each ray. The fiber integral exists since the other coordinates control the norm on the kernel. It is positive near zero. On $\|x\|\le1$ the factor $w(gx)$ stays uniformly positive and its log derivatives are bounded for $g\le g_0$. On a ray $x=u\omega$, $u>1$, bound the numerator for the unscaled log Hessian by
$$
 C\,H_p(\omega)\int_1^\infty u^{r-1}e^{-cu^2/2}\,du
$$
using (6) and Wilson convexity. The denominator along $0\le u\le1$ is at least $c_r H_p(\omega)$. This also covers rays where the tail is absent. Sum over directions and include the two powers of $g$ in the Hessian before squaring. This proves (8), and the same argument gives finite second moments of every first derivative used below.

## 4. The weak error on the constrained space

We use the variance inequality
$$
             \operatorname{Var}_0 F\le c^{-1}\mathbb E_0\|\nabla_{E_0}F\|^2 .    \tag{9}
$$
For completeness exhaust the positive region in $E_0$ by the sublevel sets of $U=\sum U_g$. These are bounded, with smooth convex boundary above the strictly convex minimum, since $U$ diverges at its boundary. On each sublevel the first nonconstant Neumann eigenvalue of $-\mathcal L=-\Delta+\nabla U\cdot\nabla$ is at least $c$. Indeed differentiating and integrating by parts for a Neumann eigenfunction $v$ yields
$$
 \int(\mathcal L v)^2 e^{-U}
  =\int(\|\nabla^2 v\|_{\rm HS}^2+\nabla v\cdot U''\nabla v)e^{-U}
     +\int_{\partial}\mathrm{II}(\nabla_{\rm tan}v,\nabla_{\rm tan}v)e^{-U}.
$$
The boundary identity follows by differentiating the vanishing normal derivative along the tangent. The outward second fundamental form here is nonnegative. The eigenvalue bound follows using $\int|\nabla v|^2e^{-U}=-\int v\mathcal L v\,e^{-U}$. Equivalently minimize the Rayleigh quotient on mean-zero functions, using compact $H^1$ embedding and ordinary Neumann regularity on that smooth bounded set. This proves (9) first there and then by exhaustion for the smooth functions with finite moments and energy used here.

Put $R(X)=\sum_p R_g(X_p)$. By evenness the mean of $(P f,\nabla R)$ is zero. Its gradient along the sheet is $P R'' P f$. The Hessian before projection is block diagonal. Equations (8)–(9) therefore give
$$
       \big\|(P f,\nabla R)\big\|_{L^2(\mathbb P_0)}
             \le C_r g^2\|P f\| .                                             \tag{10}
$$
There is no trace over plaquettes in this bound. Integration by parts along $P f_1$ gives for $A=\prod_{i=2}^j(f_i,X)$
$$
 \mathbb E_0[(f_1,X)A]=
     \sum_{i=2}^j(P f_1,f_i)\mathbb E_0 A_{\widehat i}
                  -\mathbb E_0[(P f_1,\nabla R)A].
$$
The boundary term is zero by smooth extension, and the last term satisfies the right side of (2) by (7) and (10). Induction gives the Gaussian pairing formula with that error. Restore all sheets by (7), including their change in the denominator, and split complex tests into real and imaginary parts. This proves (2).

In particular the force term in (10) is estimated **separately**, although divergent logarithmic derivatives can occur near the collar. No such convexity for the nonabelian constrained link image or an interacting Pfaffian is assumed.


## 5. Fourier limits and separated local operators

A physical curvature test $f$ uses the counting vector $a^2 f(x)$ of bounded $\ell^2$ norm. The reference covariance at nonzero momentum is $q\wedge\iota_{\bar q}/|q|^2$ with $q_\mu=e^{iap_\mu}-1$. Its norm is at most one and it has the stated limit. The zero mode is absent. The free overlap symbol on the cut spin momenta, with $s_\mu=\sin(ap_\mu)$, $b_0=\sum_\mu(1-\cos(ap_\mu))-1$ and $w_0=(b_0^2+|s|^2)^{1/2}$, is
$$
 D(p)=\tfrac12(1+(b_0+i\gamma\cdot s)/w_0),\qquad
 D(p)^{-1}=1-\frac{i\gamma\cdot s}{w_0+b_0}.
$$
Only the free zero at the origin is excluded by the spin cuts. Indeed $w_0^2=1+2\sum_{i<j}(1-\cos ap_i)(1-\cos ap_j)\ge1$. The position covariance at physical normalization has Fourier multiplier $-aD^{-1}C^{-1}/2$ since the original contraction is $-(CD)^{-1}$. In the central Brillouin zone its norm is at most $C/|p|$ by the Taylor expansion near zero and compactness elsewhere. It converges to (1).

For fixed smooth test functions the physical discrete Fourier transform $a^4\sum_x f(x)e^{-ipx}$ decreases faster than any power uniformly in the Brillouin zone. Apply summation by parts in a largest momentum direction using $|e^{iap_j}-1|\ge 2a|p_j|/\pi$. This argument uses the cut signs at both ends when needed. Thus both pairings converge by summable bounds. For $L\to\infty$ the low momentum tail of a symbol of size $|p|^\alpha$, $\alpha=0,-1$, costs $C\epsilon^{4+\alpha}$ for $0<|p|\le\epsilon$ by shell counting with spacing $2\pi/L$, uniformly also when only finitely many small modes enter. Outside the tail the sums are ordinary Riemann sums on bounded regions and the high tail is rapidly decreasing. The same argument works jointly on fixed compact Euclidean tests once the box encloses their supports. Wick pairing in the spinors, independence and (2) finish the moment proof. Joint tests on several variables follow by extending on a fixed product of larger cubes and expanding in Fourier series with fixed smooth cutoffs equal to one on the projections of the support. The estimates on simple tensors cost only a fixed polynomial of the Fourier labels.

For local Wick polynomials we record why convergence of the free kernels holds away from all diagonals even after differentiation. In a smoothly cut frequency shell $|p|\asymp B$ the differentiated lattice symbols satisfy
$$
               |\partial_p^\alpha M(p)|\le C_\alpha B^{d+w-|\alpha|},
$$
for $d$ spacetime differences and $w=0$ or $-1$ respectively. Near zero this follows by differentiating the displayed rational symbols, using $w_0+b_0\asymp |ap|^2$ there. On the remaining periodic top band it follows by smoothness in $ap$, with $B\asymp1/a$. Choose dyadic cutoffs supported inside the momentum cube except for a single smooth periodic outer remainder. Each inverse transform is bounded, for periodic separation $\rho>0$, by
$$
                       C_j B^{4+d+w}(1+B\rho)^{-j}.
$$
Indeed there are at most $C(LB)^4$ modes on an occupied shell. Summing by parts $j$ times on the momentum grid gives a difference gain $(LB)^{-j}$ and a position denominator of order at worst $(L/\rho)^j$ in a largest separation coordinate. If $LB$ is bounded use the elementary sum. Periodicity at the top band holds also for shifted spin momenta at lattice positions. These bounds give a uniformly summable high tail for every positive margin and every fixed $d$. The low modes converge as before. This proves the off-diagonal assertion for the free kernels, including smeared products at separated centers.

For a site polynomial use the algebraic Wick ordering map with the free discrete covariances, including the spin contact. The true gauge measure need not be Gaussian. Each unscaled difference stencil has bounded counting norm before its $1/a$ factors, and each spinor contraction before rescaling has bounded position entries by the integrable free symbol. The same holds for the free self-contractions in the subtraction. Expanding that finite polynomial, the difference between the true and free joint moments at specified sites is bounded by $C g^2 a^{-\sum w_i}$ by (2) and independence. On the free side Wick ordering leaves only cross-contractions, just controlled for separated centers. Smearing on bounded physical sets introduces no further inverse powers. This proves the claim under (3).

The curvature read in this proof uses the principal logarithm on the compact support. For a clover read the centered average has the same free limit at separated centers under the rapid trajectory. In detail, in the diagonal representation the normalized anti-Hermitian plaquette part replaces $X_j$ by $\sqrt2\sin(gX_j/\sqrt2)/g$. Its difference from $X_j$ costs $C g^2 |X_j|^3$ before physical normalization. Apply the same moment bounds and average the four offsets. For fixed linear smooth smears without the stronger trajectory, the plaquette sine error also costs $O(g^2)$ in $L^2$ on the zero sheet by (9), evenness, and the derivative bound $C g^2|X_j|^2$.

For the discarded sheets a sitewise error alone would cost volume on broad tests. Here is a tilt argument for this last comparison. Let $Y$ be the coordinatewise sine read and $B(X)=(f,Y)$, $\|f\|\le1$. Its gradient has norm at most one and its Hessian norm is at most $g$. For all sufficiently small fixed $|t|\le2t_0$ the tilted potential $U-tB$ is strongly convex with lower bound $c/2$. The Neumann argument of (9) applies without parity, so
$$
             (\log\mathbb E_0 e^{tB})''=\operatorname{Var}_{0,t}B\le 2/c .
$$
The first derivative at zero vanishes by parity. Let $J_t(h)$ be the tilted unnormalized integral on $E_0+h$, $h\perp E_0$. By marginal log concavity $\log J_t(h)+c\|h\|^2/4$ is concave. Its derivative along $h$ at zero is the tilted mean of $-(h,\nabla U)+t(h,\nabla B)$. The untilted $L^2$ bound for $(h,\nabla U)$ is $C g^2\|h\|$ by the proof of (10) with $h$ replacing $P f$, since $(h,X)=0$ on the zero sheet. Its untilted mean vanishes. For $|t|\le t_0$, Cauchy–Schwarz and the preceding exponential-moment bound give $\|e^{tB}/\mathbb E_0 e^{tB}-1\|_2\le C|t|$. Differentiation of this marginal is legitimate by smooth compact support. Thus
$$
       \frac{J_t(h)}{I_0(0)}
          \le \exp(Ct^2+C|t|\,\|h\|-c\|h\|^2/4).
$$
Use $t=\pm t_0$ as in (7). Discarded sheets are exponentially small for every fixed moment of the smeared sine as well. On the zero sheet the $L^2$ error suffices by Cauchy–Schwarz and the exponential moments of the remaining factors. This proves the general-rate smeared statement also for the clover after moving its four offsets onto the smooth test. In particular the compact gauge part on the two readings is compared on the same spin and volume sequence.


## 6. The first covariance correction is uniform too

Here is a check that (2) retains the effect of the compact regulator. Write $v_N=(N^4-1)/(2N^4)$ and set
$$
       \kappa_w=-\partial_1^2\log w(0)
          =\frac{\int|\partial_1 f_{\rm cap}|^2}
                 {\int f_{\rm cap}^2}>0 .
$$
Here $f_{\rm cap}$ is the lifted cap before convolution and the derivative is in the orthonormal Lie coordinate. The equality is integration by parts in the convolution. The signed permutations of the $r$ colors make the Hessian scalar. For $Y=\sqrt2\sin(gX/\sqrt2)/g$ componentwise, before clover averaging, the two answers are
$$
 \begin{aligned}
 \mathbb E[(f,X)(b,X)] &=
       [1+g^2(v_N/4-\kappa_w)](Pf,Pb)+O_r(g^4)\|f\|\|b\|,\\
 \mathbb E[(f,Y)(b,Y)] &=
       [1+g^2(-v_N/4-\kappa_w)](Pf,Pb)+O_r(g^4)\|f\|\|b\| .                  \tag{11}
 \end{aligned}
$$
All constants are independent of $N$. For clover observables first average the tests over the four incident offsets. The sign difference of the two $v_N$ terms would be lost by identifying the currents' field-strength reading with the logarithm one order too far.

**Proof.** On the zero sheet put $r_f=(P f,\nabla R)$. Two integrations by parts give the exact identity
$$
 \mathbb E_0[(f,X)(b,X)]=(Pf,Pb)
       -\mathbb E_0(Pf,R''Pb)+\mathbb E_0[r_f r_b].
$$
For the second integration, differentiate $r_f$ inside the positive domain. No singular boundary term remains: the product of $r_f$ with the density is a sum of products of smooth weights and their first derivatives, flat at the boundary. By (10) the last term is $O(g^4)\|f\|\|b\|$. The diagonal entries of $P$ are all $v_N$ since it has rank three per color at every nonzero frequency out of six possible coordinates, and the graph symmetries permute the coordinate plaquettes. Thus $\mathbb E_0 X_{p,j}^2=v_N+O(g^2)$ by (2) and (7). Uniformly on each block
$$
     \mathbb E_0 R_g''(X_p)
          =g^2(\kappa_w-v_N/4)I+O_r(g^4).
$$
Indeed the Wilson Hessian is the diagonal cosine. The even log collar is smooth near zero, with error $O(\|g X_p\|^2)$ about its central Hessian. Outside a fixed small coordinate chart in $g X_p$ use (6) and the ray bound from (8) starting at $c_0/g$, giving exponentially small tail. This proves the first assertion.

Write $Z_f=(f,Y-X)$, of $L^2$ size $O(g^2)\|f\|$ on this sheet by (9). The cross term is
$$
 \mathbb E_0[Z_f(b,X)] =
       \sum_i f_i(Pb)_i\,\mathbb E_0[\cos(gX_i/\sqrt2)-1]
                           -\mathbb E_0[Z_f r_b]
       =-\frac{g^2 v_N}4 (Pf,Pb)+O_r(g^4)\|f\|\|b\| .
$$
There are two cross terms and the quadratic error is $O(g^4)$. The flux tilt bound already proved is exponentially small for both readings. This proves (11). It is a correction for the gauge field of a free limiting multiplet. It does not compute an interacting nonabelian running coefficient.
