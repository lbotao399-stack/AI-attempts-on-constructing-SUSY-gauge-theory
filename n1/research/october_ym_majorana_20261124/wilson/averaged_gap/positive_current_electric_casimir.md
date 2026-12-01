# The joint electric representation law in the physical Ward current

Task 27, Wilson–Majorana B08. Take the positive endpoint $m=1/2592$ or the [strict negative subpole strip](current_static_strip.md) on its stated even refinements, including $m=-12/(25\beta)$. Put $t=N/3$ and $\beta=4\log N/K$ with fixed $K>0$. Take the complete projected Wilson current with either temporal spin, any nonzero plane direction and both zero-momentum spatial sums. Let $d_e=2j_e+1$ label the electric representation on a spatial bond $e$ of spin $j_e$. For each of the three spatial orientations $i$ and each fixed $\epsilon>0$,
$$
 \Pr_u\!\left(\left|
   \frac1{N^3}\sum_{\substack{e\parallel i\\\rm spatial\ bonds}}
          \frac{d_e^2-1}{\beta}-\frac32\right|>\epsilon\right)
 \longrightarrow 0,\qquad u=t-1,t,t+1.                                    \tag{1}
$$
At $t\pm1$ the probability is on the centered physical kinetic slab. At $t$ it is in the [kinetic polar column](current_fourier_tail_review.md). All limits are uniform in the two current spins and plane directions. At all three cuts the convergence of the three averages holds in every fixed finite $L^q$, $q\ge1$; each single bond then has mean $(d_e^2-1)/\beta$ tending to $3/2$ by spatial translation symmetry. In the usual $SU(2)$ Casimir convention $j_e(j_e+1)=(d_e^2-1)/4$, the limiting mean divided by $\beta$ is $3/8$.

**The two stiffness secants.** Multiply every kinetic stiffness in orientation $i$ on the centered slab at $u=t\pm1$ by $1+\eta$, where $0<|\eta|<1/4$. In the Euclidean integral the multiplier is $\exp[-\eta\sum_{e\parallel i}Y_e]$, where $Y_e=\beta(1-\operatorname{tr}_{\bf2}U_{P_e}/2)$ is the oriented temporal plaquette price. In the kinetic column it is the positive product of ratios of the one-bond eigenvalues $\lambda_d(x)=2e^{-x}I_d(x)/x$. At fixed positive mass, at each gauge history the unmarked normalized current density is bounded absolutely by $C_m e^{-Mu}$ against the positive massive vacuum, with $M=\log(1+m)$. The original Gram floor after division by $e^{-Mu}$ costs $\exp[o(N)]$ at $u=t\pm1$. Dividing the absolute marked integral by that Gram yields
$$
 \frac1{N^3}\log\mathbb E_u\prod_{e\parallel i}
    \frac{\lambda_{d_e}((1+\eta)\beta)}{\lambda_{d_e}(\beta)}
 \le -\frac34\eta + C\eta^2+o(1).                                      \tag{2}
$$
Indeed the remaining Euclidean vacuum log moment on one slab is bounded by $1/N$ times the log partition ratio with this stiffness on all slabs by thermal trace Hölder. The [orientation pressure](positive_mass_midpoint_curvature.md) gives $-3\eta/4+C\eta^2+o(1)$ after division by $N^3$, for both signs. Equivalently, the open Gaussian term is $-3\log\det(I+\eta A_Q)/2$ on each box $Q$ for the compression $0\le A_Q\le I$ of that orientation to the image of the curl. The sum of the compressed traces divided by $N^4$ tends to $1/2$. The massive pressure errors tend to zero at fixed $\eta$, uniformly for $|\eta|<1/4$. At negative running mass the rectangular transfer bound below gives the same estimate. Positivity of the multiplier in the kinetic column permits exponential Markov in (2), independently of the sign of the unintegrated current.

**The logarithm in (2).** For $d\le B\sqrt\beta$, fixed $B$, the [Bessel cosine integral](../signed_window/signed_electric_plaquette_transform.md) gives, uniformly in this range,
$$
 \log\frac{\lambda_d((1+\eta)\beta)}{\lambda_d(\beta)}
  =-\frac32\log(1+\eta)+\frac{\eta}{2(1+\eta)}\frac{d^2}{\beta}+o(1).
                                                                         \tag{3}
$$
For all $d$, the lower ratio bound and Riccati upper bound give
$-2/x\le(\log\lambda_d)'(x)\le-3/(2x)+(d+1/2)^2/(2x^2)$. For the upper bound, $I_{d+1}/I_d$ is the expectation of $\cos\theta$ in the probability proportional to $e^{x\cos\theta}\sin^{2d}\theta\,d\theta$ on $[0,\pi]$, by the integral for $x^{-d}I_d(x)$. Its derivative is a variance. Substitution in its Riccati equation bounds the ratio by $\sqrt{1+((d+1/2)/x)^2}-(d+1/2)/x$ and gives the derivative inequality. Thus the error in (3) has magnitude at most $C_\eta(1+d^2/\beta)$ outside the displayed range. The [electric tail](current_electric_dimensions.md) bounds all fixed moments of $d/\sqrt\beta$: below $d=\beta$ its exponential factor is at most $e^{-d^2/(2\sqrt2\beta)}$ by the second derivative of the rate, and above it is at most $e^{-d(\operatorname{arsinh}1+1-\sqrt2)}$. The polynomial prefactor is integrable uniformly in the scaled label. The single-bond expected absolute error of (3) therefore tends to zero by first cutting at $B\sqrt\beta$ and then taking $B\to\infty$. This proves the same $L^1$ error for the spatial average.

Write $H_i=N^{-3}\sum_{e\parallel i\ {\rm spatial\ bonds}} d_e^2/\beta$. By (2), except on a set of probability at most $\exp[-N^3\eta^2]$ for all large $N$, the mean of the exact log ratios is at most $-3\eta/4+(C+2)\eta^2$. With (3), for each fixed $\eta$ the probability that
$$
 -\frac32\log(1+\eta)+\frac{\eta}{2(1+\eta)}H_i
   > -\frac34\eta+(C+3)\eta^2
$$
tends to zero. The right threshold for $H_i$ is $3/2+O(|\eta|)$ after dividing by its signed coefficient. Using the positive and negative choices and then taking $|\eta|$ small gives (1) at both neighbors. Jensen applied to the one-bond moments bounds $\mathbb E_u H_i^q$ for every fixed $q$, giving the stated $L^q$ convergence there.

**Prescribed separation.** Use $M=0$ on the negative strip and its subexponential full-plane floor. For the kinetic columns $\Xi_s$ and the physical transfer-ratio probability $\mu_t$ of the [integer-cut calculation](current_fourier_tail_review.md),
$$
 \frac{\|e^{M/2}\Xi_{t+1}-\Xi_t\|^2}{\|\Xi_t\|^2}
    =\int|e^{-(E-M)/2}-1|^2\,d\mu_t(E)\longrightarrow0.
$$
For $|E-M|\le\delta$ the integrand is bounded by $(e^{\delta/2}-1)^2$. On its complement use the two thermal tails there at offsets zero and one, then send $\delta$ to zero. Each Fourier event has an orthogonal projection of norm at most one, so (1) transfers to $t$. The normalized mixed current with the discarded projection on either adjacent physical slab tends to zero as well, by the two neighboring bounds and Cauchy–Schwarz.

Requiring the three upper bounds in (1) simultaneously retains all but $o(1)$ in current Gram units. On that retained set $\sum_e d_e^2/\beta\le 3N^3(3/2+\epsilon+1/\beta)$. The number of gauge matrix coefficients there, counting all Peter–Weyl multiplicities before imposing Gauss invariance, is bounded by
$$
 \left[e^{3/2+\epsilon+1/\beta}
       \sum_{\substack{d\ge1\\\rm irreps}}d^2 e^{-d^2/\beta}\right]^{3N^3}
 \le (C_\epsilon\beta^{3/2})^{3N^3}.
$$
The last series is bounded by grouping $d/\sqrt\beta$ in unit intervals and summing $(h+1)^2e^{-h^2}$ for integers $h\ge0$. The original Fock variables retain their own multiplicities. The retained sectors still contribute to the electric–magnetic signed combination at $t$.

**One modified neutral slab in the original current.** For a positive gauge-invariant modified kinetic product $K'$ in the central neutral slab of $u=t\pm1$, let $T'=A K'A$ with the same potential and Fock factor $A$ as in the [kinetic cut](current_fourier_tail_review.md). Write $Z'=\operatorname{Tr}(T')^N$ and $Z_0=\operatorname{Tr}T^N$. In a unit plane direction let $p(u)=v^*G_\sigma(u)v$, and let $D$ be the positive relative electric multiplier, so that $K'=K_\beta^{1/2}D K_\beta^{1/2}$. Then
$$
 0\le\mathbb E_u D\le \frac{C N^{C_K}}{p(u)}
                     (Z'/Z_0)^{1/N}.                                      \tag{4}
$$
Use the [complete current transfer word](../signed_window/critical_mass_full_ward_energy_tail.md) term by term. The modified neutral **full step** has Schatten exponent $N$ and norm $(Z')^{1/N}$. This leaves the other ordinary neutral stretches and the two bounded charged source intervals at their original lengths. The modified step lies in the middle of the long neutral arc, so the pieces of either exterior gap needed by an electric source end still have length at least a fixed multiple of $N$. Absorb $N/r$ ordinary neutral steps at each of the at most two unbounded source ends using a sufficiently large fixed even Schatten exponent $r$. Each contributes $C_r(1+\beta+r)^2Z_0^{1/r}$ by the original neutral Casimir bound. Every remaining ordinary neutral stretch of length $h$ contributes $Z_0^{h/N}$, and each charged half-step contributes $Z_1^{1/(2N)}$ with $Z_1$ the original one-adjoint partition at its own endpoint. The inverse exponents sum to one over the original $N$ steps. The charged ratios to $Z_0$ raised to their bounded durations divided by $N$, source multipliers and spatial sums together cost at most $C N^{C_K}$. The thermal normalization leaves $(Z'/Z_0)^{1/N}$. The trace argument may be performed with bounded source generators and the spin cutoff removed by the same neutral higher moment. The modification can be spatially inhomogeneous. Its norm comparison requires only a positive modified transfer and its own thermal partition. The unmodified floors imply $\log(C N^{C_K}/p(u))=O_m(N)+o(N)$ at positive mass and $o(N)$ on the negative strip, negligible after division by $N^3$.

To obtain (2) on the negative strip take $K'$ at the one marked orientation's stiffness $(1+\eta)\beta$. For the pure pressure the [separate plaquette coefficients](../signed_window/pure_su2_pressure_ratio.md) give precisely the one-plane coefficient $-3/4$. The [vanishing-mass pressure comparison](../signed_window/fermion_pressure_comparison.md) extends to that single orientation as follows. At zero mass the bounds on the intensive mean total plaquette defect for the pure and Pfaffian laws use simultaneous stiffness lowering within $[c\beta,C\beta]$, the isotropic tree and open-chain partition bounds by monotonicity for the pure integrals, and the same uniform Fock-density comparison for each positive kinetic product. Translation invariance in each individual orientation and nonnegativity bound each mean defect by $C/\beta$. Individual staples have strength at most $6C\beta$, as required in its zero-mass local cube estimate. The clipped trace-log comparison now treats each fixed contractible Wilson word with the same $O_{\rm word}(\beta^{-1/2})$ bound. The resulting free pressure constant cancels in the change of stiffness. At $m\ne0$ the mass Fock-density congruence and transfer min–max use the very same positive one-orientation product at each compared mass and cost $O(|m|)$ per site. Thus $N^{-4}\log(Z'/Z_0)\le-3\eta/4+C\eta^2+o(1)$, which with (4) proves (2).

**Any finite set of electric bonds.** For fixed distinct directed positive spatial bonds $X$ on one slab, the vector $(d_e^2/\beta)_{e\in X}$ in each of these propagated currents converges in law, uniformly in plane direction, to the squared lengths of three independent color components of a centered Gaussian array. Precisely, its one-color covariance on $X$ is $I-C_X$. With a face $(x,0i)$ based at the time and spatial vertex $x$ and directed in the positive temporal and $i$ directions, use the forward difference symbol $D_\mu(p)=e^{ip_\mu}-1$. The compression of the exact-curl orthogonal projection to these faces has entries
$$
 (C_X)_{(x,0i),(y,0j)}
 =\int_{[-\pi,\pi]^4}\!e^{ip\cdot(x-y)}
   \frac{|D_0(p)|^2\delta_{ij}+D_i(p)\overline{D_j(p)}}
        {\sum_{\mu\;\rm lattice\ axes}|D_\mu(p)|^2}\,
                         \frac{d^4p}{(2\pi)^4}.
$$
Indeed the temporal face row of the curl is $D_0 A_i-D_i A_0$ and the Fourier projection on all exact two-forms is $dd^*/\sum_\mu |D_\mu|^2$ there. The single point $p=0$ has zero measure. In particular its diagonal is $1/2$ by symmetry, so the limiting single-bond variable has Laplace transform $(1+s)^{-3/2}$.

For separate fixed $0\le h_e<1/96$ on each bond of $X$, the relative operator $D_X$ lowering these stiffnesses to $(1-h_e)\beta$ is bounded, positive and diagonal in all the electric dimensions. On disjoint translates of $X$ in a spatial mask of density $p_N\to p>0$, use the positive multiplier $D=\prod_{X'}(1+vD_{X'})$ for either sign of sufficiently small real $v$, repeated on every slab in $Z'$. The [finite-pattern vacuum pressure](../signed_window/signed_electric_plaquette_transform.md) proves, for vanishing masses, the upper bound
$$
 \frac1{N^4}\log(Z'/Z_0)\le
        pv\,\det[I-C_X\operatorname{diag}(h_e)]^{-3/2}+O_X(v^2)+o(1).
                                                                         \tag{5}
$$
Its coefficients permit different $h_e$ and are independent of $N$. This proof bounds the true positive transfer partition using the Euclidean pointwise majorant $Q_v(H)=1+v e^H+v^2e^{2H}$ on each marked copy, $H=\sum_{e\in X}h_eY_e$. It proves (5) for fixed $m>0$ as well: the auxiliary positive law proportional to $P_m e^{-\beta E}\prod Q_v$ has mean total defect at most $C_m N^4/\beta$. In fact $Q_v\ge3/4$, $\prod Q_v\le C^{N^4}e^{2(\max h_e)\beta E}$ by disjointness, and the massive Pfaffian $P_m$ lies between $e^{\pm C_mN^4}$. Lowering all stiffnesses by half in the numerator, the isotropic pure pressure comparison therefore costs $O_m(N^4)$ in its log ratio. Jensen gives the stated defect bound. The expected spatially and temporally averaged error of each fixed hopping trace from its flat value per site is then $O_{m,\rm word}(\beta^{-1/2})$, by its contractible filling and Cauchy–Schwarz. Every plaquette occurs in at most a fixed number of translates of this filling. The [massive hopping expansion](../signed_window/positive_mass_pressure_hopping_review.md) bounds the tail of its normalized log Pfaffian series by $C\sum_{n>L}(4/(4+m))^n/n$ for all fields and masks. Thus the auxiliary expected log Pfaffian per site converges to the same free massive value as in the unmodified vacuum. Nonnegativity of relative entropy bounds the auxiliary log partition minus its pure-$Q_v$ log partition from above by that expected log Pfaffian. The original massive vacuum contributes precisely the same limiting free constant. The pure-$Q_v$ estimate and determinant in (5) are unchanged.

By (4), the same right side bounds $N^{-3}\log\mathbb E_u D$. Since all $D_{X'}$ are uniformly bounded, $\log(1+vD_{X'})=vD_{X'}+O_X(v^2)$ pointwise. Exponential Markov at either sign of $v$ gives convergence in probability, hence in $L^1$ by boundedness, of the empirical mean of the $D_{X'}$ on this mask to the determinant in (5). For a fixed tolerance the failure probability is at most $e^{-cN^3}$ on the centered slab, upon fixing $v$ small enough first. All translates of the mask have the same distribution in every plane direction. Averaging their empirical values gives the full spatial empirical mean with the same $L^1$ limit. In particular the single-pattern expectation converges to that determinant.

The bounded relative operator $D_X$, restricted to $d_e\le B\sqrt\beta$ on its fixed bonds, equals, uniformly as $N\to\infty$,
$$
 \prod_{e\in X}(1-h_e)^{-3/2}
       \exp\!\left[-\sum_{e\in X\;\rm bonds}
                \frac{h_e d_e^2}{2(1-h_e)\beta}\right]+o(1)
$$
by (3). The uniform dimension tails remove the cut as $B\to\infty$. Put $s_e=h_e/[2(1-h_e)]$; the limiting joint Laplace transform is
$$
 \det[I+2(I-C_X)\operatorname{diag}(s_e)]^{-3/2}.
$$
The determinant identity follows by right multiplication of $I+2(I-C_X)\operatorname{diag}(s_e)$ by $I-\operatorname{diag}(h_e)$. Tightness and uniqueness of the multivariate Laplace transform on this open box of positive arguments identify the joint law. At the neighboring centered cuts all joint moments of fixed polynomial growth converge by the single-bond bounds. At $t$, norm closeness transfers every bounded continuous joint test. The tail argument below also gives all polynomial-growth continuous tests. For an actual adjacent-slab mixed pairing, norm closeness of both rescaled columns first gives the same limit in relative Gram operator norm for any bounded continuous test by polarization. A polynomial-growth continuous test then follows there by truncation and Cauchy–Schwarz with the two physical centered higher-moment bounds. All gauge and matter degrees were retained in deriving the limiting law.

**Unbounded moments at the genuine integer cut.** On either mass regime every fixed moment in the last joint law also converges in the positive polar column at $t$. Two different scales are needed to prove uniform integrability there. On the range $1\le R\le N^6$, for any fixed $q>0$,
$$
     \Pr_t(d_e/\sqrt\beta>R)\le C_q(2+R)^{-q} .                         \tag{6}
$$
Use the [odd-displacement interpolation](current_fourier_tail_review.md) at degree $L=\lceil B_q\log(2+R)\rceil$. Its offsets satisfy $|k|\le C_{q,K}\beta$. For all such odd offsets the one-slab tail, uniform by the extended strip estimate there, gives $\Pr_{t+k}(d_e/\sqrt\beta>R)\le C(1+R^2)^2e^{-cR}$ from the two ranges in the proof of (3). Fix $\delta>0$ with $\rho=\sinh^2(\delta/2)<1$. On $|E-M|\le\delta$ each shifted squared norm in units $e^{-Mk}p(t)$ is at most $e^{\delta |k|}$. Its complementary contribution is $e^{-c_\delta N+o(N)}$ uniformly in these offsets by the two physical thermal moments. Thus each normalized interpolating column costs at most a fixed power of $2+R$ in norm. Projection first costs the square root of the odd-offset tail. Sum with total absolute coefficients at most $L+1$. The relative norm remainder is at most $C_\delta\rho^{L+1}+e^{-c'_\delta N+o(N)}$. Taking $B_q$ large proves (6) after squaring; the last exponential is smaller than every required fixed power uniformly over $R\le N^6$.

For $d_e>N^6$ use the exact factorization, also valid when $b=N-t-2$ is even,
$$
 \Xi_t=K_\beta^{1/2}A T^{(b-1)/2}T_v^*T^{(t-2)/2}.
$$
The norm of $A$ is at most $e^{C N^3}$ by the [canonical Fock bound](../signed_window/physical_running_pressure.md), since the spatial Wilson weight is at most one. Before multiplication by $A$, the unnormalized squared Hilbert–Schmidt spin sum is the clover transfer trace with the original short arc and one fewer ordinary long-arc step, hence the original undivided two-source word on the $N^3\times(N-1)$ torus up to its canonical normalization. At each field every complementary two-gluino coefficient is a Pfaffian minor bounded in absolute value by $C^{N^4}$ because the Wilson matrix has uniformly bounded norm. The bounded clover coefficients, the sums on the two sheets, and the canonical normalization cost at most another $e^{C N^4}$. The unnormalized Haar Wilson weight is at most one. Dividing by the original $N^3 Z_0p(t)$ costs at most $e^{C_m N^4\log(2+\beta)}$ by the [tree and signed vacuum lower bound](../signed_window/physical_running_pressure.md) and the physical floors. All these constants are uniform in a unit plane direction and preserve the original signed $N$-period normalization.

The electric projection commutes with $K_\beta^{1/2}$, and all its other one-link convolution factors have norm at most one by their Wilson kernel integral. Thus the contribution to $\mathbb E_t(d_e/\sqrt\beta)^q$ on $d_e>N^6$ is at most
$$
 e^{C_m N^4\log(2+\beta)}
    \sup_{d>N^6}(d/\sqrt\beta)^q\,
       \frac{2e^{-\beta}}{\beta}\frac{(\beta/2)^d}{d!}
                 e^{\beta^2/[4(d+1)]}\longrightarrow0.
$$
The series bound is obtained by using $(d+k)!\ge d!(d+1)^k$ in $I_d$. On this range $d!\ge(d/e)^d$ gives suppression at least $e^{-d\log d/2}$ for large $N$ after absorbing the polynomial and other factors of the supremum. For $d_e\le N^6$, (6) at a larger power controls the tail of the same moment uniformly. Hölder now controls all joint polynomial-growth tests, and Jensen and (6) give convergence of the orientation averages in every fixed finite $L^q$ at $t$ as well. In particular $\mathbb E_t[(d_e^2-1)/\beta]\to3/2$ for each fixed bond.

[Exact Fourier phases, finite-torus diagonal and six independent stiffness comparisons](check_current_electric_casimir.py)
