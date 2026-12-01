# Independent review of the ordered compact Wilson Ward limit

Signed by OpenAI Codex. Use the original $\chi(0)$ of [PR 75, (1.1)–(2.3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/75), the Wilson clover in generator coordinates, and the compact constant-mode and transverse Gaussians of [PR 76, (7)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/76). The period is $N\ge6$, temporal spin antiperiodic, $3\mid N$, $t=N/3$. The continuum circumference is one. In all limits below $g\downarrow0$ is taken at fixed $N$ first.

## Compact limit at fixed period

Each needed correlation is the complete spin/color-open two-row minor multiplied by two covariant clover components. The product of their absolute values is bounded by $C_NS_W$, since each face satisfies $|(U_p-U_p^{-1})/2|^2\le2(1-\operatorname{tr}U_p/2)$. All mass derivatives of the open minor on any compact mass interval are bounded at fixed $N$. As in PR 76, the regular flat region and inner central cores contribute $O_N(g^{d+8})$ before dividing by the vacuum normalization, where $d=9(N^4-1)$. On the logarithmic central annuli the open minor tends to the central free Majorana propagator times its vacuum Pfaffian. The latter cancels the denominator. The clover divided by $g$ tends to its ordinary averaged lattice curl plus a spatially and temporally constant commutator two-form. The two centered Gaussian parts are independent. These statements hold for each translated pair of clovers and for mass derivatives. At fixed $N$ there are only finitely many pairs, including the shifted times required by the central difference. The comparison is locally uniform with mass derivatives near the origin, since at the central orbit the thermal free Pfaffian is positive there.

Let $X_N(t,k)$ be the color-summed six-by-six curvature covariance in mixed time/spatial Fourier variables, using $N^{-3}$ for the remaining spatial momentum sum. Multiply PR 75's zero-mode-removed `X` by three. Then add $\delta_{k0}I_6/N$. To prove this correction, at fixed unit longitudinal direction $u\in S^3$ and color axis $n\in S^2$, the commutator Gaussian has covariance $N^{-4}$ times projection onto $u\wedge u^\perp$ in two-forms and $n^\perp$ in color. The oriented two-forms indexed by $\mu<\nu$ are orthonormal. In a fixed coordinate plane the two-form projection has diagonal $u_\mu^2+u_\nu^2$, with mean $1/2$; sign reflections give zero off-diagonal means. The color trace is two. This gives $I_6/N^4$ in position space, hence $\delta_{k0}I_6/N$ in the mixed convention. The clover average preserves constants. PR 76's factor $1/4$ converts generator to Pauli coordinates for its particular plaquette row; PR 75 uses the Wilson generator components directly.

Write $D_N(t,-k;m)$ for the free thermal Wilson inverse in mixed variables. For an ordered plane $P=(\mu,\nu)$ let $\Gamma_P=\gamma_\mu\gamma_\nu$, and let $M_P$ be respectively $\Gamma_P$, $\Gamma_P\gamma_0$, or $\mathbf1_{\mu=0}\gamma_\nu$ for $\chi,S_0,T_0$. For the two traces use $L=I$ and $L=\gamma_0$. Since $\Gamma_P^T=-C\Gamma_PC^{-1}$, their compact weak-limit contractions, after division by $g^2$, are

$$
-\frac1{N^3}\sum_{\substack{k\\\mathrm{spatial\ momenta}}}\sum_{\substack{P,Q\\\mathrm{oriented\ planes}}}
 (X_N)_{PQ}(t,k)\operatorname{tr}\bigl(LM_P D_N(t,-k;m)\Gamma_Q\bigr).
$$

Apply the time difference to the *entire product* for $s_i$ or $\tau_i$. The sign and factor three agree with PR 75's `corr` after the color sum has been incorporated into $X_N$.

## Convergence at separated time on the unit torus

Set $u=t/N$, $x=2\pi n$ for $n\in\mathbb Z^3$, $q=|x|$, $m=z/N$ with $z$ in a fixed neighborhood of zero. For $q>0$ the boson temporal Green function and the antiperiodic massive scalar Green function in the fermion inverse are

$$
 G(u,q)=\frac{e^{-qu}+e^{-q(1-u)}}{2q(1-e^{-q})},\qquad
 H(u,q,z)=\frac{e^{-Eu}-e^{-E(1-u)}}{2E(1+e^{-E})},\qquad E=(q^2+z^2)^{1/2}.
$$

Then $D_N(t,-x/N;z/N)\longrightarrow -\gamma_0\partial_uH+\mathrm i\gamma_jx_jH+zH$, with the spatial Euclidean inner product understood. For $q=0$ define $P_\pm=(1\pm\gamma_0)/2$. The exact lattice expression is

$$
\frac{P_+(1+z/N)^{N-t-1}-P_-(1+z/N)^{t-1}}{(1+z/N)^N+1}.
$$

In the limit replace the two numerator powers by $e^{(1-u)z}$ and $e^{uz}$ and the denominator by $e^z+1$. This covers $z=0$ and its mass derivatives.

For $q>0$ the limit of $N X_N(t,x/N)$ is the color factor three times the two-derivative curvature covariance derived from $G$, with spatial momentum $x$ and temporal momentum represented by $-\mathrm i\partial_u$. For $q=0$ it has electric diagonal $-2$ and magnetic diagonal $+1$ at positive separated time. Indeed the zero-mode-removed electric clover symbol at zero spatial momentum is $\cos^2(k_0/2)$ for nonzero temporal momentum, giving $-1/N$ per color outside the stencil; magnetic components vanish. Adding the harmonic correction gives the stated diagonals.

For convergence of derivatives one may use the exact Wilson poles for nonzero $k=x/N$ in the centered Brillouin zone. The boson exponent solves $2(\cosh E_B-1)=\sum_j4\sin^2(k_j/2)$. For the fermion put $b=1+z/N+\sum_j(1-\cos k_j)$; its exponent solves $2b\cosh E_F=b^2+1+\sum_j\sin^2 k_j$. For bounded $|z|$ near zero, both exponents are between $c|k|$ and $C|k|$ uniformly for nonzero $k$ at large $N$. Near zero this follows from the spatial sine squares and $|z/N|\le C|k|$; off zero it follows by compactness and the Wilson scalar term. Also $|\partial_z E_F|\le C/N$ by differentiating the pole equation. The periodic inverse time factor is $[e^{-tE_B}+e^{-(N-t)E_B}]/[2\sinh E_B(1-e^{-NE_B})]$ and its fermion counterpart has the two antiperiodic signs and a factor $1/b$. The mixed clover symbol is a finite temporal stencil in integer shifts after combining its half-angle factors. Each of its two curl factors on the pole contributes at most $C|k|$; this also holds for two temporal derivatives once local contact stencils are excluded. The noncontact fermion numerator at the pole has terms $b-\cosh E_F$, $\sin k_j$ and $\sinh E_F$, each bounded by $C|k|$. Differentiating in $z$ costs at most a fixed polynomial in $q$ and $1/q$, since $N|k|\ge2\pi$. Each time shift of a temporal exponential multiplies it by $e^{\pm E_B}$ or $e^{\pm E_F}$. The $N$-scaled central difference of a product therefore costs at most $CN(E_B+E_F)\le Cq$. At $u$ in a compact subinterval of $(0,1)$ all resulting summands, including the first $z$ derivative, are bounded by $C(1+q)^p e^{-c q}$ for a fixed integer $p$. The zero spatial mode is the explicit finite-dimensional expression above. Dominated convergence gives the $C^1_z$ limits of $N^4 c_i/g^2$, $N^5s_i/g^2$ and $N^5\tau_i/g^2$ in the ordered limits, with continuum time derivatives in the latter two. The determinant scales as $N^9\delta/g^4$.

## Exact determinant at zero scaled mass

Here $c_i,s_i,\tau_i$ denote the preceding continuum scaled limits. Chirality gives $c_1=\tau_2=0$ at $z=0$ by odd Clifford degree. For $q>0$ rotate the spatial frame to $x=(0,0,q)$ within the contraction, and put $a=-\partial_uH$ at $z=0$. For each transverse index $i=1,2$ take the planes $0i$ and $i3$. Their curvature covariance per color has electric diagonal $-q^2G$, magnetic diagonal $q^2G$ and both mixed entries $\mathrm i q\partial_uG$; every other entry vanishes at separated time. The equivalent two-forms in this rotated frame preserve the spatially invariant plane contractions defining $\chi,T_0$ and the trace projections. The fermion numerator is $a\gamma_0+\mathrm i q H\gamma_3$. The negative spin traces give $8q^2(aG-H\partial_uG)$ per transverse index and color for $c_2$, and $4q^2(aG-H\partial_uG)$ for the undifferentiated first $T_0$ trace. For $q=0$ the propagator is $\gamma_0/2$. Each electric (magnetic) plane contributes $-2$ ($+2$) times its color-summed diagonal to $c_2$. Thus $c_2|_{q=0}=18$. The first $T_0$ trace has zero-mode value $12$, independent of $u$.

After inserting the Green functions these identities give exact, absolutely convergent series,

$$
\begin{aligned}
c_2(0)&=18+24\sum_{\substack{x\in2\pi\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ momenta}}}
 q\frac{e^{-2qu}+e^{-2q(1-u)}}{1-e^{-2q}},\\
\tau_1(0)&=-24\sum_{\substack{x\in2\pi\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ momenta}}}
 q^2\frac{e^{-2qu}-e^{-2q(1-u)}}{1-e^{-2q}}.
\end{aligned}
$$

Consequently at $u=1/3$, $c_2(0)>18$, $\tau_1(0)<0$ and $\delta(0)=-c_2(0)\tau_1(0)>0$. The harmonic covariance alone contributes zero to $c_2(0)$ and $-6$ to the undifferentiated first $T_0$ trace. Its latter contribution is constant in $u$, giving zero to $\tau_1(0)$. Omitting harmonic curvature would change the individual matrices.

## Derivative of the ordered soft mass

The periodic nonconstant continuum curvature covariance obeys the Bianchi identity; its Maxwell divergence is a derivative of the periodic delta distribution. In Fourier variables the divergence numerator cancels its Laplacian denominator, and the zero Fourier coefficient of a derivative is zero. The constant covariance has zero divergence and zero exterior derivative. At $0<u<1$ these contacts vanish. The antiperiodic Dirac inverse solves $(\gamma^\mu\partial_\mu+z)D^{-1}=0$ away from its source. Apply the ordinary product rule to $S_\mu=\gamma(F)\gamma_\mu\lambda$ inside its contraction with $\chi(0)$, then integrate the spatial divergence over the periodic slice. The curvature derivative is a sum of Bianchi and Maxwell divergences by the Clifford identity. The remaining term is exactly $-z\chi$. Thus the two continuum trace projections satisfy

$$
 s_i(z)=-z c_i(z),\qquad i=1,2.
$$

Continuity of the determinant gives a common closed neighborhood of zero where $\delta(z)>0$. On it the ratio of the ordered limiting amplitudes is exactly $z$, and convergence in $C^1_z$ justifies differentiating the quotient:

$$
 \lim_{N\to\infty}\lim_{g\downarrow0} N\,\mathfrak m_N(z/N,g)=z,\qquad
 \lim_{N\to\infty}\lim_{g\downarrow0}\partial_z[N\,\mathfrak m_N(z/N,g)]=1.
$$

For every sufficiently large admissible $N$ and sufficiently small $g$ depending on that $N$, positive derivative and opposite signs at fixed scaled endpoints persist. The PR 75 condition therefore has a unique zero in this scaled interval and $\lim_N N\lim_{g\downarrow0}m_{*,N}(g)=0$. Shrink the $g$ interval at each fixed $N$ so its determinant is nonzero throughout that interval of scaled masses. This does not estimate the simultaneous asymptotically free trajectory.

For an independent check of the harmonic mass response, write the zero-spatial-mode continuum inverse as $a\gamma_0+hI$, with $a=(e^{(1-u)z}+e^{uz})/[2(1+e^z)]$ and $h=(e^{(1-u)z}-e^{uz})/[2(1+e^z)]$. For the color-summed harmonic identity alone the Clifford traces are

$$
 (c_1,c_2)_{\rm harm}=(24h,0),\qquad
 (\tau_1,\tau_2)_{\rm harm}=(12zh,-12za).
$$

At finite $N$ each harmonic trace has the common factor $N^{-4}$ in the weak coefficient. The separated zero-spatial-mode inverse satisfies the exact identity $\gamma_0\partial_0^c D_N=-[(1+m)-(1+m)^{-1}]D_N/2$, obtained by taking the difference of the two powers in its formula above. Thus the harmonic part alone has $s_i=-[(1+m)-(1+m)^{-1}]c_i/2$ at finite period, with the continuum limit $s_i=-zc_i$ after the extra derivative scaling.

## Identifiability at arbitrary fixed scaled mass

For $0<u<1/2$ put $d_u=1/2-u$. For each nonzero spatial momentum use $a=-\partial_u H(u,q,z)>0$, so $a/H=E\coth(Ed_u)$, $\partial_uG<0$. The same Clifford traces, now with the scalar mass term $zH$, give the individual summands

$$
\begin{aligned}
c_1|_q&=0, &c_2|_q&=48q^2(aG-H\partial_uG)>0,\\
\tau_1|_q&=24q^2[2a\partial_uG-(E^2+q^2)HG]<0,
&\tau_2|_q&=24zq^2(aG-H\partial_uG).
\end{aligned}
$$

Indeed $c_1$ traces the diagonal curvature entries multiplying $zH$, whose electric and magnetic sums cancel for each nonzero spatial momentum. Its mixed traces vanish. The undifferentiated second $T_0$ trace is $-24zq^2HG$, and the first is half of $c_2|_q$.

Write $a_0,h_0$ for the two zero-mode coefficients $a,h$ above, so $h_0/a_0=\tanh(z d_u)$ and $a_0>0$. Including the entire harmonic term, the zero-mode four-tuple is

$$
(c_1,c_2,\tau_1,\tau_2)|_0=(-12h_0,36a_0,-24zh_0,24za_0).
$$

It follows that $|c_1|\le c_2\tanh(|z|d_u)/3$. For each nonzero momentum, the monotonicity of $t\tanh(td_u)$ for $t\ge0$ implies

$$
 |z|\tanh(|z|d_u)a\le E^2H,\qquad
 |z|\tanh(|z|d_u)H\le2a.
$$

The $G$ and $-\partial_uG$ terms in the nonzero-momentum traces therefore satisfy $\tanh(|z|d_u)|\tau_2|_q\le-\tau_1|_q$, where $|\tau_2|_q$ means the absolute value of that momentum's summand. At zero momentum this inequality is an equality. Summation gives

$$
 \delta(z)=c_1\tau_2-c_2\tau_1\ge\frac23c_2(-\tau_1)>0
 \qquad(z\in\mathbb R,\quad 0<u<1/2).
$$

The pole and Gaussian convergence bounds hold for any fixed compact real $z$ interval once $N$ is large enough: $|z/N|\le C|k|$ at nonzero spatial momentum with a constant depending only on that interval, and $1+z/N>0$. The resulting continuum identity and first-derivative limit hold throughout each such interval. This is an ordered compact-torus statement with constants depending on the interval and on the separation.

## First displacement of the ordered Ward root

At bare $m=0$ and nonzero spatial momentum $k=x/N$, set $w=\sum_{j,\,\mathrm{spatial\ axes}}(1-\cos k_j)$, $b=1+w$, $S^2=\sum_{j,\,\mathrm{spatial\ axes}}\sin^2 k_j$. The part of the separated Wilson inverse proportional to the spin identity is exactly

$$
 \frac{b^2-1-S^2}{4b^2\sinh E_F}
 \frac{e^{-tE_F}-e^{-(N-t)E_F}}{1+e^{-NE_F}},\qquad
 b^2-1-S^2=w^2+\sum_{j,\,\mathrm{spatial\ axes}}(1-\cos k_j)^2.
$$

It vanishes identically at zero spatial momentum when $m=0$. For each fixed $x\ne0$ the expression multiplied by $N^3$ tends to $b(x)H(u,q,0)$ with

$$
 b(x)=\frac{q^4+\sum_{j,\,\mathrm{spatial\ axes}}x_j^4}{8}.
$$

Here $b(x)$ is the continuum coefficient with the displayed argument; the preceding unadorned $b$ is the lattice Wilson coefficient. The prefactor of the time ratio in the exact formula is bounded by $C|k|^3$ on the entire centered zone: the numerator is bounded by $C|k|^4$, and $\sinh E_F\ge c|k|$. Thus the scaled scalar part and its $N$-scaled time difference have exponentially decreasing polynomial majorants in $q$. The same applies to its product with $N X_N$, using the pole bounds above.

In the second trace projection, the insertions $S_0,T_0$ receive only the scalar part of the lattice propagator, since the trace of the vector part has odd Clifford degree. Thus after the extra $N^3$ scaling, the limiting momentum summands of $s_2,\tau_2$ are precisely $b(x)$ times their continuum mass derivatives at zero. This last identification uses that the continuum vector propagator is even in $z$, the scalar derivative is $H$ at zero, and the curvature covariance is mass independent. The modewise continuum identity gives $\partial_zs_2|_{q,z=0}=-c_2|_{q,z=0}$. It holds for each $x$: the spatial divergence of the momentum product vanishes by opposite spatial momenta; the Bianchi, Maxwell and Dirac contacts vanish at separated time after the temporal transform. The vanished zero-momentum lattice scalar adds no numerator term, including from harmonic curvature. The scaled $s_1(0)$ tends to zero and the extra-scaled $\tau_2(0)$ is bounded, so their product makes no contribution. Substitution into the PR 75 determinant ratio gives

$$
 D(u)=\frac{\displaystyle\sum_{\substack{x\in2\pi\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ momenta}}}
 24 b(x) q\frac{e^{-2qu}+e^{-2q(1-u)}}{1-e^{-2q}}}{c_2(0)}>0,
 \qquad
 \lim_{N\to\infty}N^4\lim_{g\downarrow0}\mathfrak m_N(0,g)=D(u).
$$

On a fixed compact scaled mass neighborhood, the derivative of $N\lim_{g\downarrow0}\mathfrak m_N(z/N,g)$ converges uniformly to one. Applying the mean-value theorem between zero and its unique root therefore gives

$$
 \lim_{N\to\infty}N^4\lim_{g\downarrow0}m_{*,N}(g)=-D(u)<0.
$$

For $u=1/3$ this identifies the requested PR 75 root with its first nonzero cutoff displacement in the stated order of limits. For another fixed $0<u<1/2$ choose $t/N\to u$; the limiting coefficient is the same function $D(u)$ evaluated at that separation. As $u\downarrow0$, the reflected-time and periodic-image corrections in the displayed sums are bounded. The radial integrals for the short-separation singular parts use density $(2\pi)^{-3}$ and the unit-sphere average $b(x)/q^4=(1+3/5)/8=1/5$. Riemann sums for the exponentially decreasing scaled integrands give

$$
 \lim_{u\downarrow0}u^4 c_2(0)=\frac{24}{2\pi^2}\int_0^\infty r^3e^{-2r}\,dr=\frac{9}{2\pi^2},\qquad
 \lim_{u\downarrow0}u^8 c_2(0)D(u)=\frac{24}{10\pi^2}\int_0^\infty r^7e^{-2r}\,dr=\frac{189}{4\pi^2},\qquad
 \lim_{u\downarrow0}u^4D(u)=\frac{21}{2}.
$$

## The separated electric and magnetic probe conditions

Keep the sink operators of PR 75 and restrict the *source* plane $Q$ in its trace to $0i$ for $\chi^E$ or to spatial planes for $\chi^B$. For each nonzero momentum the two $c_2$ contributions are equal halves of the full one. The $c_1$ summands are $-24zq^2HG$ for the electric probe and $+24zq^2HG$ for the magnetic probe. For the four derivative projections this gives

$$
\begin{aligned}
 \tau_1^E|_q&=24q^2(a\partial_uG-E^2HG),&
 \tau_1^B|_q&=24q^2(a\partial_uG-q^2HG),\\
 \tau_2^E|_q&=z c_2^E|_q,&\tau_2^B|_q&=0.
\end{aligned}
$$

Use the same total harmonic covariance. At zero spatial momentum the electric, then the magnetic, four-tuples in the order $(c_1,c_2,\tau_1,\tau_2)$ are

$$
 (-24h_0,24a_0,-24zh_0,24za_0),\qquad (12h_0,12a_0,0,0).
$$

Thus $c_2^E,c_2^B>0$, $\tau_1^B<0$, $\tau_2^B=0$, and $\delta_B=-c_2^B\tau_1^B>0$. For electric data $\tau_2^E=zc_2^E$ and

$$
 \delta_E=c_2^E(z c_1^E-\tau_1^E)
 =24 c_2^E\sum_{\substack{x\in2\pi\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ momenta}}}q^2(q^2HG-a\partial_uG)>0.
$$

Both probe Ward masses have the same ordered limit $z$ and derivative one. For any positive combination of the two probe coefficients the determinant also stays positive: besides the two diagonal probe determinants the mixed coefficient equals $z c_1^B c_2^E-c_2^B\tau_1^E-c_2^E\tau_1^B>0$. At zero scaled mass the momentum-weighted numerators of the first-displacement formula split equally between the two probes while the zero-spatial denominators split $12$ and $6$. The results for the three root coefficients are

$$
 D_E(u)=D(u)\frac{c_2(0)}{c_2(0)+6}<D(u)<
 D_B(u)=D(u)\frac{c_2(0)}{c_2(0)-6}.
$$

In particular the three actual Ward prescriptions agree at unit physical mass scaling in the ordered limit and have distinct leading cutoff mass corrections. At bare $m=0$ the full $\chi$ probe's finite-$N$ six coefficients are unchanged by adding the harmonic covariance, because its zero-spatial propagator is then constant $\gamma_0/2$ on the interior and the harmonic electric and magnetic $c_2$ cancel. The two projected probes retain noncancelling opposite harmonic contributions to their individual $c_2$.

The short-separation limits already computed give the finite difference

$$
 \lim_{u\downarrow0}[D_B(u)-D_E(u)]
 =\lim_{u\downarrow0}\frac{12D(u)c_2(0)}{c_2(0)^2-36}=28\pi^2.
$$

## Simultaneous-coupling bound and determinant crossover

Use the actual normalized thermal law, $K=\operatorname{Re}D_W(0)$, $u=c_{24}g^2$, $b=m+u>0$, $0<g\le1$, $N>2\lceil u^{-1/2}\rceil+2$, and $\eta=N^4e^{-u^{-2}}\le1/4$. The spectral good event here is $K>uI$. [Single-link polynomial window](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/61)

Both the vacuum and each complete two-gluino **coordinate** minor have degree at most 24 in each individual fundamental link. Every entry depending on this link is at most quadratic in its unit quaternion and joins the two incident sites. Each Pfaffian matching contains at most twelve such entries, because there are only twelve Majorana spin/color coordinates on either endpoint. Deleting coordinates to form the complete minor preserves this upper bound. Consequently each nonzero absolute coordinate-minor law gives the good event probability at least $1-\eta$. On that event $\operatorname{Re}D_W(m)>bI$, and the positive mass path from $m$ to infinity preserves this inequality. The vacuum Pfaffian has its positive orientation there and the partition obeys $Z_m\ge(1-2\eta)Z_{\rm abs}$.

Let $f(x)=\xi\operatorname{dist}_N(x_0,0)$ use periodic temporal graph distance and $\xi=\log(1+b/4)$. Conjugation by $e^f$ changes only the two time hops, with norm cost at most $2(e^\xi-1)=b/2$. The temporal spin seam is unitary and the distance changes by at most one across it. Positive accretivity bounds $\|D_W^{-1}\|\le1/b$ on the good event, and Neumann inversion gives $\|e^f D_W^{-1}e^{-f}\|\le2/b$. Thus for any one fixed source coordinate $e_0$ at the origin and the orthogonal projection $P_j$ onto a whole sink slice,

$$
 \|P_j D_W^{-1} e_0\|_2\le (2/b)e^{-\xi\operatorname{dist}_N(j,0)}.
$$

The Majorana covariance has the additional local unitary $C^{-1}$ on the source side. For each sink coordinate and this source coordinate let $I_x$ be the integral of the absolute complete minor and $I_{x,G}$ its good portion, both with the unnormalized Wilson gauge weight. Then $(1-\eta)I_x\le I_{x,G}$, including the case $I_x=0$. Bound every clover coefficient by its volume-independent supremum *outside* these inequalities, and sum before estimating the good integrals. Pointwise on the good event the common positive vacuum Pfaffian factors out. Cauchy–Schwarz across sink coordinates and the displayed slice estimate bound the remaining sum by $\sqrt{12N^3}(2/b)e^{-\xi\operatorname{dist}_N(j,0)}$. The source spin/color multiplicities are fixed. Division by the signed vacuum partition and the factors $(1-\eta)(1-2\eta)\ge3/8$ gives the common bound

$$
 |c_i|,\ |s_i|,\ |\tau_i|
 \le C\frac{N^{3/2}}{b}(1+b/4)^{-\min(t-1,N-t-1)}.
$$

All six traces are real at real parameters: at invertible backgrounds, spin traces after contraction with the source $C$ are traces of products of Euclidean gamma matrices and the Wilson inverse with real adjoint coefficients. Charge conjugation followed by $\gamma_5$ identifies the complex conjugate of each gamma matrix with the original one by simultaneous similarity, so these spin traces equal their complex conjugates. The complete spin-traced minor extends this reality through kernels. A half-height result can equivalently use the absolute determinant.

On $g_N^2=K_0/\log N$, the probability and period hypotheses hold eventually. For a fixed polynomially visible trace, meaning its absolute value is at least $cN^{-p}$ with fixed $c,p>0$ on the periods in question, take $t/N\to\rho\in(0,1)$ and set $\rho_*=\min(\rho,1-\rho)>0$. If $b\le 1/N$ the desired upper bound follows directly. Otherwise $-\log b\le\log N$, hence

$$
 (\rho_*N+o(N))\log(1+b/4)\le(p+5/2)\log N+O(1).
$$

This forces $b=O(\log N/N)$ and $\limsup bN/\log N\le4(p+5/2)/\rho_*$ along the periods having $b>0$. Periods with $b\le0$ already satisfy $m_N\le-u$. Thus along the visible sequence $m_N\le-c_{24}g_N^2+O(\log N/N)$.

Finally put $g^2=A\log N/N$, $m=\zeta/N^4$ with bounded $\zeta$ and $t=N/3$. Then $b=c_{24}A\log N/N+O(N^{-4})$, the period and probability hypotheses hold eventually, and

$$
 \frac{N^9|\delta|}{g^4}
 \le C N^{12}b^{-2}g^{-4}e^{-2(t-1)\log(1+b/4)}
 \le C_{A,c_{24}}\frac{N^{16-c_{24}A/6}}{(\log N)^4}(1+o(1)).
$$

Hence $A\ge96/c_{24}$ suffices for the scaled determinant to tend to zero, also at equality. In contrast, the compact fixed-period weak limit of this scaled determinant tends to the positive ordered value $\delta(0)$ at $u=1/3$ in the continuum-separation notation of the preceding sections. For fixed sufficiently large $N$, the scaled determinant extends continuously to zero coupling by the compact-cone limit. Its value at the upper endpoint just bounded lies below half its positive zero-coupling value. The intermediate value theorem therefore supplies a half-height coupling in $0<g^2<A\log N/N$. No monotonicity or lower bound for the first half-height coupling is needed.

### Link degree, occupied-box counting and the signed good integral

For a coordinate minor the sharper single-link degree is four. On an edge from $x$ to $y$ write $R=\operatorname{Ad}U\in SO(3)$. The Majorana backward term equals its forward term under Grassmann reordering, because $(CP_+)^T=-CP_-$ for the two corresponding spin projectors. Thus the link enters the action as one bilinear with spin factor $CP_-$ of rank two and color factor $R$. A rank factorization expresses the bilinear as the sum of two terms $\chi_j^T R\psi_j$ with fixed Grassmann linear combinations at its two ends. The even factors commute. In each $\exp(\chi_j^TR\psi_j)$ the coefficients are minors of the $3\times3$ matrix $R$: size zero and three give constants; size one and two give entries of $R$ up to signs, since its cofactor matrix equals $R$. Consequently the link-dependent Berezin density has degree at most two in $R$, hence degree at most four in the unit quaternion. Inserting any fixed coordinate sources and integrating preserves this bound. The vacuum uses the same proof. The clover coefficients are kept outside the source-biased bad-event estimate.

In sections 2–4 of the [original window proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/61), put $\rho=1/1016064$ and use this sharper degree. Its one-microbox bound at internal threshold $14u$ for $u=c_*g^2$ becomes $p\le17(A_4c_*)^{16}$ uniformly in the exterior, where

$$
 A_4=(9/4)\,256(12\cdot2^3)9^4\,225\cdot2^5\cdot14=36569943244800,\qquad c_*=(4A_4)^{-1}=1/146279772979200.
$$

The block small-energy requirement $14c_*\le 1/(900\cdot2^5)$ holds. Then $17/4^{16}<\rho/8$ since $138184704<4294967296$. For $R=\lceil u^{-1/2}\rceil$, an occupancy of at least $\rho R^4$ in one translated $2R$ box implies that some specified $l=\lceil\rho R^4\rceil$ microboxes are rare. Iterated conditional bounds use only disjoint internal links. Union over these $l$-element subsets gives

$$
 \binom{R^4}{l}p^l\le(ep/\rho)^l\le(e/8)^l\le e^{-l},\qquad
 \eta=N^4\exp(-\rho/u^2).
$$

Here $e^2<8$ and $l\ge\rho R^4\ge\rho/u^2$. All preceding good-event and degree bounds therefore hold with this explicit $u=c_*g^2$ and the displayed $\eta$ whenever the same period and $\eta\le1/4$ conditions hold.

On the good spectral event retain the signed sum. Spatial translations preserve the event and the vacuum law, permitting an average over every source position on the original time slice. At each fixed good field this averaged expression is $N^{-3}$ times a bilinear between complete clover rows on the *two entire slices*. Each has Euclidean norm at most $CN^{3/2}$, so the volume factors cancel. The good contribution is bounded by $C b^{-1}e^{-\xi\min(t-1,N-t-1)}$. Off the event apply the previous coordinate estimate with $I_{x,G^c}\le\eta I_{x,G}/(1-\eta)$. Summing absolute values there gives only $C\eta N^{3/2}b^{-1}e^{-\xi\min(t-1,N-t-1)}$, also after translation averaging. These two steps permit use of the sharp link degree four together with the factor $1+\eta N^{3/2}$. The latter tends to one on both coupling sequences above.

Moreover the two temporal hop corrections under the exponential weight are on orthogonal spin-projector subspaces preserved by the time shifts and the weight, hence

$$
 \|e^f D_We^{-f}-D_W\|\le e^\xi-1.
$$

For each fixed $0<\theta<1$ take $\xi=\log(1+\theta b)$. The inverse norm bound becomes $[(1-\theta)b]^{-1}$. In particular the signed six-channel estimate is

$$
 |c_i|,\ |s_i|,\ |\tau_i|\le C_\theta(1+\eta N^{3/2})b^{-1}e^{-\min(t-1,N-t-1)\log(1+\theta b)}.
$$

It gives $m_N\le-c_*g_N^2+O(\log N/N)$ under the same visibility hypothesis. For $t=N/3$, $g^2=A\log N/N$, $m=\zeta/N^4$, using only the volume-independent clover supremum gives $N^9|\delta|/g^4\le C_{A,\theta}N^{13-2\theta c_*A/3}(\log N)^{-4}(1+o(1))$. Thus for every $A>39/(2c_*)$ a fixed $\theta<1$ gives the half-height crossover above. For the original weight $\theta=1/4$ the explicit bound $A\ge78/c_*$ suffices.

### Energy and single-slice estimates at the crossover

On $g^2=A\log N/N$, $m=\zeta/N^4$ with bounded $\zeta$, an explicit upper endpoint $A>15/c_*$ also follows. For the absolute vacuum law, Jensen gives

$$
 \mathbb E_{\rm abs}S_W\le 2g^2\log\frac{Z_{\rm abs}(2g^2)}{Z_{\rm abs}(g^2)},
$$

where the argument denotes the squared coupling at the same $m$. The numerator is at most $9^{6N^4}$ by the Wilson norm bound. For a lower bound on the denominator restrict every link to a fundamental ball of radius $c/N$ about the identity. For a sufficiently small constant $c>0$, the full Wilson singular gap there is at least $c'/N$: at the identity the antiperiodic free gap is bounded below by $c''/N$ (central temporal momenta have sine at least $c''/N$, the possible mode at $\pi$ has a Wilson term of at least two), and link perturbations have operator norm $C c/N$ independently of the number of links. A spatial momentum with a Wilson term can only increase the real part at the possible temporal mode $\pi$. Thus the absolute vacuum Pfaffian is at least $(c'/N)^{6N^4}$. Normalized Haar gives the link product ball measure at least $(c'/N)^{12N^4}$ and on the ball $S_W\le C N^4/N^2$. The previous display gives

$$
 N^{-4}\mathbb E_{\rm abs}S_W\le C(g^2\log N+N^{-2}).
$$

Translation invariance and the clover-square bound by its surrounding plaquette actions give $N^{-3}\mathbb E_{\rm abs}\|\mathrm{clover}_t\|_2^2\le CN^{-4}\mathbb E_{\rm abs}S_W$. Cauchy–Schwarz on the two slices therefore replaces the good-part clover supremum by $C(g^2\log N+N^{-2})$. The bad part retains its rapidly vanishing factor $C\eta N^{3/2}$.

For the sharper single-slice inverse let $K_{\rm time}=I-(T+T^\dagger)/2$ be the temporal Wilson form with the unitary adjoint spin-signed time shift $T$. Set $D_f=e^f D_W e^{-f}$ and use the weight with $0<\theta<1$ fixed. On the good event $\operatorname{Re}D_W=K+m>bI$ and also $K+m\ge K_{\rm time}+m$. Since $|m|/b\to0$ on the stated crossover sequence, a convex combination of these two inequalities, followed by subtracting $\theta bI$, gives

$$
 \operatorname{Re}D_f\ge c_\theta(bI+K_{\rm time}).
$$

For example take weight $(1-\theta)/2$ on the temporal-form inequality. For any fixed positive matrix $G=\operatorname{Re}D_f$, $D_f=G^{1/2}(I+\mathrm iG^{-1/2}\operatorname{Im}D_f G^{-1/2})G^{1/2}$ and the middle factor has inverse norm at most one. To estimate the two outer factors compressed to time slices, diagonalize the temporal holonomy at each spatial site after temporal gauge fixing. For any holonomy phase $\phi$ the diagonal kernel on a time slice is bounded by

$$
 \frac1N\sum_{\substack{0\le j<N\\\mathrm{temporal\ modes}}}
 [b+1-\cos((2\pi j+\phi)/N)]^{-1}\le C\left(b^{-1/2}+\frac1{Nb}\right).
$$

The nearest mode costs at most $1/(Nb)$; order the others by distance to zero modulo $2\pi$ and bound their sum by a constant times $\int_0^\infty (b+s^2)^{-1}ds$. As $N\sqrt b\to\infty$, multiplication of the two square-root bounds gives $\|P_t D_f^{-1}P_0\|\le C_\theta b^{-1/2}$. Undoing the weight restores the original separated exponential. Combining with the clover estimate above gives

$$
 \frac{N^9|\delta|}{g^4}\le
 C_{A,\theta} N^{10-2\theta c_* A/3}\log N
$$

for all sufficiently large $N$. For $A>15/c_*$ choose $\theta<1$ with $2\theta c_*A/3>10$. The improved temporal factor here uses $|m|/b\to0$ and is claimed only at the crossover scale.

### Spin seams and the physical thermal parity trace

All sixteen spin structures share the same box occupancy and gap event constructed above, because the flat sign connections are coboundaries on each nonwrapping localization box. Here use that common occupancy event for every spin, with probability leakage at most $\eta$ in each absolute vacuum law. There is positive Haar measure of good fields when $\eta<1$, as follows first from the antiperiodic thermal law, so every absolute vacuum normalizer is nonzero. Assume the PR 75 mass interval, hence $0<b\le16$ when $m+u>0$ and $\|H_\sigma\|\le16$ for $H_\sigma=\gamma_5D_{W,\sigma}$. On the common event the squared singular spectra lie in $[b^2,16^2]$ and every oriented Pfaffian is positive. The logarithm on this interval, in the affine Chebyshev coordinate $y\in[-1,1]$, has nonconstant coefficients $2(-1)^{j+1}q^j/j$ for $q=(16-b)/(16+b)$. This follows by writing the affine positive coordinate as $(16+b)^2(1+2q\cos v+q^2)/4$, $y=\cos v$, and expanding the two conjugate scalar logarithms. At truncation degree $n=\lfloor (N-1)/2\rfloor$ the uniform error is bounded by $2q^{n+1}/[(n+1)(1-q)]$. The traces of the polynomial evaluated on $H_\sigma^2$ are independent of $\sigma$ because every closed path has at most $2n<N$ links and hence zero winding. Using one fourth of the trace and the $12N^4$ rows gives, for any two spin choices,

$$
 |\log(\mathrm{Pf}_\sigma/\mathrm{Pf}_{\sigma'})|
 \le D_N=\frac{12N^4q^{n+1}}{(n+1)(1-q)}
 \le\frac{384N^4}{Nb}\,e^{-Nb/16}.
$$

Indeed $n+1\ge N/2$, $\log q\le-2b/16$ and $1-q\ge b/16$. Write $Z_{\sigma,G}$ for the positive good-field vacuum integral. Absolute leakage and its sign imply

$$
 \frac{1-2\eta}{1-\eta} Z_{\sigma,G}\le Z_\sigma\le\frac1{1-\eta} Z_{\sigma,G}.
$$

For identical spatial spin signs the integrated temporal holonomy and the physical transfer identify the ratio of periodic to antiperiodic partitions with the ordinary thermal expectation of fermion parity. Thus the odd thermal probability satisfies

$$
 0\le p_{\rm odd}\le\tfrac12[1-(1-2\eta)e^{-D_N}]\le\eta+D_N/2.
$$

On $g_N^2=K_0/\log N$ the leakage is smaller than every negative power. If $p_{\rm odd}\ge cN^{-p}$ for fixed $c>0,p\ge0$ along the sequence in question, this implies

$$
 \limsup_{N\to\infty}\frac{N(m_N+c_*g_N^2)_+}{\log N}\le16(4+p).
$$

Indeed for $Nb>1$ the preceding inequality bounds $Nb/16+\log(Nb)$ above by $(4+p)\log N+O(1)$; the remaining cases are immediate. This is a necessary finite-regulator condition on the *entire physical parity sector*. Its use for a continuum thermal theory requires control of its normalized spin-partition ratios.
