# A simple Ward zero on one mass-independent gauge event at logarithmic coupling

Wilson–Majorana B08.3, [issue 107][issue], input [8e2f17c5][input]. Use the November [transported mass calibration][qcd] and [same-partition marked reading][su5] with the original SU(2) adjoint Majorana Pfaffian, all four clover leaves and two independent gauge histories. At $N=3t$, $V=N^4$, $\beta=4\log N$, set $d=12/(25\beta)$. For every sufficiently large cutoff there is a single gauge-, center- and translation-invariant event $\mathcal A$, fixed as the bare mass varies over $[-2d,-d/2]$. Write $Z_{\mathcal A}$ for its signed partition and $P_{\mathcal A,\mathcal A},\widehat\delta_{\mathcal A,\mathcal A}$ for its two undivided determinants. With $a=1+m$, $f=a^{t-1}/(1+a^N)$, there are constants $C,c>0$ independent of cutoff such that throughout this interval
$$
 \frac{\widehat\delta_{\mathcal A,\mathcal A}}{Z_{\mathcal A}^2}
 \ge c d^5 f^2,\qquad
 \left|\partial_m\frac{P_{\mathcal A,\mathcal A}}
                         {\widehat\delta_{\mathcal A,\mathcal A}}-1\right|\le Cd .
$$
The lower endpoint numerator is negative and the upper endpoint numerator positive. The event can be chosen so its unique zero $m_*$ satisfies
$$
 m_*=-d=-\frac{12}{25\beta} .
$$
The event has original signed mass
$$
 \log(Z_{\mathcal A}/Z_N)
 =-3V\log N-\tfrac{81}{2}V\log\log N+O(V)
$$
uniformly on the whole search interval. These are restricted gauge integrals. The unrestricted signed endpoint and its score gate remain open.

## Magnetic clover at three clocks

Keep the constant Cartan flux in plane $(2,3)$ of the [two-event construction](ward_signed_anisotropic_neighborhoods.md), now with $\theta_N$ the nearest quantized flux angle to $12d$ and $B=2\sin\theta_N$. Keep the [eight-letter electric word](ward_running_cartan_fluctuations.md) $(0,1,0,0,1,0,0,0)$ in the direction-one link, at amplitude $d/10$, repeated $\lfloor(t-1)/8\rfloor$ times and padded by zeros in each identical block of length $t$. Its zero-momentum electric autocorrelation $X_1$ at both adjacent cuts is negative, with magnitude bounded above and below by positive constants times $d^2$.

On every direction-two link add the Cartan angle $v_j s_{x_1}$ at time $j$, where the spatial pattern $s_{x_1}$ repeats $(0,1,-1)$ exactly around the torus. Choose $v_j$ equal to a positive angle $v$ on the following time slices and zero elsewhere. In block $k=0,1,2$, retain slots $1+3r+k$ relative to its start, $0\le r<q=\lfloor(t-2)/3\rfloor$. Each slot lies between 1 and $t-2$. The additional spatial $12$ plaquettes see the three differences $1,-2,1$. Their four-leaf magnetic clover has spatial mean
$$
 J=\frac23(2\sin v-\sin(2v))
$$
on an occupied slice and zero elsewhere. The induced $02$ electric clover has zero mean, since the sines of either temporal link-angle increment sum to zero over $(0,1,-1)$. The added direction-two link is independent of the third spatial coordinate, so it preserves the $23$ plaquettes and their charged gap. The nonconstant clover modes have first spatial momentum $\pm2\pi/3$; there are no others.

At lags $t,t-1$ no two occupied slots match. At $t+1$ the first two transitions between consecutive blocks match $q$ slots each and the last matches $q-1$. The extra magnetic diagonal autocorrelation is therefore zero at $t,t-1$ and $J^2(3q-1)/(3t)$ at $t+1$. First choose the central pulse angle $v$ by
$$
 \frac{J^2(3q-1)}{3t B^2}=\lambda
 =\frac{[1-(1-d)^2][1-(1-d)^{2t}]}{(1-d)^2+(1-d)^{2t}} .
$$
Here $\lambda$ is the reciprocal of the [original asymmetry factor](ward_center_mass_cost.md) at the target mass. It satisfies $\lambda/d\to2$. Since $J/v^3\to2/3$ and $J$ increases near zero, this specifies one small $v$ bounded above and below by constants times $\sqrt d$. The Wilson action is $O(d)V$. Each clover has norm at most $C\sqrt d$.

## Cancellation in the magnetic slope with the electric slope retained

Write $f_{\rm rev}=a^{2t-1}/(1+a^N)$ and $\kappa=(a-a^{-1})/2$. For electric and magnetic correlations $X(j),Y(j)$ the zero spatial mode gives full spin readings $p_+=2(Y f_{\rm rev}-X f)$ and $p_-=2(Y f-X f_{\rm rev})$ at $j=t$, with electric–full readings $Q_+=-2Xf$, $Q_-=-2X f_{\rm rev}$. Insert the forward and reverse factors evaluated at $t\pm1$ before taking the centered derivative $\partial$. Here $Y(t-1)=Y(t)=B^2$, $Y(t+1)=B^2(1+\lambda)$ and $X(t\pm1)=X_1$. Distinct planes of the same type have zero trace in either rest-frame spin projection; the electric–magnetic traces vanish there as well. In orbit vacuum units the original identities $P=2(\partial p_+\partial Q_--\partial p_-\partial Q_+)$ and $\widehat\delta=-2(p_+\partial Q_-+p_-\partial Q_+)$ therefore give for the zero mode
$$
\begin{aligned}
 \frac{\widehat\delta}{8\kappa X_1 B^2}
   &=f^2-f_{\rm rev}^2,\\
 \frac{P}{8\kappa X_1 B^2}
   &=f^2(\kappa+\lambda a/2)+f_{\rm rev}^2(-\kappa+\lambda/(2a)),\\
 \frac{P}{\widehat\delta}
   &=\kappa+\frac{\lambda}{2}\frac{a+a^{2t-1}}{1-a^{2t}} .
\end{aligned}                                                       \tag{1}
$$
The quotient in (1) vanishes exactly at $m=-d$. Its derivative on the search interval is $1+O(d)$ and at least one: $\kappa'=(1+a^{-2})/2>1$, the remaining term is increasing, and $t^j a^{2t-j}$ tends to zero faster than any power of $d$ for fixed $j$. Since $\kappa<0$ and $X_1<0$, its denominator is at least $c d^5 f^2$ everywhere. The only nonzero spatial modes entering the marked anchor rows have $k_1=\pm2\pi/3$ and gluino energy bounded below independently of $N$ on this interval. Their correction to each clover reading at the three cuts is at most $C d e^{-c t}$.

## Uniform control of the divided rows on a complex mass disk

Tree-fix the representative to its anchor links. On the other $3V+1$ links allow an angular displacement of size at most $c d^5$ and a transverse displacement of radius $\eta=c d^5/\sqrt N$, for a fixed small $c>0$. As in the [charged Schur estimate](ward_signed_anisotropic_neighborhoods.md), the $23$ plaquette alone bounds the charged spatial Wilson form from below by $11d$ for all sufficiently large $N$. Subtracting a mass of magnitude $2d$ and conjugating by a cyclic temporal weight of tilt $3d$ leaves a charged inverse of operator norm $C/d$, since $2(e^{3d}-1)<7d$. Small complex mass perturbations of size $\epsilon d$ preserve this bound. At real masses the neutral reference has singular gap at least $|m|$ and the transverse perturbation $O(\eta)$ preserves a gap $c_0d$. The Pfaffian stays positive by interpolation from the Cartan representative in the original antiperiodic spin structure. At that representative the charged gap persists up to positive mass and the neutral antiperiodic inverse exists through mass zero.

For each real $m_c$ on the bracket take $|z-m_c|\le\epsilon d$ with one sufficiently small absolute $\epsilon>0$. Set $a=1+z$, $M=-\log a$. The neutral Wilson pole $E_{\rm f}(k,z)$ is analytic there and $\operatorname{Re}(E_{\rm f}-M)\ge0$ on a possibly smaller fixed-fraction disk, uniformly in spatial momentum $k$. Indeed write $y_i=1-\cos k_i$, $w$ for their sum over spatial axes, and use the [exact pole identity](finite_thermal_critical_mass.md)
$$
 4\sinh^2(E_{\rm f}/2)=
 \frac{z^2+2(1+z)w+2\sum_{\substack{i<j\\\mathrm{spatial\ axes}}}y_i y_j}
      {1+z+w}.
$$
On the disk the right side stays in an acute sector about the positive axis, with magnitude between constants times $d^2+|k|^2$. This follows by comparing numerator and denominator to their positive real values at $m_c$; their relative changes are at most $C\epsilon$. The principal square root and inverse hyperbolic sine give $\operatorname{Re}E_{\rm f}\ge c(d+|k|)$ and $|\operatorname{Im}E_{\rm f}|<1/2$ after shrinking $\epsilon$. The exact difference $\cosh E_{\rm f}-\cosh M$ has modulus at most $C|k|^2$ there and is at least $c|k|^2$ at the real center by the [Wilson dispersion](finite_thermal_negative_ward.md#pole-and-spatial-zero-mode). Its factorization as $2\sinh[(E_{\rm f}+M)/2]\sinh[(E_{\rm f}-M)/2]$ gives
$$
 |E_{\rm f}-M|\le C\frac{|k|^2}{d+|k|},
 \qquad (E_{\rm f}-M)(k,m_c)\ge c\frac{|k|^2}{d+|k|}.
$$
For the real lower bound use $E_{\rm f}+M\le C(d+|k|)$. Cauchy's estimate on a smaller concentric disk makes the change of $E_{\rm f}-M$ less than half the real lower bound; at $k=0$ equality holds identically. The pole numerators divided by $\sinh E_{\rm f}$ are uniformly bounded, the antiperiodic denominator has modulus at least $1-e^{-cNd}$, and the [zero-time contact](ward_signed_anisotropic_neighborhoods.md) is uniformly bounded by its analytic formula.

Conjugation by $|a|^{-\mathrm{dist}(j,j_0)}$ thus gives the full neutral block estimate from the Schur calculation, with $CN\eta^2/d=O(d^9)$. At cyclic distance $r$ the neutral correction costs $C d^9 |a|^r$, each mixed inverse block costs $C(\eta/d^2)|a|^r$ and the charged block costs $C d^{-1}e^{-3dr}+C(\eta/d^2)^2|a|^r$. A clover changes by at most $C d^5$. Multiplying the two endpoint norms gives, at each of the three cuts, absolute error $C d^{11/2}|f(z)|$ from the zero-mode answer, where $f(z)=a^{t-1}/(1+a^N)$. This includes the exponentially suppressed spatial modes. It also holds after summing the complete center fiber: the conditional Wilson probabilities are independent of $z$, a bad fundamental lift has probability at most $66N^{-21}$, and every lifted clover is bounded by $C\sqrt d$. These bounds also control each original centered row by taking both neighboring readings before subtraction.

The preceding estimates already imply a root in the whole saturated section by continuity of its real restricted rows, with strictly positive denominator throughout the bracket. To bound the derivative under the changing restricted gauge weight, use the following mass-independent refinement.

## Controlling mass differentiation in the restricted original partition

To tune the true root exactly, vary the magnetic excess $\lambda$ between its displayed central value minus $d^3$ and that value plus $d^3$, rebuilding only the direction-two anchor pulse. The positive angle $v$ varies in an interval of length $O(d^{5/2})$: $J$ has size $d^{3/2}$, $J'$ has size $d$ and $B^2$ has size $d^2$, so $\partial_v\lambda$ is bounded above and below by constants times $\sqrt d$. Each of the preceding disk and row estimates is uniform on this range.

Keep the **relative** off-tree link coordinates fixed while changing $v$. On each such configuration let $L(U,z)=\frac12\operatorname{Tr}D_z(U)^{-1}$, the logarithmic derivative of its oriented Pfaffian. For each real center $m_c$ in the bracket use disks of radius $R=\epsilon_1 d$ in the complex mass and pulse angle, centered at $m_c$ and the central pulse angle. Use the analytic continuation of link inverses in the Wilson matrix. Each link contains an exponential with coefficient $0,1$ or $-1$, so the change of the whole finite-range matrix in these variables has operator norm at most $C(|z-m_c|+|\Delta v|)$. The real singular gap therefore gives joint analyticity and $|L|\le CV/d$ on the bidisks. The pulse interval fits in the inner quarter disk. Cover the mass bracket by a fixed number of centers spaced at most $R/4$, with $R$ below the radii of the preceding pole comparison.

Bin the real bivariate Taylor coefficients in the two variables divided by $R$ (equivalently, multiply the unscaled coefficients by the corresponding powers of $R$). Use intervals of length $1/8$ for each coefficient through degree $\lceil C_1\log(V/d)\rceil$ in each variable. Each coefficient costs at most $CV/d$. On the two half-disks the sum of the errors from bins is at most $(1/8)(1-1/2)^{-2}=1/2$. Choosing $C_1$ large bounds the two discarded tails together by $1/2$ for any two fields. At most $\exp[C\log^3(V/d)]$ bins are needed. Choose the closure of the interior of one largest Haar-volume bin in relative coordinates. For each real pulse angle in the interval, move this same section to its corresponding anchor and saturate it under gauge transformations, translations and center changes. At that angle $L$ is invariant under all of them, including seam translation by the antiperiodic unitary. Any two fields in the saturated event have logarithmic derivatives differing by at most one on the mass half-disks. At each real center $m_c$ its restricted law is positive. Fix an admitted field $U'$ and factor $\operatorname{Pf}(C D_z(U'))/\operatorname{Pf}(C D_{m_c}(U'))$ out of the continuation of the restricted partition. Relative to the positive $m_c$ vacuum, the residual field weight is
$$
 \exp\left(\int_{m_c}^z [L(U,w)-L(U',w)]\,dw\right).
$$
On the half-disk its modulus is between $e^{-R}$ and $e^R$ and the absolute value of its phase is at most $R$. The normalized complex measure exists with total variation at most $e^{2R}/\cos R$. First sum all fundamental lifts at fixed adjoint field and average each row over temporal translations, then integrate each divided row in this normalized measure. Translation invariance of the event and weights preserves this operation also at complex mass. Their uniform errors in units of $f(z)$ remain $O(d^{11/2})$ on each half-disk.

The zero-mode undifferentiated and centered rows in these units are $O(d^2)$ and $O(d^3)$, including the asymmetric magnetic slope. The two-history numerator error in units of $Z_{\mathcal A}^2 f^2$ is consequently $O(d^{17/2})$, the denominator error $O(d^{15/2})$. In the same units the zero-mode denominator has modulus at least $c d^5$ throughout these disks since $|\kappa|\ge c d$ and $|1-a^{2t}|\ge1/2$. Dividing, using the $O(d)$ bound on (1), gives a uniform $O(d^{7/2})$ error in the physical restricted quotient. Cauchy's estimate on the inner disks gives $O(d^{5/2})$ for the error in its mass derivative. The disk cover leaves room for this estimate at every real mass in the bracket. Equation (1) and the mean value theorem give the unique simple real zero and the denominator margin for each chosen pulse angle. At the central angle the root differs from $-d$ by at most $Cd^{7/2}$. At $m=-d$ the two end angles have opposite signed quotients, since the change of (1) from zero is
$$
 \pm\frac{d^3}{2}\frac{a+a^{2t-1}}{1-a^{2t}},
$$
which dominates $Cd^{7/2}$.

For completeness the integral of the **saturated event indicator** is continuous in this pulse angle at each fixed cutoff. Relative link quaternions give semialgebraic charts: on the chosen cap the two transverse coordinates have squared radius at most $\sin^2\eta$, and the ratio of the axial coordinate to the positive scalar quaternion coordinate is bounded in magnitude by the tangent of the allowed Cartan angle. At a fixed expansion center the finite Taylor jets of $L$ are rational functions of the relative link entries. The largest bin is therefore semialgebraic, and replacing it by the closure of its interior loses only a Haar-null set, since a semialgebraic boundary has smaller dimension. For each fixed pulse angle, after tree fixing, gauge multiplication, center changes and translations are semialgebraic in the link and group entries. The projection theorem for semialgebraic sets gives the same property for the saturated compact event and for the saturation of the interior. The latter is open in full link space: rooted tree coordinates are the free vertex gauges and all off-tree coordinates. It is dense in the compact saturation by continuity. Its complement inside the saturation is consequently Haar-null. A point in this open saturation remains included for nearby pulse angles by continuity of re-fixing its links to the moved tree anchors, holding its residual gauge, translation and center choice fixed. A point outside the compact saturation remains outside by compactness of the gauge group and section. The indicators converge almost everywhere; the finite-lattice undivided marked polynomials are bounded, so dominated convergence proves the claimed continuity. The intermediate value theorem now gives a pulse angle with $m_*=-d$ exactly. Once chosen, its event is kept fixed throughout the real mass scan. In particular
$$
 \lim_{3\mid N,\,N\to\infty}\frac{\beta}{N}
 \log\frac{\widehat\delta_{\mathcal A,\mathcal A}(m_*)}{Z_{\mathcal A}(m_*)^2}
 =-\frac8{25}.
$$
In fact, at the calibrated mass,
$$
 \frac{\widehat\delta_{\mathcal A,\mathcal A}(m_*)}
      {Z_{\mathcal A}(m_*)^2 d^5 f(m_*)^2}\longrightarrow\frac{144}{25},\qquad
 \left.\partial_m\frac{P_{\mathcal A,\mathcal A}}
 {\widehat\delta_{\mathcal A,\mathcal A}}\right|_{m_*}
 =(1-d)^{-2}+O(d^{5/2}).
$$
For the first limit use $B^2/d^2\to576$, $X_1/d^2\to-1/800$ and $\kappa/d\to-1$ in (1). At $m_*$ the tuned excess differs from the central $\lambda$ by $O(d^{7/2})$, by the complex quotient error and the coefficient of $\lambda$ in (1), bounded away from zero. The derivative of (1) at that mass is $(1+a^{-2})/2+\lambda/2$ up to a superpolynomially small reverse-arc error. The central $\lambda$ equals $a^{-2}-1$ to the same precision. The derivative estimate now follows by Cauchy's bound above. The logarithmic rate follows since $t=N/3$ and $\beta\log(1-d)\to-12/25$. At the zero the undivided numerator derivative is the denominator times the quotient derivative, so it has the same rate in restricted vacuum units.

Finally the section's Haar factor per off-tree link is bounded on both sides by fixed multiples of $d^{15}/N$. Selecting the bin loses at most $\exp[C\log^3(V/d)]$ in volume; the rooted rotation net, center lifts and translations in the upper bound cost at most $e^{CV}$. The [uniform singular count](ward_signed_anisotropic_neighborhoods.md) gives a positive Pfaffian at least $e^{-CV}$ on the section. The Wilson weight there is at least $e^{-CV}$ since $\beta d=12/25$. The signed partition satisfies $\log Z_N=-(9/2)V\log\beta+O(V)$. This gives
$$
 \log(Z_{\mathcal A}/Z_N)
 =(3V+1)\log(d^{15}/N)+(9/2)V\log\beta+O(V),
$$
as claimed.

There is a physical observable that already detects the missing exterior at this exact zero. In restricted vacuum units the full positive-spin clover level at $t$ is
$$
 2[B^2 f_{\rm rev}-X(t) f]+O(d^{11/2} f),\qquad
 X(t)=\frac{4\lfloor(t-1)/8\rfloor}{t}\sin^2(d/10).
$$
It is negative with magnitude between fixed positive multiples of $d^2 f$ on the whole interval. The unrestricted value is nonnegative by the [positive thermal spin Gram](physical_cap_diagonal_comparison.md). At $m_*$ the signed positive-spin integral on $\mathcal A^c$ therefore exceeds the full one. The difference in original $Z_N$ units, divided by $(Z_{\mathcal A}/Z_N)d^2 f$, tends to $1/100$, since $X(t)/d^2\to1/200$. Thus this original spin reading requires a strict exterior correction even at the calibrated mass. The full Ward numerator on the same mass is exactly its contribution from $(\mathcal A\times\mathcal A)^c$.

Li Botao, human operator. OpenAI Codex, calculation. Internal OpenAI Codex reviewer transfer_review independently checked the spatial clover, integer counts, physical determinants, complex-mass comparison, joint coefficient partition, continuity of the saturated event, and derivative estimate. Internal OpenAI Codex reviewer scope_review separately checked the pole comparison, both normalization rates, the saturated-set argument and its unrestricted scope. [Exact replay](check_ward_running_magnetic_root.py)

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8e2f17c5
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
