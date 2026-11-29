# A regular pulse-orbit zero and a neighboring denominator zero

Independent AI scientific review by OpenAI Codex for Li Botao, 29 November 2026. Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), B08.3, original Wilson–Majorana route, input `f3d6f009d18e08076d9400348438d0d96288755c`. The coordinating author proposed the three-pulse construction. I checked its four-leaf autocorrelations, signed spin traces, finite-period denominator and restriction to a positive-Haar event.

### Original clovers and spin traces

Let $N=3t\ge36$, $p=2\pi/3$, $s=1+\cos p=1/2$ and $\varepsilon=2^{-24}N^{-3}$. Use the [static magnetic plane](../ward_gram.md), with direction-two link angle increments $\arcsin[\varepsilon\sin(pj)]$ along $x_1=j$. In the temporal link angle take increments $\arcsin[\varepsilon v_i\sin(pj)]$ along $x_3=j$ on time slice $i$. Set the initial angle zero in each spatial cycle. The amplitudes are $v_0=v_{t+2}=1$, $v_{t-2}=r\in(0,1)$, with all others zero. The three increments in each spatial period sum to zero. Every link is Cartan; the two indicated plaquette planes are the only nontrivial ones. A global electric clover sign from the plane orientation occurs at both ends.

For a site at $x_3=j$, two of its four electric leaves have time label $i$ and two have label $i-1$. Their spatial sines in each pair are $\sin(pj)$ and $\sin(p(j-1))$. Hence the electric clover equals the static spatial clover profile times $(v_i+v_{i-1})/2$. The spatial mean square of the static profile is $s\varepsilon^2$. The three disjoint time doublets of $v_i+v_{i-1}$ begin at $0,t-2,t+2$. At lag $t-1$ only $(0,t-1)$ contributes, at lag $t+1$ only $(1,t+2)$ contributes and the lag-$t$ sum vanishes. Within and between the two late doublets all separations are at most five. Wrapped pairs have lag at least $N-t-3>t+1$. The respective electric autocorrelations, divided by $s\varepsilon^2$, are $r/(4N),0,1/(4N)$.

The distinct spatial Fourier supports eliminate mixed-plane terms after translation averaging. Cartan transport fixes the neutral color, so the inverse in the surviving terms is the [free thermal inverse with both images](../ward_gram.md). Take $a=2+m-\cos p$, $c=(a^2+1+\sin^2 p)/(2a)$, $E=\operatorname{arcosh}c$, $q=e^{-E}$, $y=q^{-1}-q$ and $d=2(a-c)$. For $0<u<N$ the sum and difference of the two projected scalar propagators $aJ_u-J_{u+1}$ and $aJ_u-J_{u-1}$ are $dJ_u$ and $V_u$, where
$$
 J_u=\frac{q^u-q^{N-u}}{ay(1+q^N)},\qquad
 V_u=\frac{q^u+q^{N-u}}{a(1+q^N)}.
$$
Write $A(J)=J_{t+1}-rJ_{t-1}$, $A(V)=V_{t+1}-rV_{t-1}$. The ordinary and $\gamma_0$ traces give the vacuum-divided, full-orbit rows
$$
 \begin{aligned}
 C&=2s\varepsilon^2(dJ_t,V_t),\\
 S+T&=s\varepsilon^2(-y^2J_t,-dV_t),\\
 T&=\frac{s\varepsilon^2}{4N}(-A(V),d A(J)).
 \end{aligned}
$$
Indeed the two magnetic centered differences are $V_{t+1}-V_{t-1}=-y^2J_t$ and $d(J_{t+1}-J_{t-1})=-dV_t$. The centered electric mixing trace reverses the first sign and retains the second, with the corresponding origin weight at each shifted sink. Its supercurrent cancels it identically. The lag-$t$ electric mass row vanishes.

For the ordered $P=S_2T_1-S_1T_2$ and $\widehat\delta=C_1T_2-C_2T_1$ this gives
$$
 \begin{aligned}
 P&=\frac{s^2\varepsilon^4d}{4N}
       [V_t A(V)+y^2 J_t A(J)],\\
 \widehat\delta&=\frac{2s^2\varepsilon^4}{4N}
       [V_t A(V)+d^2 J_t A(J)].
 \end{aligned}                                                   \tag{1}
$$
Both raw products have the additional factor of the squared oriented vacuum. The full free operator has singular floor at least $2\sqrt{1+m}/N$ on $|m|\le1/2592$. Each angle magnitude is at most $2\varepsilon$ by three-periodicity. Perturbing the two hopping directions thus costs at most $8\varepsilon$ throughout the free-to-witness interpolation. The vacuum is positive and the inverse norm is at most $N$ on the full cap, including the charged colors.

### Exact root and determinant

Put $X=q-r/q$, $Z=q^{-1}-rq$. The common factor $2s^2\varepsilon^4q^{2t}/[4Na^2(1+q^N)^2]$ in (1) leaves
$$
 \begin{aligned}
 P&:\quad d(X+q^{2t}Z),\\
 \widehat\delta&:\quad (1+\eta)X+(1-\eta)q^t(X+Z)+(1+\eta)q^{2t}Z,
 \qquad \eta=d^2/y^2 .
 \end{aligned}                                                    \tag{2}
$$
Here $d>0$, $y^2-d^2=4\sin^2p>0$ on the whole cap. The first line vanishes precisely at
$$
 r=R_t(m)=q^2\frac{1+q^{2t-2}}{1+q^{2t+2}}
         =\frac{\cosh((t-1)E)}{\cosh((t+1)E)} .
$$
At alignment $X=-q^{2t}Z$. The residual in the second line is then $(1-\eta)q^t(1-q^{2t})Z>0$. This proves the denominator sign with its actual ordered rows. The derivative $\partial_E\log R_t\le-2\tanh((t+1)E)<-1$. Also $c'=(1-7/(4a^2))/2>1/3$ and $\sinh E<4/3$ on the cap, giving $E'>1/4$. Since $q>1/3$, $-R_t'(m)>1/36$. In particular choosing $r=R_t(m_*)$ produces a simple root at any prescribed interior $m_*$. This fixes the field before taking its mass derivative.

For the **same relative pulse amplitude at all periods**, take $r=q_0^2$ with $q_0=q(0)=(8-\sqrt{39})/5<3/8$. Then $R_t(0)-q_0^2=q_0^{2t}(1-q_0^4)/(1+q_0^{2t+2})$. The preceding derivative bound and $36q_0^{2t}<1/2592$ give a unique numerator zero $0<m_N<36q_0^{2t}$. At $m=0$ we have $X=0$, $d=9/5$, $\eta=27/52$ exactly, so
$$
 0<N\frac{P(0)}{\widehat\delta(0)}
 =\frac{468N q_0^t}{5(25+79q_0^t)}
 <\frac{468}{125}Nq_0^t .                                      \tag{3}
$$

There is also a **genuine pole** within the same cap. For $0\le m\le1/2592$, $X'=-(1+r/q^2)q E'<-1/6$, $q\le q_0$, $0<Z<3$. Divide the second line of (2) by $1+\eta$. At $m=24q_0^t<1/2592$ it is at most $-4q_0^t+3q_0^t(1+q_0^t)<0$. At $m_N$ it is positive. Every intervening zero $\mu_N$ of $\widehat\delta$ has $P(\mu_N)\ne0$ by uniqueness. In particular a whole-cap nonvanishing estimate fails on this family. For the first such zero,
$$
 \lim_{t\to\infty}\frac{m_N}{q_0^{2t}}=\frac{208}{15},
 \qquad
 \lim_{t\to\infty}\frac{\mu_N}{q_0^t}=\frac{1040}{237}.
$$
Indeed $q(m)^t/q_0^t\to1$ uniformly for $0\le m\le24q_0^t$ since $tq_0^t\to0$ and $E'$ is bounded. Now use (2), $-X'(0)=2q_0 E'(0)$, $E'(0)=9/(5\sqrt{39})$, $Z(0)/[-X'(0)]=208/15$ and $(1-\eta(0))/(1+\eta(0))=25/79$.

### Positive-Haar restrictions of the original Wilson–Majorana law

Restrict each history independently to the same gauge- and translation-invariant neighborhood of this fundamental orbit. The original full thermal point-source row integrated there is exactly the full-orbit row integrated there. This follows by translating the gauge variable before integrating, with the antiperiodic seam transported together with the source and centered sinks. The two changes of variables are independent, so their ordered row products also agree. On the orbit itself each full-orbit row and the positive vacuum are constant. A terminal likelihood fixed at particular spatial or temporal sites need not retain this translation identity.

Uniformly over a sup-link chord tube of radius $\rho$ the Wilson perturbation is at most $16\rho$. If $\rho<1/(32N)$ then both inverses have norm at most $2N$ and their difference has norm at most $32N^2\rho$. The source and summed-sink maps have norms bounded by $12$ and $12N^{3/2}$, and their changes by $48\rho$ and $48N^{3/2}\rho$, from the [four-leaf and spin bounds](../physical_period/rotating_flux.md). Multiplying the two endpoints, inverse and four-spin trace, then applying the centered difference, gives $|X_{\rm row}|<2^{32}N^3$ and $|\Delta X_{\rm row}|<2^{55}N^5\rho$ for each complete row, also after the origin average. The error in either ordered product of (1) is less than $2^{90}N^8\rho$. Normalizing by the actual restricted positive vacuum measure preserves the same bounds. At $m=0$, (2) gives $\widehat\delta(0)>2^{-108}N^{-13}q_0^{3t}$ for the stated $\varepsilon$, since $Z(0)>1$, $1-\eta>1/4$, and $a(1+q_0^N)<5$. Thus taking
$$
 \rho=2^{-210}N^{-22}q_0^{4t}
$$
gives a positive-Haar event on each cutoff with normalized integrated determinant positive and $0<NP/\widehat\delta<5Nq_0^t$ at bare mass zero. Indeed either product error divided by the reference determinant is at most $2^{-12}q_0^t/N$; the ratio in (3) before multiplication by $N$ is between $q_0^t$ and $(468/125)q_0^t$.

At fixed $N$ the full-orbit reduced rows, their first mass derivatives, the positive vacuum and its logarithmic derivative are continuous on a compact neighborhood times the mass cap. Upon shrinking the tube their sup deviations from the orbit values tend to zero. For a normalized row derivative, the covariance with the log-vacuum derivative tends to zero by subtracting the constant orbit row. The resulting restricted numerator therefore converges in $C^1$ and the denominator uniformly. For sufficiently small radius the unique simple numerator zero persists in a small interval about $m_N$, with positive denominator there. Choose a mass strictly between $m_N$ and the first pole where the reference denominator is positive and use the strictly negative determinant at $24q_0^t$. Those two signs also persist after shrinking the tube, giving an additional pole of the restricted ratio. These conclusions survive further radius reductions in (3). A full-Haar integral still includes the complement of this restriction.

### The two mass scales with all center lifts

For the [all-center construction](../physical_period/pulse_orbit_mass.md) use its amplitude $\varepsilon=2^{-100N}$ and the same relative amplitude $r=q_0^2$. In units of $\varepsilon^4$ the center-integrated $P,\widehat\delta,\partial_mP$ differ from the fundamental values times the fourth power of the flat Wilson plaquette mean by at most $2^{-50}4^{-4t}/N$. This estimate uses the original Wilson probabilities of all the lifts and the [separated plaquette covariance](center_covariance.md). Their common fourth-power factor tends to one. Since $q_0>1/3$, the errors after division by $q_0^{4t}/N$ tend to zero.

At $m=\lambda q_0^{2t}$ take $\lambda$ in a compact interval about $208/15$. The calculation in (2) gives the following limit, uniform on that interval:
$$
 \frac{NP(\lambda q_0^{2t})}{\varepsilon^4 q_0^{4t}}
 \longrightarrow
 \frac{s^2 d(0)}{2a(0)^2}\,[X'(0)\lambda+Z(0)] .
$$
It also gives $N\partial_mP/(\varepsilon^4q_0^{2t})\to s^2 d(0)X'(0)/(2a(0)^2)<0$ there: differentiating the prefactor and the powers of $q$ introduces at most an additional factor proportional to $t$, and $tq_0^{2t}\to0$. Throughout this interval $N\widehat\delta/(\varepsilon^4q_0^{3t})\to s^2(1-\eta(0))Z(0)/(2a(0)^2)>0$. These conclusions survive the all-center error. At $m=\lambda q_0^t$ for $\lambda$ in a compact interval strictly inside $(0,\infty)$ one instead obtains
$$
 \begin{aligned}
 \frac{N\widehat\delta(\lambda q_0^t)}{\varepsilon^4q_0^{3t}}
 &\longrightarrow\frac{s^2}{2a(0)^2}
       [(1+\eta(0))X'(0)\lambda+(1-\eta(0))Z(0)],\\
 \frac{NP(\lambda q_0^t)}{\varepsilon^4q_0^{3t}}
 &\longrightarrow\frac{s^2d(0)}{2a(0)^2}X'(0)\lambda<0.
 \end{aligned}
$$
Taking such an interval about $1040/237$ therefore brackets a true pole also after center integration. Uniform convergence to a linear function of nonzero slope forces any interpolating zeros to tend to its unique limiting zero in the displayed rescaling.

For each cutoff choose a sufficiently small tube about the full orbit, now including all center lifts, giving additional errors in $\varepsilon^4$ units at most $4^{-4t}/N$ in the two products and the numerator derivative. This follows from compact continuity after group-averaging the Wilson-weighted raw rows and the Wilson weight separately. For all sufficiently large $N$, one and the same center-invariant open event for that $N$ then has a regular numerator zero, a distinct pole, and the limiting scales $208/15$ and $1040/237$ above. The signed integral over fields outside the event is unbounded by this argument.
