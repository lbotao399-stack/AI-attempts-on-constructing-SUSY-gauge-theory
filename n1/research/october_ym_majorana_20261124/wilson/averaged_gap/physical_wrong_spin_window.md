# A forward time sum at positive running Wilson mass

Issue 149, Wilson–Majorana B08. Li Botao, human operator. OpenAI Codex calculation on `4bd79ad`. At period $3\mid N$, $g^2=4/\beta=K_0/\log N$ with fixed $K_0>0$. Let $m=h/\beta$ with fixed $h>0$, $M=\log(1+m)$, and let $G$ be either the plus-spin electric diagonal $G_{+,EE}$ or the minus-spin magnetic diagonal $G_{-,BB}$ of the original normalized Ward matrix. For each $0<b<1/2$ both satisfy
$$
 \sum_{\substack{3\le u\le\lfloor bN\rfloor\\\mathrm{time\ separations}}}
 2\sinh(Mu)G(u)\le C_b\frac{g^2}{m}.
 \tag{1}
$$
In particular $g^2/m=4/h$ on this family. The [fixed-mass sum](positive_mass_temporal_spin_bound.md) bounded the reverse-time contribution by an absolute geometric series. Its constant depended on the mass. Here the reverse-time contribution cancels on each field before gauge integration.

**Subtraction on the increasing time interval.** Set $J=\{1,\ldots,\lfloor N/2\rfloor-1\}$. The periodic distance from time zero, denoted by $f$, increases by one across each interior bond of $J$. With $D_m$ the original Wilson matrix and $P$ the projection onto spin minus on $J$, the [fieldwise edge-square estimate](positive_mass_signed_polarization_review.md) gives
$$
 \big\|Pe^{Mf}D_m^{-1}e^{-Mf}P\big\|\le(2\sinh M)^{-1},
 \qquad \|D_m^{-1}\|\le 1/m.
$$
For integer slice labels $v,s\in J$, multiply each time block of $PD_m^{-1}P$ by $e^{-M|v-s|}$. The resulting operator has norm at most $1/m$. Indeed, putting $r=e^{-M}$, the product of the two absolutely convergent geometric series in $re^{\pm i\theta}$ gives
$$
 r^{|v-s|}=\int_{-\pi}^{\pi}
 e^{i(v-s)\theta}\frac{1-r^2}{1-2r\cos\theta+r^2}\frac{d\theta}{2\pi}.
$$
The integrand conjugates $PD_m^{-1}P$ by the unitary multiplying slice $s$ by $e^{is\theta}$, with a positive probability weight. This acts on the inverse after its evaluation with the original antiperiodic seam. The difference of the two operators has time block
$$
 \big(e^{M(v-s)}-e^{-M|v-s|}\big)(PD_m^{-1}P)_{vs}
 =
 \begin{cases}
  0,&v\le s,\\
  2\sinh(M(v-s))(PD_m^{-1}P)_{vs},&v>s .
 \end{cases}
$$

For either selected diagonal, each spatial clover column $\xi_{s,\alpha}$ at time $s$ and external spin state $\alpha$ has internal spin minus. Include $N^{-3/2}$ at each end, giving the original averaged-source, summed-sink normalization by spatial translation. The original barred blade and external spin give sign $\sigma$ in its Hilbert pairing. The squared imaginary part of each plaquette is bounded by twice its Wilson defect. The [half-stiffness pressure bound](../signed_window/full_absolute_curvature_law.md) at the same mass on both sides gives an expected defect at most $C/\beta$ at each face. The positive-mass Pfaffian has positive orientation. Thus the sum over external spin states of the expected squared column norm is at most $Cg^2$ per slice. Stacking all columns on $J$ costs $C|J|g^2$ by orthogonality in the gluino time index.

Test the difference of operators on these stacks and take the signed real trace and the positive vacuum expectation. Its absolute value is at most $C|J|g^2[(2\sinh M)^{-1}+1/m]$. The two positive lags $u=1,2$ cost at most $2C|J|g^2[\sinh M+\sinh(2M)]/m$ by the ordinary inverse bound. For $u\ge3$ the [reflected physical measure](ward_reflected_moment_bounds.md) gives $G(u)\ge0$. Each such separation occurs $|J|-u$ times. Since $2\sinh M=1+m-(1+m)^{-1}\ge m$, division by $|J|-\lfloor bN\rfloor$ gives (1) for sufficiently large $N$, with constants bounded as $m\downarrow0$.

**Weight of low transfer energies.** Use the positive measure $\nu_3$ of signed transfer energies $E$ at lag three, multiplied by $e^{3M}$, so $e^{Mu}G(u)=\int e^{-(u-3)(E-M)}d\nu_3(E)$. With $T=\lfloor bN\rfloor$, (1) bounds the integral of
$$
 \sum_{\substack{0\le j\le T-3\\\mathrm{time\ offsets}}}
 [1-e^{-2M(3+j)}]e^{-j(E-M)}
$$
by $C_b g^2/m$. On this family $NM\to\infty$. For $E\le M$, the last half of the sum is at least $c_bN$. For $0<E-M\le1$, let $n=1+\min(T-3,\lfloor1/(E-M)\rfloor)$. On the last $\lceil n/2\rceil$ of its first $n$ offsets the exponential is at least $e^{-1}$ and $2(3+j)\ge n$. Since $1-e^{-Mn}\ge(1-e^{-1})\min(1,Mn)$, the sum is at least $c n\min(1,Mn)$. Thus
$$
 \begin{aligned}
 N\nu_3((-\infty,M])&
 +\int_{(M,2M]}\min\!\left(N,\frac1{E-M}\right)d\nu_3(E)\\
 &+\int_{(2M,M+1]}\frac{M}{(E-M)^2}\,d\nu_3(E)
 \le C_b\frac{g^2}{m}.
 \end{aligned}
 \tag{2}
$$

**At the original Ward cut.** Put $t=N/3$, $R=\lfloor N/60\rfloor$ and take $b=5/12$. On $[t-2R,t+2R]$ the factor $1-e^{-2Mu}$ is at least $1/2$ eventually. The tilted diagonal $e^{Mu}G(u)$ is convex as a positive superposition of exponentials. Averaging the symmetric $2R+1$ lags around each $u=t,t\pm R$ in (1) gives $e^{Mu}G(u)\le Cg^2/(mN)$. In the unscaled measure $\nu_t$ at $t$ the two outer bounds yield
$$
 \int \cosh[R(E-M)]\,d\nu_t(E)\le \frac{Cg^2}{mN}e^{-Mt}.
$$
The original centered difference $\partial G(t)=[G(t+1)-G(t-1)]/2$ inserts $-\sinh E$. Convexity gives $|\sinh E-\sinh M|\le e^M(e^{|E-M|}-1)\le 2e^M\cosh[R(E-M)]/R$. Consequently
$$
 0\le G(t)\le\frac{Cg^2}{mN}e^{-Mt},
 \qquad
 |{-\partial G(t)}-\sinh M\,G(t)|\le\frac{Ce^M g^2}{mN^2}e^{-Mt}.
$$
The sign of the two-history Ward numerator still requires a comparison with the dominant spin amplitudes. [Independent AI review](physical_wrong_spin_window_review.md)
