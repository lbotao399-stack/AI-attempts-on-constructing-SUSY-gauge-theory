# The signed two-window estimate at positive running mass

Issue 149, B08.3.4. Independent calculation by OpenAI Codex for Li Botao on `4bd79ad`. The [fixed-mass result](positive_mass_temporal_spin_bound.md) already gives the inverse-period bound at all three physical cuts. The [two-window estimate](physical_wrong_spin_window.md) gives an explicit mass dependence for $m=h/\beta$, $h>0$, on the unrestricted physical vacuum. Here $3\mid N$, $t=N/3$, $M=\log(1+m)$ and $g^2=4/\beta=K_0/\log N$.

**Temporally weighted Wilson inverse.** With $L=\lfloor N/30\rfloor$ and $u=t,t\pm1$, the increasing arc has $A=u+L$ bonds. Its slope is $M$. Its complement has slope $-MA/(N-A)$, and $A\le3N/7$ eventually. The projected backward hop on the plus spin has norm at most $e^M$ and the projected forward hop on the minus spin has norm at most $e^{3M/4}$. The antiperiodic seam contributes a unitary sign. The spatial Wilson real part is nonnegative. Thus the similarity $D_f=e^fD_m e^{-f}$ obeys
$$
 \operatorname{Re}D_f\ \succeq\ [1+m-(1+m)^{3/4}]P_-
 \ \succeq\ \tfrac14 mP_-,
 \qquad P_-=(I-\gamma_0)/2 .
$$
The second inequality is the tangent bound $(1+m)^{3/4}\le1+3m/4$. Since $D_m$ is invertible, taking $w=D_f^{-1}P_-b$ gives $(m/4)\|P_-w\|^2\le\operatorname{Re}\langle w,P_-b\rangle\le\|P_-w\|\|P_-b\|$.

**Signed trace and normalization.** For an external spin state $\alpha$ of sign $\sigma$, let $\xi_{r,\alpha}$ be the spatial clover column on slice $r$, with site weight $N^{-3/2}$. The two weights give exactly the original spatial source average and sink sum. Each clover blade is anti-Hermitian, so the [worker's factor $-\sigma$ multiplying its row](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/projected_planes.hpp#L35-L69) gives $+\sigma$ multiplying the Hilbert pairing. Both columns belong to $P_-$ for the plus-spin electric square and the minus-spin magnetic square. The two gluino coordinates in a contraction are fixed at their marked times, including for electric clover leaves crossing a neighboring time bond. [Signed physical trace](positive_mass_signed_polarization_review.md)

Write $S$ for the sum of all plaquette defects $1-\operatorname{tr}_{\mathbf2}U_P/2$, and $Z_m(\beta)$ for the partition at stiffness $\beta$. In the positive vacuum, freezing the same mass on both sides,
$$
 \frac{\beta}{2}\mathbb E_{m,\beta}S
 \le \log\mathbb E_{m,\beta}e^{\beta S/2}
 =\log\frac{Z_m(\beta/2)}{Z_m(\beta)}\le CN^4 .
$$
The last estimate at $m=h/\beta$ follows from the [absolute pressure comparison](../signed_window/full_absolute_curvature_law.md), with the positive-mass Pfaffian orientation. For a fixed positive mass use its [fixed-mass pressure bound](../signed_window/physical_pfaffian_mass_pressure.md). Each orientation has $N^4$ translates and nonnegative defect. Each imaginary plaquette vector has square at most twice its defect. Consequently $\sum_{\alpha\ {\rm external\ spin\ states}}\mathbb E\|\xi_{r,\alpha}\|^2\le Cg^2$ uniformly in $r$, with $C$ bounded along $m=h/\beta$.

Let $G$ be either selected diagonal. Form the sum of source columns on $0,\ldots,L-1$ and the sum of sink columns on $u,\ldots,u+L-1$. Orthogonality of different gluino slices makes the expected squared norm of each sum at most $CLg^2$ after the external spin trace. The propagator inserts the factor $e^{M(u+v-s)}$ for sink $u+v$ and source $s$. Simultaneous translation gives the same integrated signed diagonal at their separation. Cauchy–Schwarz on the positive physical law and the compressed inverse bound give
$$
 \left|\sum_{\substack{0\le s,v<L\\\mathrm{source\ and\ sink\ slices}}}
   e^{M(u+v-s)}G(u+v-s)\right|\le 4CLg^2/m .
$$
Every separation lies between $3$ and $N/2$. For any positive spectral multiplier $x$, the product of the two window sums of $x^v$ and $x^{-s}$ is at least $L^2$ by Cauchy–Schwarz. Integration in the [physical positive transfer measure](ward_reflected_moment_bounds.md) bounds the left side below by $L^2e^{Mu}G(u)$. In particular
$$
 0\le G(u)\le \frac{4Cg^2}{mL}e^{-Mu}.
$$

**Cancellation of the reversed lags.** Use instead the periodic distance $d$ from time zero and its strictly increasing interior $J=\{1,\ldots,\lfloor N/2\rfloor-1\}$. Let $P$ project onto the minus spin on $J$. On each temporal bond the two projected real hopping forms have lower bounds given by minus the weighted mean of the squared endpoint norms. The weights in spin $\sigma$ are $e^{\sigma M(d(s+1)-d(s))}$. Each site residue is nonnegative because each weight is at most $e^M$. On $J$, both adjacent weights are $e^{-M}$ in minus spin. The same test with $w$ as above gives
$$
 \left\|P e^{Md}D_m^{-1}e^{-Md}P\right\|
 \le (e^M-e^{-M})^{-1}\le m^{-1}.
$$

For $r=e^{-M}\in(0,1)$, conjugate $P D_m^{-1}P$ by the unitary which multiplies slice $s\in J$ by $e^{is\theta}$. Average these conjugates with probability density $(1-r^2)/[2\pi(1-2r\cos\theta+r^2)]$ on $-\pi\le\theta\le\pi$. Its Fourier coefficient at the integer $k$ is $r^{|k|}$ by the two convergent geometric series. Thus the average multiplies the matrix block from $s$ to $v$ by $e^{-M|v-s|}$ and has norm at most $\|D_m^{-1}\|\le1/m$. Here $v-s$ is the ordinary difference of the two coordinates on $J$. Subtract this average from the displayed compressed inverse. Its fieldwise norm is at most $2/m$, and the multiplier on a block at displacement $u=v-s$ is exactly
$$
 e^{Mu}-e^{-M|u|}=
 \begin{cases}
 0,&u\le0,\\
 2\sinh(Mu),&u>0.
 \end{cases}
$$
Apply the difference to the same coherent sum of physical columns on both sides. Its integrated trace has absolute value at most $2C|J|g^2/m$. Each of the two contact lags $u=1,2$ contains at most $|J|$ pairs with absolute unweighted integrated contraction at most $Cg^2/m$. Removing them costs at most $C|J|g^2[2\sinh M+2\sinh(2M)]/m$, uniformly bounded by a constant times $|J|g^2/m$ on every bounded positive-mass interval where the cited plaquette bound holds. Each remaining coefficient is positive after the physical signed spin readout, with multiplicity $|J|-u$. Hence for fixed $0<b<1/2$ and $T=\lfloor bN\rfloor$, eventually
$$
 \sum_{\substack{3\le u\le T\\\mathrm{time\ separations}}}
            2\sinh(Mu)\,G(u)\le C_b g^2/m .
$$

**Integrated frequencies.** Multiply the original positive transition measure at gap three by $e^{3M}$, calling the resulting measure $\nu_3$. A transition at energy $E$ contributes $e^{-j(E-M)}\,d\nu_3(E)$ to $e^{M(3+j)}G(3+j)$. Thus the last bound integrates exactly the nonnegative kernel
$$
 \sum_{\substack{0\le j\le T-3\\\mathrm{time\ offsets}}}
       [1-e^{-2M(3+j)}]\,e^{-j(E-M)} .
$$
Take $m=h/\beta$ with fixed $h>0$ and $NM\to\infty$. For $E\le M$, every summand with $T/2\le j\le T-3$ is eventually at least $1/2$. For $0<E-M\le1$, set $n=1+\min(T-3,\lfloor1/(E-M)\rfloor)$. Each of the last $\lceil n/2\rceil$ offsets among $0,\ldots,n-1$ has $e^{-j(E-M)}\ge e^{-1}$ and $2(3+j)\ge n$. Since $1-e^{-Mn}\ge(1-e^{-1})\min(1,Mn)$ and $n\ge c_b\min(N,1/(E-M))$, the integral bound yields, eventually with $0<M<1$,
$$
 \begin{aligned}
 N\,\nu_3((-\infty,M])
 &+\int_{(M,2M]}\min\!\left(N,\frac1{E-M}\right)\,d\nu_3(E)\\
 &+\int_{(2M,M+1]}\frac{M}{(E-M)^2}\,d\nu_3(E)
 \le C_b\,\frac{g^2}{m}.
 \end{aligned}
$$
In the middle integral $M\min(N,1/(E-M))\ge1$ eventually. In the last integral this factor equals $M/(E-M)$. Both conclusions retain signed negative transition energies and use the same normalized gap-three measure.

**Centered derivative.** The same two-window arc and separation inequalities hold at $u=t\pm R$, $R=\lfloor N/60\rfloor$. In the positive transfer measure $d\nu_t(E)$ at $t$, the signed transition energy $E$ propagates each extra step by $e^{-E}$, so $G(t+j)=\int e^{-jE}\,d\nu_t(E)$. Averaging the bounds at $t\pm R$ gives
$$
 \int \cosh[R(E-M)]\,d\nu_t(E)\le \frac{4Cg^2}{mL}e^{-Mt}.
$$
For $R\ge1$, convexity of the exponential gives
$$
 |\sinh E-\sinh M|
 \le e^M(e^{|E-M|}-1)
 \le\frac{2e^M}{R}\cosh[R(E-M)] .
$$
The original centered difference $\partial G(t)=[G(t+1)-G(t-1)]/2$ therefore satisfies
$$
 |-\partial G(t)-\sinh M\,G(t)|\le \frac{8Ce^Mg^2}{mLR}e^{-Mt}.
$$
This controls the absolute derivative error at $m=h/\beta$. A relative spin ordering still requires the size of the dominant physical diagonal at the same cut.
