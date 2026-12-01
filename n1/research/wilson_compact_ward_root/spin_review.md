# Independent spin traces for the ordered thermal timeslice Ward condition

OpenAI Codex. Use the charge matrix and unnormalized four-spinor traces of [PR 75 §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/41bcb5f/n1/research/team_20261124/b08/README.md) and the constant curvature covariance in [PR 76](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/eb2eda4/n1/research/wilson_thermal_mass_root/local_plaquette.md). Remove the weak-coupling factor $g^2$ and restore the canonical factor $N^4$ in each timeslice correlation. A centered temporal difference carries one extra $N$ and becomes $\partial_\rho$, with $\rho=t/N\in(0,1/2)$. First take $m=z/N$ for fixed real $z$. The source probe is $\chi=\chi^E+\chi^B$.

**Spin matrices.** For nonzero spatial momentum $x=2\pi n$, $n\in\mathbb Z^3$, rotate the spatial frame to $x=(0,0,q)$ with $q=|x|$. The periodic and antiperiodic scalar Green functions of masses $q$ and $E=(q^2+z^2)^{1/2}$ are

$$
G=\frac{e^{-q\rho}+e^{-q(1-\rho)}}{2q(1-e^{-q})},\qquad
H=\frac{e^{-E\rho}-e^{-E(1-\rho)}}{2E(1+e^{-E})}.
$$

Write $H_0$ for $H$ at $q=0$, with removable value $(1-2\rho)/4$ at $z=0$. Primes denote $\rho$ derivatives. In each pair $(0j,j3)$ with $j=1,2$, the curvature block per color and gluino at the opposite spatial momentum are

$$
\begin{pmatrix}-e&ih\\ih&e\end{pmatrix},\qquad e=q^2G,\quad h=qG',\qquad
Y=y\gamma_0+iv\gamma_3+zH\mathbf1,\quad y=-H',\quad v=qH.
$$

The other curvature rows vanish at separation. The mixed Fourier numerator is $-k_0q$, giving $iqG'$. For the source bivector $P_B=\gamma_r\gamma_s$, cyclicity and charge conjugation give $C^{-1}P_B^TC=-P_B$. Thus a sink matrix $P_A$ has traces $-\operatorname{tr}(P_A YP_B)$ and $-\operatorname{tr}(\gamma_0P_A YP_B)$. For $P=\gamma_0\gamma_j$, $Q=\gamma_j\gamma_3$, one has $P\gamma_0P=\gamma_0$, $Q\gamma_0Q=-\gamma_0$, and $P\gamma_3Q=Q\gamma_3P=-\gamma_0$. The second $\chi$ functional therefore gives $8(ey-hv)$ per pair per color. For $S_0$ replace $P_A$ by $P_A\gamma_0$. For $T_0$ the magnetic sink is zero and the electric sink is $\gamma_j$.

At spatial momentum zero the nonconstant time modes give color-traced electric covariance $-3$ per plane and zero magnetic covariance. The periodic time Fourier sum with the zero mode removed equals $-1$ per color away from contact. The toron adds $+1$ to each electric and magnetic plane: the color-traced curvature variance is $1/V$ per plane, and off-diagonal plane covariances vanish by symmetry. The combined zero-mode weights are $-2,+1$, respectively. Its gluino is $y_0\gamma_0+zH_0$, $y_0=-H_0'$.

**Projected correlations.** In the following table every momentum sum is over nonzero $x\in2\pi\mathbb Z^3$. Put $w=ey-hv$. Before taking time differences the traces are

$$
\begin{array}{c|cc}
 &\ell_1&\ell_2\\ \hline
\chi&-12zH_0&36y_0+48\sum_{x\ne0,\,\mathrm{momenta}}w\\
T_0&24y_0+24\sum_{x\ne0,\,\mathrm{momenta}}w&-24zH_0-24z\sum_{x\ne0,\,\mathrm{momenta}}eH\\
S_0&-12y_0&36zH_0+48z\sum_{x\ne0,\,\mathrm{momenta}}eH
\end{array}
$$

In $\ell_1 S_0$ the nonzero diagonal planes cancel and the mixed planes have opposite traces. In $\ell_2 S_0$ only the scalar propagator enters, with electric and magnetic diagonal traces $-4,+4$. Since $H_0''=z^2H_0$ and $(eH)'=-w$, the table yields $s_i=-z c_i$.

Here $G,H,y,y_0,H_0>0$ and $G'<0$. The identities $e'=qh$, $h'=qe$, $H''=(q^2+z^2)H$ give

$$
w>0,\qquad w'=2qh y-(2q^2+z^2)eH<0.
$$

Thus $c_2=36y_0+48\sum w>0$ and $\tau_1=-24z^2H_0+24\sum w'<0$. Also $\tau_2=z(24y_0+24\sum w)$ gives $|\tau_2|\le(2/3)|z|c_2$. The full continuum determinant in the project's convention satisfies

$$
c_1\tau_2-c_2\tau_1\ge c_2\left(16z^2H_0+24\sum_{x\ne0,\,\mathrm{momenta}}(-w')\right)>0.
$$

The lower bound is positive uniformly on every compact real $z$ interval. Consequently the ordered continuum mixing parameter is zero and the canonically scaled Ward mass equals $z$ for every real $z$. For a purely electric probe the corresponding $c_2$ and $\tau_1$ are $24y_0+24\sum w$ and $-24z^2H_0+24\sum[qhy-(q^2+z^2)eH]$. For a purely magnetic probe they are $12y_0+24\sum w$ and $24\sum[qhy-q^2eH]$. Both signs are again strict. At zero mass the full-probe toron contributions to $c_2$ are $-6,+6$ and cancel. The full zero-spatial-momentum contribution to $c_2$ equals $18$.

**First displacement on the finer mass scale.** Set $m=\zeta/N^4$ and $L_x=(|x|^4+\sum_{i,\,\mathrm{spatial\ axes}}x_i^4)/8$. At nonzero $x$ the separated Wilson scalar component, before spatial integration and multiplied by $N^3$, tends to $(\zeta+L_x)H$ at $z=0$. Its zero mode gives $\zeta H_0$. This follows by substituting into the exact temporal image formula in the local-plaquette review. Clifford grading makes $c_1,\tau_2,s_2$ see only the scalar propagator at all cutoffs, making their orders $N^{-7},N^{-8},N^{-8}$ after removing $g^2$. The scaled $N^5s_1$ tends to zero because the massless undifferentiated vector $S_0$ trace in the table is constant. Thus $s_1\tau_2$ is negligible after multiplication by $N^{13}$, while $N^9\delta$ tends to $-c_2\tau_1>0$. The $N^8s_2$ nonzero modes give $48\sum(\zeta+L_x)(eH)'$ and its zero mode gives $-18\zeta$. Consequently

$$
\lim_{N\to\infty}N^4\lim_{g\downarrow0}\mathfrak m_N(\zeta/N^4)
=\zeta+\frac{48}{c_2}\sum_{x\ne0,\,\mathrm{momenta}}L_x q^2[G(-H')-G'H],
\qquad c_2=18+48\sum_{x\ne0,\,\mathrm{momenta}}q^2[G(-H')-G'H].
$$

The shift is strictly positive. For convergence and the $\zeta$ derivative, the clover symbols at each nonzero spatial mode are finite combinations of periodic time differences and spatial sine multipliers on the scalar gauge inverse. Away from contact that inverse is an image sum of temporal exponentials. Canonically normalized differences cost fixed powers of $|x|$, uniformly times $e^{-c|x|}$ for $\rho$ on a compact subinterval. The Wilson scalar bounds from the separated local-plaquette calculation then dominate each product and its first mass-parameter derivative. The finite number of shifted contacts never reach $\rho=1/3$. The constant toron is included in the separate zero mode.

For $0<\rho\le1/4$ the massless weight $q^2[G(-H')-G'H]$ differs from $(q/2)e^{-2q\rho}$ by an exponentially summable function uniformly in $\rho$, also after multiplication by $L_x$. The spherical mean of $L_x$ at fixed $q$ is $q^4/5$. Three-dimensional Riemann sums give

$$
\lim_{\rho\downarrow0}\rho^4c_2=\frac9{2\pi^2},\qquad
\lim_{\rho\downarrow0}\rho^4\,
  \frac{48\sum_{x\ne0,\,\mathrm{momenta}} L_x q^2[G(-H')-G'H]}{c_2}
=\frac{7!}{5\,2^4\,3!}=\frac{21}{2}.
$$

These are weak-coupling-first estimates. They leave the interacting simultaneous running trajectory open.

**Separate electric and magnetic determinants.** For the electric source, $c_1^E=-24z(H_0+\sum eH)$ and the undifferentiated $T_0$ second projection equals this same expression. Thus $\tau_2^E=z c_2^E$. For the magnetic source $c_1^B=12zH_0+24z\sum eH$, and the $T_0$ second projection is zero. These identities use the diagonal scalar traces; for $T_0$ the electric sink and magnetic source have vanishing such trace. Inserting them into the two determinants gives

$$
\frac{\delta_E}{c_2^E}=\frac{\delta_B}{c_2^B}
=24\sum_{x\ne0,\,\mathrm{momenta}}(q^2eH-qhy)
=24\sum_{x\ne0,\,\mathrm{momenta}}q^2(q^2 G H-G'y)>0.
$$

The electric $z^2$ terms cancel at zero and at nonzero momenta. The individual $S_0$ first projections before differentiation are $-24y_0-24\sum(ey+hv)$ for the electric source and $12y_0+24\sum(ey+hv)$ for the magnetic one. The derivative $(ey+hv)'=-z^2 eH$ then gives $s_1^O=-z c_1^O$ for each source $O$. Its second projection gives $s_2^O=-z c_2^O$ separately by $(eH)'=-w$.

At the finer mass scale, denote the positive constant term in the ordered $N^4\mathfrak m$ by $\beta_O$. At $z=0$ the zero-mode parts of $c_2^E,c_2,c_2^B$ are respectively $12,18,6$. Each electric or magnetic scalar $S_0$ projection receives precisely one half of the nonzero-mode numerator of the full probe. Consequently

$$
\beta_E=\frac{24\sum_{x\ne0,\,\mathrm{momenta}} L_x w}{12+24\sum_{x\ne0,\,\mathrm{momenta}} w}
<\beta_\chi=\frac{48\sum_{x\ne0,\,\mathrm{momenta}}L_x w}{18+48\sum_{x\ne0,\,\mathrm{momenta}}w}
<\beta_B=\frac{24\sum_{x\ne0,\,\mathrm{momenta}} L_x w}{6+24\sum_{x\ne0,\,\mathrm{momenta}}w}.
$$

Thus the zeros for the three Ward projections are distinct in their $N^{-4}$ coefficients in this order of limits.
