# A pointwise compact-source bound from the original signed pressure

Local research for Renko6626, Issue 301, Wilson–Majorana. OpenAI Codex pressure subagent, 3 December 2026. Equation (4) below applies pointwise to every real spatial profile, including profiles of zero spatial mean. It saves a logarithmic factor on the running cubes. The residual power of the cutoff leaves the physical Laplace budget open. Equations (10)–(11) give the exact price from homogeneous mass secants and a weak bound across those masses. At fixed positive bare mass, (13) controls the one-loop subtraction in physical units and leaves the difference between the homogeneous and smoothly filtered gauge-loop variances. On the signed strict subpole interval, (14) makes the analogous comparison with an explicit $O(\beta^2)$ loss and complete control of exceptional undivided coefficients.

## The finite local pressure identity

Keep periodic space, antiperiodic time, the full gauge integral, the Gauss projection, all hole sectors and the original oriented normalization. On a static real spatial profile $f_y$ use $X_h(y)=x e^{h f_y}$, $x=1+m>0$, on every slice. Write $B_h=W_s+X_h$ and $g_f(h)=\log Z_f(h)=\log\operatorname{Tr}T_h^{n}$, $n=N_t$. Put $S_1=\sum_y|f_y|$, $S_2=\sum_y f_y^2$, and $S_\infty=\max_y|f_y|$. The single-slice relative hole generator is $M_h=\mathrm d\Gamma(D_h^{\mathsf T})$, where
$$
D_h=B_h^{-1/2}X_h f B_h^{-1/2},\qquad Q_h=B_h^{-1/2}X_h f^2 B_h^{-1/2}.
$$
If $G_h^{1/2}L=U_hT_h^{1/2}$, set $A_h=U_h^*M_hU_h$, $\rho_h=T_h^n/Z_f(h)$, and $A_h^c=A_h-\operatorname{Tr}(\rho_h A_h)I$ on the support. For $0\le j<n$ define $C_j(h)=\operatorname{Tr}(T_h^{n-j} A_h^c T_h^j A_h^c)/Z_f(h)$. Differentiation in the original logarithmic site mass gives
$$
g_f''(h)=n\left[\sum_{j=0}^{n-1}C_j(h)+E_h\right],
$$
with the complete single-slice excess
$$
E_h=\operatorname{Tr}\rho_h\left\{
U_h^*\mathrm d\Gamma[(Q_h-D_h^2)^{\mathsf T}]U_h
+U_h^*M_h(I-U_hU_h^*)M_hU_h\right\}\ge0.
$$
This is the exact formula before using the native polar range. On every running cube ($\beta>0$), the Wilson link convolution has strictly positive Fourier eigenvalues on every spin, hence is injective with dense range on the reducing Gauss space. The remaining multiplication and shear factors and their inverses are bounded there at finite lattice size and finite real $h$, since $X_h>0$. Thus $U_h$ is unitary on that space, the second summand vanishes, and the first summand is precisely the local hole excess being subtracted. [Native polar-range proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/shaoyang-verified-evidence-20261126/C14/c14_original_spatial_current_contact.md#L5). In fact $Q_h-D_h^2=B_h^{-1/2}fX_h^{1/2}(I-X_h^{1/2}B_h^{-1}X_h^{1/2})X_h^{1/2}f B_h^{-1/2}\ge0$. The logarithmic-coordinate contact is included in this computation. At distinct times $C_j$ itself is the centered original log-mass reading.

The positive folded spectral formula makes $C_j=C_{n-j}$ nonnegative and decreasing for $0\le j\le n/2$. For $1\le d\le n/2$ and $D_n(d)=\min(n,2d+1)$,
$$
n D_n(d) C_d(h)\le g_f''(h). \tag{1}
$$
The first derivative is $n\operatorname{Tr}\rho_h A_h$. Since $X_h^{1/2} B_h^{-1}X_h^{1/2}\le I$, the trace on the six one-particle spin/color states per spatial site bounds the positive and negative hole generators. With $f_\pm=\max(\pm f,0)$ this gives $-6\sum_y f_-(y)\le g_f'(h)/n\le 6\sum_y f_+(y)$. Hence at arbitrary stiffness and finite spatial size, for every interval $I$ of the static profile tilt $h$,
$$
\int_I C_d(h)\,dh\le \frac{6 S_1}{D_n(d)}. \tag{2}
$$
For a fixed smooth compact $\phi$, $f_y=\phi(ay)$ and $d\sim s/a$, the right side has order $a^{-2}\|\phi\|_{L^1}/s$. No ambient spatial volume enters. The variable of integration is an inhomogeneous tilt, so (2) does not select $h=0$.

## Pointwise at the original mass

Take the isotropic original cube of side $N$, so $n=N$, $V_s=N^3$, $V=N^4$. Let $Z_o(u)$ and $Z_A(u)$ be the homogeneous partitions in log mass $u$ with original and fully antiperiodic spin seams. Put $\tau=\log x$ and keep the baseline spin price
$$
K=\log[Z_A(\tau)/Z_o(\tau)] .
$$
The conclusion is normalized by $Z_o(\tau)$. The homogeneous seam comparison gives $K\le C N^3$ on the closed cap and the running family. $K\ge0$ follows by changing each periodic normal parity trace to the ordinary trace of the corresponding positive homogeneous transfer power.

Suppose that on $|u-\tau|\le\rho$ the homogeneous pressures satisfy
$$
\left|V^{-1}\partial_u\log Z_\sigma(u)-p_*'(u)\right|\le\varepsilon,\quad
\sigma\in\{o,A\},\qquad \operatorname{Lip}p_*'\le L . \tag{3}
$$
Only the central $o$ slope and neighboring $A$ slopes are needed. For every $h>0$ with $h S_\infty\le\rho$,
$$
\boxed{
 C_d(0)\le
 \frac{2e}{N D_N(d)}
 \left[\frac{1+K}{h}+2\varepsilon N S_1+\frac{L}{2}\,N S_2 h\right]^2 .
} \tag{4}
$$
Every insertion in $C_d(0)$ is at the prescribed $\tau$. The tilts used to estimate its derivative do not choose a new trajectory.

**Fourier phase at the original seam.** For real $t,v$ put $X_t=x e^{t f}$. The one-particle relative middle factor for $t+iv$ is
$$
R=B_t^{-1/2}(W_s+X_t^{1/2}e^{ivf}X_t^{1/2})B_t^{-1/2}.
$$
The column with components $W_s^{1/2}B_t^{-1/2},\ X_t^{1/2}B_t^{-1/2}$ is an isometry. Thus $R$ is its compression of $\operatorname{diag}(I,e^{ivf})$. Its transpose and every exterior power are contractions. The complementary-minor identity uses these exterior powers, including zero and full degrees. The polar factorization gives $T_f(t+iv)=T_t^{1/2}J T_t^{1/2}$ for a contraction $J$ on the Gauss space. Schatten Hölder gives
$$
|Z_f(t+iv)|\le \|T_t^{1/2}J T_t^{1/2}\|_{S_N}^{N}
\le \operatorname{Tr}T_t^N=Z_f(t). \tag{5}
$$
The argument applies to the original polynomial continuation, including noncommuting $W_s,f$.

**Three spatial rotations.** For real $t$, choose one spatial axis as transfer time. A proper coordinate rotation carries the original charge form and scalar action to the rotated cube. A periodic normal spin gives the parity unitary $P=(-1)^F$ in the trace. Transverse seams enter the signed parallel transports. For the positive $X_t$ on slice $k$, its transfer $T_k=L^*G_kL\ge0$ uses the same mass-independent shear, convolution and Gauss factors. The coherent trace along that axis is $\operatorname{Tr}(P T_1\cdots T_N)$, with the fixed original normalization. Schatten Hölder gives
$$
|\operatorname{Tr}(P T_1\cdots T_N)|\le\prod_{k=1}^N [\operatorname{Tr}T_k^N]^{1/N}.
$$
Each ordinary trace repeats its chosen transverse mass slice throughout that axis and changes precisely the normal seam to AP. Apply this operation along each of the two remaining spatial axes. The resulting uniform mass runs through the choices $y$ and the original time seam remains AP. It follows that
$$
Z_f(t)\le \prod_y Z_A(\tau+t f_y)^{1/V_s}. \tag{6}
$$
No commutation of different slice transfers is used. A coordinate reversal in a proper axis rotation only permutes the choice of slices. All operations are on the original fine theory. In particular the local mass is scalar and its source never crosses a temporal link.

**The complex strip.** Translation invariance gives $\mu=g_f'(0)=(\sum_y f_y/V_s)\partial_\tau\log Z_o(\tau)$. The entire function $H(z)=e^{-\mu z}Z_f(z)/Z_f(0)$ has $H(0)=1,\ H'(0)=0,\ H''(0)=g_f''(0)$. Equation (5) bounds its modulus by one on the imaginary axis. Equations (3), (5) and (6) bound it on each line $\operatorname{Re}z=\pm h$ by
$$
\log|H(z)|\le K+2\varepsilon N S_1 h+(L/2)N S_2 h^2 .
$$
It is bounded throughout each closed strip since it is a finite exponential polynomial with real exponents. Apply the three-lines theorem separately on each side of the imaginary axis. For $|\operatorname{Re}z|\le h$, the upper bound becomes $|\operatorname{Re}z|[K/h+2\varepsilon NS_1+(L/2)N S_2 h]$. On the circle $|z|=r$, where $r=[(1+K)/h+2\varepsilon NS_1+(L/2)N S_2h]^{-1}\le h$, the logarithm of the modulus is therefore at most one. Cauchy gives $g_f''(0)\le2e/r^2$, and (1) proves (4).

## Actual rates and physical units

On the full $|m|\le1/2592$ cap, $\beta=4\log N$, $3\mid N$, $N$ sufficiently large, the finite original signed slope satisfies (3) for $p_*(u)=F(e^u-1)$, where $F$ is the free Wilson log pressure. Its curvature $L$ is bounded. On a fixed neighborhood of the cap the error is $\varepsilon_o\le C(\beta^{-1/8}+\sqrt{1/N+\log(2+\beta)/N^4})$. The per-site homogeneous pressures in the two spin structures differ by at most $C/N$ throughout a slightly enlarged cap, by the interpolation of the three wrapping spatial bond sets. Both pressures are convex in $u$. Sandwich the $A$ slope between forward and backward secants of the $o$ pressure with an extra $2C/(N\delta)$. Comparing those slopes to $p_*'$ costs $\varepsilon_o+L\delta$. Take $\delta=N^{-1/2}$ and shrink the neighborhood by that amount. This proves (3) with $\varepsilon\le\varepsilon_o+C N^{-1/2}$.

On $|m|\le M/\beta$, with fixed $M$, the original finite tangent permits $p_*(u)=A(e^u-1)$ and $\varepsilon_o\le C_M\beta^{-1/2}(1+\log\beta)$ on a slightly wider band. Choosing $\delta\asymp1/\beta$ in the fully AP slope comparison costs $O(\beta/N+1/\beta)$. Here $\rho\asymp1/\beta$. The earlier homogeneous second derivative bound at this rate is credited below. Equation (4) transfers the saving to every spatial profile.

Fix the physical cubic period $\ell=Na$ and a real smooth spatial test $\phi$ compactly supported inside the cube. Take $f_y=\phi(ay)$ and a separation with both physical cyclic arcs at least $s>0$, relabeling the shorter as $ad$. Then $S_1,S_2=O_\phi(a^{-3})$, $D_N(d)\gtrsim s/a$, and $h=N^{-1/2}$ is admissible in both mass domains for sufficiently fine cutoff. Inserting these bounds in (4) gives
$$
\begin{split}
C_d(0)&\le C_{\ell,s,\phi}\,[a^{-6}\beta^{-1/4}+a^{-5}],\\
C_d(0)&\le C_{\ell,s,\phi,M}\,[a^{-6}(1+\log\beta)^2/\beta+a^{-5}]
\end{split}
$$
on the full cap and the shrinking band respectively. In the second estimate the central mass may be a prescribed member of that band. Temporal quadrature contributes $a$ per time sum, so disjoint temporal smears pay their physical $L^1$ norms. The spatial sum $A_\phi$ has no $a^3$ prefactor in these units. If a specified mass-coordinate normalization multiplies $A_\phi$, its square multiplies the covariance.

This proves $C_d(0)=o(a^{-6})$ at fixed $\ell,s,\phi$ on the stated running cubes. It does not prove the order-one Laplace bound or its physical-volume uniformity. Cubic pressure inputs on $\beta=4\log N$ do not construct the prescribed common physical Ward trajectory. For the positive folded measure, $C_d$ dominates the one-way Laplace transform at cutoff time $ad$. For a fixed physical $0<s\le\ell/2$ one can choose $d=\lfloor s/a\rfloor$ on fine lattices.

## Immutable inputs and finite evidence

- [Centered cyclic scalar and full local contact, 08bc3c13](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_scalar_susceptibility.md#L69-L124).
- [Spin cost, free pressure and signed finite slopes, 08bc3c13](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_thermal_pressure_limit.md#L11-L84).
- [Canonical mass factor and coherent normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) and [rotated all-AP trace](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_all_ap_reflection.md).
- [Periodic-normal parity and seam switches](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/754083e61b016004fcf2ecfa3fafdd1ecddb4b28/n1/research/openai_november_reproduction_20261201/majorana_elimination/buffered_averaged_reflection.md) and [earlier homogeneous tangent and second derivative](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_integrated_sea_zeros.md#L7-L64).
- [Later positive-sea mass-integrated two-loop susceptibility](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a087f7ffdfee59c18368c24a160109bbba025455/n1/research/openai_november_reproduction_20261201/majorana_elimination/endpoint_pressure_curvature_coefficient.md#L77-L103). Both marks there are globally integrated; equation (5) in that source gives convergence integrated on a fixed positive sea-mass interval.

Run **python3 -I -B check_pressure.py** in this directory. The replay below checks finite algebra only. The pinned scalar-susceptibility and later endpoint-curvature scripts also passed. This note has no new Lean formalization or independently reviewed physical theorem.

## A compact profile controlled by the homogeneous curvature on a small-seam window

With four AP seams, (6) has the same homogeneous partition on both sides at zero. The left and right logarithms agree at their point of contact, so
$$
g''_{f,A}(0;\tau)\le (S_2/V_s)\,\partial_\tau^2\log Z_A(\tau). \tag{7}
$$
This spatial domination uses the original scalar representation in each rotated normal. Positivity of a single temporal covariance matrix without these three additional axis comparisons does not imply (7).

Consider a *homogeneous mass* interval where $K(\tau)=O(N^{-j})$ for every fixed $j$, uniformly. For example, at $m\ge d_0>0$ the three positive-seam changes satisfy $K\le36e N^5(1+d_0)^{-N}$ if $Nd_0>1+d_0$. A separate negative spin window is stated with its exact mass restriction in the spin-seam input below. On these domains, the original $o$ hierarchy obeys
$$
g''_{f,o}(0;\tau)\le (S_2/V_s)\,\partial_\tau^2\log Z_A(\tau)+O(N^{-\infty}) .
\tag{8}
$$
Here $\phi$ has bounded supremum, and the meaning of the error is a bound of arbitrary negative power, with its own constant. To prove (8), take real logarithms of (6) at $h,-h$, add, and subtract twice the baseline. The finite-difference inequality has an extra $2K(\tau)/h^2$. Fourth derivatives of all logarithms on the required segment have polynomial growth in $N$. A direct bound follows from (5) and the global slope bound: for real $t$, $|Z_f(t+z)/Z_f(t)|\le e^{6NS_1|\operatorname{Re}z|}$. At radius $R=(12NS_1)^{-1}$ this is at most $e^{1/2}$. Cauchy bounds the Taylor tail on $|z|\le R/8$ by $e^{1/2}/7<1/2$, so the logarithm centered at $t$ has bounded modulus there and its fourth derivative costs $C(NS_1)^4$. The case $S_1=0$ is identically zero. The same argument with all AP seams and the homogeneous profile costs $C V^4$ in uniform log mass, multiplied by $f_y^4$ for the composition $\tau+h f_y$. With $|f_y|\le S_\infty=O(1)$, choose $h=N^{-p}$ with $p$ sufficiently large for any prescribed error order. Both Taylor remainders and $K/h^2$ have that order. This proves (8).

Integrate (1) and (8) in the unperturbed, homogeneous $\tau$ over a bounded interval $J$ in this small-seam domain. Since $0\le\partial_\tau\log Z_A\le 6V$,
$$
\int_J C_{d,o}(0;\tau)\,d\tau
\le \frac{S_2[\partial_\tau\log Z_A]_{\partial J}}{V_s N D_N(d)}
       + O(N^{-\infty})
\le \frac{6 S_2}{D_N(d)}+O(N^{-\infty}). \tag{9}
$$
This is an original-law local estimate along homogeneous masses, with no spatial tilt in the conclusion. In physical units its price remains $O(a^{-2})$ when $J$ has fixed length. Dividing by the width to pick a point in a shrinking interval would incur that additional inverse width and would not identify a prescribed Ward mass. Only (4), not (8), was established here throughout the unrestricted cap.

The bracket in (9) means the slope at the right endpoint minus that at the left. The sign of an individual spatial covariance is never used. [Spin-seam bounds and the negative interval, equation (5) and following paragraph](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/754083e61b016004fcf2ecfa3fafdd1ecddb4b28/n1/research/openai_november_reproduction_20261201/majorana_elimination/buffered_averaged_reflection.md).

## An exact homogeneous pressure secant and a weak bound in homogeneous mass

There is an alternative centering of the strip calculation which needs no input on any first derivative. Write $b_A=\log Z_A$, and, for an arbitrary $h>0$, set
$$
c=\frac{1}{2hV_s}\sum_y[b_A(\tau+h f_y)-b_A(\tau-h f_y)],\qquad
M_h=\frac1{2V_s}\sum_y[b_A(\tau+h f_y)+b_A(\tau-h f_y)-2b_A(\tau)] .
$$
Convexity gives $M_h\ge0$. With $c$ in place of $\mu$, both outer strip boundaries cost exactly the same upper bound $K+M_h$. The new $H''(0)=g''_f(0)+(g'_f(0)-c)^2$ bounds the desired curvature from above. Three-lines and Cauchy at radius $h/(1+K+M_h)$ give at every $x>0$
$$
C_{d,o}(0;\tau)\le\frac{2e(1+K+M_h)^2}{N D_N(d)h^2}. \tag{10}
$$
Consequently just the fully AP slope version of (3) gives (4) with $\varepsilon$ in place of $2\varepsilon$. The estimate using the physical mean above is still valid.

For $p_A=b_A/V$ put $m_*(\tau)=\sup_{r>0}(2r)^{-1}\int_{\tau-r}^{\tau+r}p_A''(u)\,du$. The symmetric second finite difference in $p_A$ is its curvature integrated against the tent of height $r=|h f_y|$. It is at most $2r^2 m_*(\tau)$. Hence $M_h\le Nh^2 S_2 m_*(\tau)$, and minimizing the resulting right side of (10) gives
$$
C_{d,o}(0;\tau)\le \frac{8e(1+K) S_2}{D_N(d)}\,m_*(\tau). \tag{11}
$$
If $S_2m_*=0$, take $h\to\infty$ in (10). Since $\int_{\mathbb R} p_A''\le6$, the elementary centered maximal inequality gives $|\{\tau:m_*(\tau)>u\}|\le18/u$. One proof selects disjoint witness intervals from a finite cover of each compact subset, with their triples covering that subset, and then exhausts the open exceptional set. Thus $C_{d,o}/(1+K)$ has a weak $L^1(d\tau)$ bound of size $144e\,S_2/D_N(d)$ across homogeneous masses. In the full cap $K=O(N^3)$ this gives $O_{\ell,s,\phi,\eta}(a^{-5})$ outside a set of log masses of length $\eta$. Where $K=O(1)$ it gives $O_{\ell,s,\phi,\eta}(a^{-2})$ outside that set. No inference about membership of the prescribed mass in this complement follows.

## Positive sea: the one-fermion-loop term in physical units

Let $J$ be compactly contained in $0<m<1/2592$. All constants in this subsection can depend on its positive lower mass and on a slightly larger positive interval. The original Pfaffian $p_m(U)$ is strictly positive on every gauge field by accretivity, and its original normalized gauge law is $\nu_m$. Keep the same periodic spatial and AP temporal seams. Define
$$
v_m=V^{-1}\operatorname{Var}_{\nu_m}(\partial_\tau\log p_m),\qquad
\mathcal{D}(f)=\sum_{y,\mu=1,2,3}|f_{y+e_\mu}-f_y|^2 .
$$
For $2\le d\le N/2$ and bounded sampled profiles on the cube, the following estimate holds:
$$
 C_{d,o}(f)\le \frac{C_J}{d}\left[\mathcal D(f)+\frac{S_2}{d^2}\right]
            +\frac{S_2 v_m}{d}+O(N^{-\infty}). \tag{12}
$$
Thus the first bracket has bounded physical units, controlled by $s^{-1}\|\nabla\phi\|_{L^2}^2+s^{-3}\|\phi\|_{L^2}^2$ up to bounded mesh errors for fixed positive physical separation. The coefficient multiplying $v_m$ is $O(a^{-2})$. The argument also yields the sharper covariance remainder (13) below which retains the local two-loop correlations already subtracted.

For the proof, denote by $H_j(f)=C_j(f)+\mathbf1_{j=0}E_f$ the full log-mass Hessian between times $0,j$ and static spatial profile $f$ at the homogeneous baseline. Direct differentiation in the positive sea gives $H_j=B_j+V_j$, with
$$
\begin{aligned}
L_i(f)&=(x/2)\operatorname{ReTr}(D_m^{-1}\Phi_i),\qquad V_j=\operatorname{Cov}_{\nu_m}(L_0(f),L_j(f)),\\
B_j&=\mathbf1_{j=0}(x/2)\mathbb E_{\nu_m}\operatorname{ReTr}(D_m^{-1}\Phi_0^{(2)})
 -(x^2/2)\mathbb E_{\nu_m}\operatorname{ReTr}(D_m^{-1}\Phi_0 D_m^{-1}\Phi_j).
\end{aligned}
$$
Here $\Phi_i$ multiplies by $f$ on slice $i$ and vanishes elsewhere, while $\Phi_i^{(2)}$ multiplies by $f^2$. The factor $1/2$ is the Majorana factor. This identity includes the log-coordinate contact on the original Berezin side and the full hole excess on the transfer side.

The homogeneous total curvature dominating (8) may be taken in the original spin structure on $J$. Indeed the positive-mass spin bound controls $|\log Z_A-\log Z_o|$ superpolynomially on a neighborhood of $J$. Symmetric finite differences and the same polynomial fourth-derivative bounds prove that the two homogeneous curvatures differ by $O(N^{-\infty})$. Therefore $\sum_j H_j(f)\le (S_2/V_s)\sum_j H_j(1)+O(N^{-\infty})$.

Take $D=\lfloor d/2\rfloor$ and a real nonnegative sequence $b$ of unit $\ell^2$ norm on the time circle, proportional to $\sin(\pi(i+1)/(D+1))$ on $0\le i<D$ and zero elsewhere. Its autocorrelation $w_j=\sum_i b_i b_{i+j}$ satisfies $0\le w_j\le1$, $w_0=1$ and $w_j=0$ for cyclic $|j|\ge D$. With the shortest representative $j$, $1-w_j=\frac12\|b-b(\cdot+j)\|_2^2\le\pi^2 j^2/[2(D+1)^2]$, by telescoping and the first Dirichlet eigenvector identity for $b$. In particular
$$
\sum_j w_j V_j=\operatorname{Var}_{\nu_m}\left(\sum_i b_i L_i(f)\right)\ge0 .
$$
The same-slice excess cancels *exactly* from $\sum_j(1-w_j)H_j(f)$. Nonnegativity and cyclic monotonicity bound this sum below by $2(d-D)C_d(f)$: the two oriented arcs with shortest distance between $D$ and $d$ contain at least $2(d-D)$ distinct sites, including the antipodal case.

It remains to compare $\sum_j w_j B_j(f)$ with the homogeneous single-loop sum multiplied by $S_2/V_s$. The two same-site log-mass contacts cancel by spatial translation and $w_0=1$. For the remaining term the common signed two-site coefficient $k(j,r)$ is the real trace of the product of the two original inverse blocks times $-x^2/2$, averaged on $\nu_m$. It includes the AP seam. Write $D_m=(4+m)I-H$ where $\|H\|\le4$: each axis combines complementary spin projections with a unitary nearest-neighbor transport and its adjoint. In the Neumann expansion the first $|(j,r)|_1$ powers cannot connect two sites at that periodic graph distance. Thus $\|(D_m^{-1})_{u,v}\|\le m^{-1}[4/(4+m)]^{\operatorname{dist}(u,v)}$. Accordingly $|k(j,r)|\le C_J q_J^{2(|j|+|r|_1)}$ for some $q_J<1$, uniformly in all gauge fields and periods. The fixed finite spin/color trace and $x^2/2$ are included in $C_J$.

In the homogeneous sum the profile coefficient at each displacement is $S_2$. In the filtered single loop it is $w_j\sum_y f_y f_{y+r}$. Their difference is bounded in magnitude by $S_2(1-w_j)+\frac12\sum_y |f_y-f_{y+r}|^2$. The second term is at most $|r|_1^2\mathcal D(f)/2$. Summing against the exponential yields a uniform error $C_J(\mathcal D(f)+S_2/D^2)$. On the other hand $(S_2/V_s)\sum_j V_j(1)=S_2 v_m$. The proof therefore gives the explicit stronger residual
$$
2(d-D) C_d(f)\le C_J[\mathcal D(f)+S_2/D^2]
  + S_2v_m-\operatorname{Var}_{\nu_m}\!\left(\sum_i b_i L_i(f)\right)
  +O(N^{-\infty}). \tag{13}
$$
Dropping the last variance proves (12). In particular the sufficient condition $v_m=O(a^2)$ from (12) is not necessary; short-time two-loop fluctuations can cancel in (13). For the positive same-sea theorem at a087f7f the mass-integrated information is $\int_J v_m\,d\tau=o(1/\beta)$, since $x$ stays bounded above and away from zero. Integrating (12) gives $O_{\ell,s,\phi,J}(1)+o(a^{-2}/\beta)$ on the actual running cubes. The negative tuned trajectory has neither this positivity splitting nor the positive bare mass gap in the Neumann resolvent. Near signed zeros the undivided multi-source coefficients must remain combined.

The residual in (13) has a precise momentum interpretation. Let $l_u=(x/2)\operatorname{ReTr}(D_m^{-1}P_u)$ be the local one-loop mark on the four-torus. The translation-invariant positive sea gives the nonnegative Fourier symbol
$$
G(k)=\sum_r e^{-ik\cdot r}\operatorname{Cov}_{\nu_m}(l_0,l_r),\qquad G(0)=v_m .
$$
Use the unnormalized discrete Fourier transform for $f,b$. The term subtracted from $S_2 v_m$ in (13) is $\sum_{k_0,\mathbf k}G(k_0,\mathbf k)|\widehat b(k_0)|^2|\widehat f(\mathbf k)|^2/V$, whose weights sum to $S_2$. Thus a uniform upper bound on **the difference** $G(0)-G(k)$ by $C_J\sum_\mu4\sin^2(k_\mu/2)$ implies the desired physical bound on this positive fixed-mass interval: Parseval prices the difference by $C_J[\mathcal D(f)+S_2\|\nabla b\|_2^2]$. This gives a concrete way for an ultraviolet contribution of order $\beta^{-2}$ to $G(0)$ to coexist with small physically separated correlations. The quadratic bound has not been proved here.

The replay now also evaluates two flat spatial Wilson histories with distinct allowed SU(2) temporal holonomies. It checks the connected two-mark derivative of the complete finite Majorana partition polynomial, the two-loop time-window covariance identity and the exact spatial-translation subtraction. This finite ensemble tests the algebra; it does not replace the gauge Haar integration in (12).

## Signed masses below the one-loop displacement on the regular tilings

There is an actual negative-through-zero extension of (13), with an explicit additional factor $\beta^2$ multiplying its first bracket. Use the donor's cubic period, $\beta=4\log N/K_0$ with $K_0>0$ fixed, a regular tiling $L\mid N$, $N/L$ even, $\sqrt\beta\le L\le2\sqrt\beta$, and $-b/\beta\le m\le0$ for fixed $0<b<b_{\rm pole}$. The untwisted construction also retains its admitted-period restrictions when intersecting this family. All terms in the conclusion are normalized by the original periodic-space/AP-time partition.

The original signed estimate at PR53 gives a common good event for every mass in the strip and every spin seam. On it the Pfaffian has positive orientation and the physical inverse norm is at most $C_b\beta$. For each seam, the exceptional vacuum and the complete *undivided* rank-$2j$ comasses cost $C_b(C_b\beta)^j e^{-c_b\beta^2}$ in that seam's own partition units. It also gives $|Z_{m,s}/Z_{m,s'}-1|\le C_b e^{-c_b\beta^2}$ throughout the strip, for any two seams. To obtain exact spatial and temporal translation invariance, intersect the good event with all its $N^4$ translates. The complement costs at most $N^4$ times the same bound, still $O(N^{-\infty})$ on this family, since the action and undivided comasses are invariant under a lattice translation with the associated seam rephasing. Denote the resulting positive conditional law on $G_*$ by $\nu_*$. This step avoids assuming that the fixed mesobox tiling is invariant under one fine lattice step.

At a prescribed homogeneous mass the original complete $H_j(f)$ differs from $\mathbb E_* B_j^{\rm field}(f)+\operatorname{Cov}_*(L_0(f),L_j(f))$ by $O(N^{-\infty})$. On $G_*$ this is ordinary finite mixed Pfaffian differentiation. On its complement bound the one- and two-mark undivided coefficients by the donor's $F_1,F_2$, including the same-site log contact, before any division by individual Pfaffians. Spatial sums and harmless powers of $\beta$ are dominated by the exceptional exponential. The conditional vacuum normalization differs from the original one by $O(N^{-\infty})$. The same reasoning applies to the integrated all-site curvature. Uniform small seam cost yields (8) and permits replacing its homogeneous curvature by the original one. At either mass endpoint the latter equality of curvatures follows by *inward one-sided* second differences on the strip with polynomial third derivative bounds. The $h$ tilts in (8) itself need only the baseline seam price and are well-defined for every positive $X_h$.

At a fixed physical separation $ad\ge s>0$, the donor’s slice-to-slice bound $\|P_0D^{-1}P_d\|\le C_b\beta e^{-c_b d/\beta}$ gives a direct original-law statement before pressure comparison: $C_{d,o}(f)=\operatorname{Cov}_*(L_0(f),L_d(f))+O(N^{-\infty})$. Indeed the single-fermion-loop trace is bounded by $C_b\beta^2 S_1 S_\infty e^{-2c_b d/\beta}$ on the good fields, while the complement was estimated with undivided sources. At fixed positive bare mass the same assertion holds for the true whole positive sea by the nearest-neighbor hop bound, with no exceptional split. Neither assertion suppresses a gauge-connected pair of fermion loops.

Here is a uniform physical-distance moment bound which avoids summing pointwise Combes–Thomas estimates over a ball of radius $\beta$. Write $D=D_m$, take the donor's fixed $\lambda$ and $R=I+\lambda D$. On unmarked configurations its form bound supplies $W+\lambda D_0^*D_0\ge b_1I/\beta$ with $b_1>b$. Since
$$
\operatorname{Re}(R^*D)=(1+2\lambda m)W+\lambda D_0^*D_0+(m+\lambda m^2)I,
$$
the strict margin, after retaining a sufficiently small fixed positive part of $W$, gives $\operatorname{Re}(R^*D)\ge H=\theta W+c_bI/\beta$. This is the four-dimensional covariant Wilson half-Laplacian. Consequently $D^{-1}=(R^*D)^{-1}R^*=H^{-1/2}JH^{-1/2}R^*$ for a contraction $J$. Hölder and the uniform bound on $R$ give $\|D^{-1}\|_{S_4}^4\le C\operatorname{Tr}H^{-4}$. The unitary-walk bound on the spatially and temporally periodic scalar return sums gives $V^{-1}\operatorname{Tr}e^{-t\theta W}\le C_\theta[(1+t)^{-2}+V^{-1}]$, also with the actual spin seam. Indeed the absolute trace of each parallel transport is at most the spin/color rank, and each one-dimensional scalar periodic Gaussian sum is bounded by $C[(1+t)^{-1/2}+N^{-1}]$. Integrate $t^3e^{-c_b t/\beta}/6$ against this trace to obtain
$$
V^{-1}\|D^{-1}\|_{S_4}^4\le C_b(\beta^2+\beta^4/V)\le C_b'\beta^2 .
$$
For the unitary periodic coordinate phase $U_\mu(y)=e^{2\pi i y_\mu/N}$ the nearest-neighbor stencil gives $\|[U_\mu,D]\|\le C/N$. Thus $\|[U_\mu,D^{-1}]\|_{\rm HS}\le C N^{-1}\|D^{-1}\|_{S_4}^2$. For the shortest representative $r_\mu$ of a displacement, $|r_\mu|\le(N/4)|e^{2\pi i r_\mu/N}-1|$. Taking the Hilbert–Schmidt trace of the commutator bounds, on every good field,
$$
\frac1V\sum_{y,z}\operatorname{dist}(y,z)^2
 \|(D^{-1})_{y,z}\|_{\rm HS}^2\le C_b\beta^2 .
$$
The product of forward and backward inverse blocks in the one-loop Hessian is bounded using Cauchy–Schwarz. Translation invariance of $\nu_*$ then gives $\sum_{j,r}(|j|^2+|r|_1^2)|k_*(j,r)|\le C_b\beta^2$. This is sufficient for the smooth subtraction in (13). With $D_t=\lfloor d/2\rfloor$, the resulting *signed-law* estimate is
$$
2(d-D_t)\, C_{d,o}(f)
 \le C_b\beta^2[\mathcal D(f)+ S_2/D_t^2]
   + S_2 v_*-\operatorname{Var}_*\!\left(\sum_i b_i L_i(f)\right)
   +O(N^{-\infty}),\quad
v_*=\frac{1}{V}\operatorname{Var}_*(\partial_\tau\log p_m). \tag{14}
$$
In particular all two-fermion-loop weights in this expression use the same translation-invariant positive conditional law; all exceptions were bounded in the original oriented denominator units. At fixed physical separation, the first term after division is $O_{\phi,s,b}(\beta^2)$. The residual weighted two-loop difference remains open. The strict subpole input cannot be continued to its boundary or the tuned propagating root by this argument.

[Signed comasses, common good set and all seam ratios, 548321c0, lines 3–17 and 46–54](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/548321c0d44bf166c895ad11d69bf25978425a54/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md). [Separated insertions and the strict propagation exclusion, same pin](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/548321c0d44bf166c895ad11d69bf25978425a54/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_separated_sources.md).
