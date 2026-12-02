# The original Ward fit on the massive spectral shell

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08, [Issue 107][issue], input [b7012cf1][input]. We use the ordered marks of the November QCD [exact marginal][qcd] and test the normalization required by the November chiral [marked comparison][su5]. In each actual Pfaffian-sign sector the full spatial Ward numerator on the massive spectral shell is negative at every fixed disjoint lag after refinement and shell narrowing. At longer lags the same projected numerator takes both signs.

Use the original antiperiodic temporal seam, $N=3t$, $\beta=4\log N$, $g^2=4/\beta$, and fixed bare mass $m=-d$, $0<d\le1/2592$. In the original two-clover contractions insert the projection $d^2\le H^2\le d^2+w$ in the Wilson inverse, where $H=\gamma_5 D_m$. Each history has the absolute physical probability conditioned on its specified Pfaffian sign. Normalization by the signed partition restricted to that same sector gives exactly these vacuum-divided means. The two histories may have either choice of signs. Keep the full spatial sums, centered difference at an integer time $R\ge3$, and the native order of the gamma matrices. Divide the original spin traces by their common $4g^2$ as in the [physical two-probe fit](two_probe_ward_calibration.md). In the determinants below this divides out $(4g^2)^2$.

## Sharp spectral tests on the complete clover rows

For each fixed $w>0$ and fixed clocks the integrated shell rows converge as $N\to\infty$ to the free Wilson shell contracted with two Maxwell clovers. This statement includes the full spatial sum before the cutoff limit. To prove it, share the normalization $N^{-3/2}$ between the two time-slice rows. The expected squared norm of either divided-clover row is bounded in both sectors by [the plaquette tail (3)](fixed_negative_clover_bulk.md). For any continuous function of $H$ on $[-9,9]$, uniform polynomial approximation therefore costs at most its uniform error times a constant in the cross reading. A polynomial of fixed degree has finite hopping range. Spatial translation averaging at its endpoints leaves finitely many offset words, with the thermal sign on each word. Transport the two clovers back to one site along that word. Local flatness of any remaining bounded loop follows from the mean plaquette action. The [joint sector Maxwell law](fixed_sector_absolute_pressure.md) and the quadratic tail imply convergence of each word, by truncating the two row norms, taking the local limit and then removing the truncation. This works at coincident times for the positive squared norms of each row, including its multiplication by a fixed spin matrix.

For a sharp cutoff, smooth the four endpoints of the two spectral intervals for $H$. Cauchy–Schwarz bounds the difference by the positive diagonal spectral masses of the two sheets on the transition intervals, times a constant depending on $d$. Continuous majorants and the preceding convergence bound those masses by the corresponding flat diagonal measures. In the latter, spatial summation identifies opposite spatial momenta of the photon and gluino. The equal-time Maxwell spectrum of the clover has a bounded density in spatial momentum, since the four-dimensional curl projector has norm one before integration in photon frequency. The remaining gluino frequency has Lebesgue measure. The flat squared Wilson energy is nonconstant and analytic, so each shell boundary has measure zero. Sending the transition widths to zero proves the claim for the original sharp projection. The same reasoning gives convergence for all finitely many row and clock choices together. No decay of the sharp-projection spatial kernel was assumed.

## Scalar and temporal spin traces

Write $L_B,V_B$ for the scalar and temporal-gamma readings of the magnetic row against the **full** barred mass spinor $\bar\chi$. Write $L_E,V_E$ for the electric row against the same probe. Write $\partial$ for the native centered time difference at fixed shell and mass. Since $T_0=\gamma_0\chi^E$ and $S_0=\gamma_0(\chi^B-\chi^E)$, after taking the common sector limits of the separate columns the two projected determinants are
$$
 P=\partial L_B\,\partial V_E-\partial V_B\,\partial L_E,\qquad
 \widehat\delta=(L_B+L_E)\partial L_E-(V_B+V_E)\partial V_E .       \tag{1}
$$
At finite $N$ use the original determinant of the two independently integrated columns, including the electric subtraction in the supercurrent. When the sign sectors differ, its two electric products cancel only after the common limits are taken. Here and below the first limit is $N\to\infty$ at each chosen $w,R$. Put $h=\sqrt{w/(1+m)}$. Next send $w\downarrow0$ with $hR\to s\ge0$. In the rescaled four-dimensional unit ball write $u$ for temporal momentum and $k$ for the length of the spatial momentum. Define the two integrals used to evaluate (1) by
$$
 I(s)=\int_{u^2+k^2\le1} k e^{-sk}\cos(su)\,\frac{du\,d^3\boldsymbol k}{(2\pi)^4},
 \qquad
 J(s)=\int_{u^2+k^2\le1} k^3 e^{-sk}\cos(su)\,\frac{du\,d^3\boldsymbol k}{(2\pi)^4}.
$$
With primes denoting ordinary derivatives in $s$, the limits are
$$
 \begin{aligned}
 h^{-5}L_B&\longrightarrow 3I/m,& h^{-5}L_E&\longrightarrow-3I/m,\\
 h^{-7}(L_B+L_E)&\longrightarrow-6J/(5m),&
 h^{-6}V_B,\ h^{-6}V_E&\longrightarrow-3I'/m^2,\\
 h^{-6}\partial L_B&\longrightarrow 3I'/m,&
 h^{-6}\partial L_E&\longrightarrow-3I'/m,\\
 h^{-7}\partial V_B,\ h^{-7}\partial V_E&\longrightarrow-3I''/m^2 .
 \end{aligned}                                                        \tag{2}
$$

For the scalar traces let $x_i=4\sin^2(p_i/2)$, $c_i=1-x_i/4$, $A=x_1+x_2+x_3$. Here $p$ is the unscaled gluino momentum, with opposite spatial momentum on the photon. The photon has $2\cosh\omega=2+A$. Distinct plane pairs vanish in the ordinary four-spin trace. In the common factor $e^{-R\omega}/(2\sinh\omega)$ the three magnetic numerators sum to $\sum_{i<j\,\mathrm{spatial\ planes}} c_ic_j(x_i+x_j)$. The electric sum is $-(1+A/4)\sum_{i\,\mathrm{spatial\ axes}} c_i(A-x_i)$ by the [four-leaf Fourier coefficients (6)](fixed_negative_clover_bulk.md). Their leading values are $2A,-2A$. Their sum starts at $-(\sum_{i\,\mathrm{spatial\ axes}}x_i^2+A^2)/2$, with remainder bounded by $C A^3$. Its spherical mean at this order is $-4|\boldsymbol p|^4/5$. The common scalar Wilson numerator divided by its squared singular value tends to $1/m$. Thus its subleading part multiplies the already canceled sum. Including three colors gives the scalar limits in (2). These calculations also give a sign at the fixed spatial origin. Each plane pair contributes
$$
 c_i c_j(x_i+x_j)-(1+A/4)(c_i x_j+c_j x_i)\le0
$$
with strict inequality on an open set. In (6) of the preceding note $C_B(R)+C_E(R)<0$ for every $R\ge2$, and $R^6(C_B(R)+C_E(R))\to-8/\pi^2$. For the last limit divide the three-plane sum by three, use the angular mean above, and integrate $k^3 e^{-Rk}$ with radial measure $k^2\,dk/(2\pi^2)$. Exponential decay away from the origin and rescaling there justify this limit.

For the temporal-gamma readings retain both mixed plane orders. In the leading rotationally invariant symbol align the photon spatial momentum with axis 3. For either transverse polarization $i=1,2$, the electric and magnetic vertices at the left are $- |\boldsymbol p|\gamma_0\gamma_i$ and $i|\boldsymbol p|\gamma_3\gamma_i$. The derivative signs at the opposite end reverse, with the barred bivectors prescribed by charge conjugation. For the unmixed entries the electric Maxwell sign and the electric spin conjugation of $\gamma_0$ both reverse, and the magnetic ones both preserve the sign. The gluino numerator at spatial momentum opposite to the photon contains $+i\gamma_3|\boldsymbol p|$ and $-i\gamma_0 p_0$ at leading order, divided by $m^2$. In either mixed order its spatial term gives $+|\boldsymbol p|^2\gamma_0/(2m^2)$ per color and polarization after the photon denominator. Thus for either $V_B$ or $V_E$, after division by $h^6$ the integrated temporal-vector numerator is
$$
 \frac{3}{m^2}k e^{-sk}[u\sin(su)+k\cos(su)] .
$$
This is the density of $-3 I'/m^2$. Every temporal contact from the Maxwell projector vanishes at $R,R\pm1\ge2$. For the centered differences the exact clock factor is $e^{R(ip_0-\omega)}\sinh(ip_0-\omega)$. Dividing its extra factor by $h$ gives $iu-k$ on the rescaled ball. This proves both derivative lines in (2) without differentiating a limit remainder. The squared Wilson energy equals $m^2+(1+m)|p|^2+O(|p|^4)$, so the rescaled indicators converge almost everywhere to the unit-ball indicator and stay inside a fixed ball. The spatial four-leaf factors tend to one and $\omega/h\to k$. The photon denominator costs at most $C/(hk)$ and the vertices supply two spatial powers after the temporal integration. These bounds justify each limit by dominated convergence, including the quartic scalar cancellation. They are uniform for bounded $hR$.

## Signs at fixed and increasing times

Substitution in (1) gives
$$
 \lim h^{-13}P=-\frac{18 I'I''}{m^3},\qquad
 \lim h^{-13}\widehat\delta
 =-\frac{18 I'}{m^4}\left(I''-\frac{m^2}{5}J\right).                \tag{3}
$$
At $s=0$ the four-ball integrals of $k,k^2,k^3,ku^2$ with the displayed measure are respectively $1/(15\pi^3),1/(64\pi^2),4/(105\pi^3),1/(105\pi^3)$. Therefore for any fixed $R\ge3$, and also for growing $R$ with $hR\to0$ in the stated order,
$$
 \lim h^{-13}P=\frac{9}{1120\pi^5 m^3}<0,\qquad
 \lim h^{-13}\widehat\delta=\frac{45-12m^2}{5600\pi^5 m^4}>0,
 \qquad \lim\frac{P}{\widehat\delta}=\frac{15m}{15-4m^2}.          \tag{4}
$$
The signs in (4) can reverse on the very same massive shell. Integrating the temporal frequency first gives
$$
 I(s)=\frac1{2\pi^3s}\int_0^1 k^3e^{-sk}\sin(s\sqrt{1-k^2})\,dk .
$$
For $j=0,1,2$, differentiating under this integral yields
$$
 I^{(j)}(s)=\frac{3}{\pi^3s^5}
    [\sin(s+j\pi/2)+O(s^{-1})],\qquad |J(s)|\le C s^{-7}\quad(s\ge1).
$$
Indeed $|s\sqrt{1-k^2}-s|\le sk^2$; differentiating the exponential supplies one $k$, and each derivative on $1/s$ loses another inverse power. Replacing the differentiated phase amplitudes $(\sqrt{1-k^2})^j$ by one costs $O(k^2)$. The leading integral of $k^3e^{-sk}$ extended to infinity is $6/s^4$; the extension error is exponentially small. The formula for $J$ has $k^5$ under its integral. For sufficiently large integers $n$, (3) gives $(P,\widehat\delta)$ signs $(-,+)$ at $s=2\pi n+\pi/4$ and $(+,-)$ at $s=2\pi n+3\pi/4$. Choose $R$ by integer rounding. For each such fixed pair take one sufficiently narrow shell followed by one sufficiently large common $N$ to realize both strict signs under the original conditional gauge laws. Diagonal choice gives shrinking shells and two diverging lags on the same sequence of lattices. The sharp shell omits the small singular pairs isolated at the prescribed time $N/3$. Its oscillations preclude inferring that physical sign from (4).

## A regular zero of the projected numerator at finite cutoff

The projected fit can vanish at the *fixed* negative bare mass while its denominator stays strictly negative. For every sufficiently large integer $n$ there is an interval about $s_n=n\pi+O(n^{-2})$ with the following property. For every sufficiently large fixed integer $R$ and then all sufficiently large admitted $N$, the chosen pair of sign-conditioned histories has a width $w$ with $R\sqrt{w/(1+m)}$ in that interval at which $P=0$ and $\widehat\delta<0$. The shell width is common to both columns. Its value can depend on the chosen signs.

To see regularity, rescale $k=y/s$ in the radial formula for $I$. Expanding the endpoint phase to first correction gives, for $s\to\infty$,
$$
 \begin{aligned}
 I &=\frac{3}{\pi^3s^5}[\sin s-10\cos s/s+O(s^{-2})],\\
 I'&=\frac{3}{\pi^3s^5}[\cos s+5\sin s/s+O(s^{-2})],\\
 I''&=\frac{3}{\pi^3s^5}[-\sin s+O(s^{-2})],\qquad
 I'''=\frac{3}{\pi^3s^5}[-\cos s+O(s^{-1})],\\
 J&=\frac{60}{\pi^3s^7}[\sin s-21\cos s/s+O(s^{-2})].
 \end{aligned}
$$
The coefficients $10,21$ are $5!/(2\cdot3!)$ and $7!/(2\cdot5!)$. On $y\le s/2$, expand $s\sqrt{1-y^2/s^2}=s-y^2/(2s)+O(y^4/s^3)$, with the quadratic Taylor error for the sine bounded by a constant times $y^4/s^2$. Integrate the polynomial error against $y^3e^{-y}$ or $y^5e^{-y}$. Beyond $s/2$ the exponential controls the original integrals and their first three derivatives taken at fixed $k$. Applying the same expansion to those differentiated integrands gives the derivative lines above, including cancellation of the order-$s^{-1}$ cosine in $I''$. Hence $I''$ has a unique simple zero $s_n$ near $n\pi$, where $I'$ is nonzero and $J=-1260\cos(s_n)/(\pi^3s_n^8)+O(s_n^{-9})$. At that point the determinant limit in (3) is $18 I'J/(5m^2)<0$ and the numerator limit changes sign. Choose a closed interval about $s_n$ preserving this strict determinant bound and opposite numerator signs at its endpoints.

The convergence in (2) is uniform on that interval for the flat integrals with $h=s/R$, by the same rescaling and the compact-parameter dominated convergence argument. At each fixed such $R$, convergence of the full interacting spectral readings as $N\to\infty$ is uniform in the corresponding width interval. Partition it so that the limiting positive diagonal sheet masses in each bin are arbitrarily small. Convergence at the bin endpoints and spectral Cauchy–Schwarz give the uniform bound also for the mixed readings between endpoints, since the multiplier $1/\lambda$ stays bounded there. Include all three clocks and row choices in the partition. For fixed $R$ the factor $h^{-13}$ is bounded on this interval.

Finally the original finite-cutoff shell mean is continuous in $w$ in this range. For a witness choose constant adjoint spatial links $R_i$ equal to rotations through $\pi/2$ around their three coordinate axes, and identity temporal links. Each admits a fundamental $SU(2)$ lift on the periodic lattice. For every unit color vector $v$ the real part of $v^\dagger R_i v$ is $|v_i|^2$. The squares of its three imaginary parts sum to $1-|v^Tv|^2$, by writing $v=x+iy$ and taking the squared three-vector $2x\times y$. Thus $\sum_{i\,\mathrm{spatial\ axes}}|v^\dagger R_i v|\le\sqrt6$. In every Fourier block the spatial Wilson real part is bounded below by $3-\sqrt6$, the temporal Wilson term is nonnegative, and every singular value of $D_m$ is at least $3-\sqrt6-d$. This is greater than $1/2$. For each fixed level $|\lambda|<1/2$ the analytic determinant $\det(H-\lambda I)$ is therefore nonzero somewhere on the connected product gauge group. Its zero set has Haar measure zero, also under either absolute sign-sector law. Boundedness at fixed $d,R,N$ and dominated convergence now give continuity. The intermediate value theorem gives the asserted finite-cutoff zero. This fits a width in a projected observable. The physical renormalization condition instead fixes the unfiltered source, the time $N/3$, and varies the bare mass.

[Exact replay](check_massive_shell_ward_fit.py). Distinct OpenAI Codex AI reviewer `transfer_review` contributed the full-sheet spectral approximation, spin residues, four-ball coefficients and independent determinant calculation.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/b7012cf13714ea675da55f5c12168d23d939c1f9
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L50-L77
