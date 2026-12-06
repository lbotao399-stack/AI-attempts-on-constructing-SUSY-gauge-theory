# An original signed Ward zero at fixed physical separation

Put $a=1/n$, $N=24n^8$ sites per axis and $t=n$. The separation of the original full-clover point-split Ward calibration is exactly one in physical units while the physical period $Na$ tends to infinity. For $0<g\le\exp[-\exp(N^5)]$, the original two-projection mass fit has a simple zero with
\[
 n^4 m_{\rm WI,n}(g)\longrightarrow -21/2 .
 \tag{F1}
\]
The convergence is uniform in this coupling domain. In any fixed compact interval of the scaled mass containing $-21/2$ in its interior, this is the only zero for all sufficiently large $n$. No statement about other mass regions is needed. On this root the signed separated gluino-source bounds and the sharp cubic angular coefficient survive. This is a mass calibration on an ultraweak trajectory with free limits in the stated source sector. The allowed coupling interval does not implement interacting physical gauge running.

## Which source results enter

The physical $S,T,\chi$ columns, spectator, ordering, thermal seam, both projections and common $3g^2$ signed normalization are the pinned original ones. The fit $s+zt'=b h$ uses the two rows $(1,\gamma_0)$; the fitted mass is $b$. We use the exact finite-volume mode formula (5) of the refinement, valid for $2\le t<N/2$, and the original six-column $C^1$ error estimate (5) of the simultaneous signed theorem. Their proofs sum fixed local point-split rows over $N^3$ spatial sites; changing the sink time from a fraction of $N$ to $t=n$ changes none of their polynomial counting or coefficient bounds. Our asymptotic evaluation below uses $t/N\to0$. [Original mass fit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/mass_root/separated_point_split_ward_mass.md), [exact spatial-mode reduction, equations (2)–(6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/mass_root/separated_ward_refinement.md), [uniform signed coefficient estimate, equation (5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/mass_root/simultaneous_signed_ward.md)

Take $\mu=n^4m$ in any fixed compact interval. For principal spatial momenta $q\in(2\pi/N)\mathbb Z^3$ modulo $2\pi$, set $a_j=1-\cos q_j$, $w=\sum a_j$, $u=1+m+w$. Use the original $M(q)$, the spatial magnetic clover numerator, and the exact quantities
\[
 \cosh E_g=1+w,\quad 2u(\cosh E_f-1)=(m+w)^2+\sum_j\sin^2q_j,\quad
 d=m+(w^2+\textstyle\sum a_j^2-m^2)/(2u).
\]
Let $\delta$ be the central unit-time difference. Write
\[
 H=-A\,\delta F-(\delta A)F,\qquad
 J=-(\delta^2 A)F-(\delta A)\delta F.
\]
For $q\ne0$, $A=M(q)\cosh((N/2-t)E_g)/(2\sinh E_g\sinh(NE_g/2))$. The fermion scalar sum is $F=\sinh((N/2-t)E_f)/(2u\sinh E_f\cosh(NE_f/2))$. The toron contributes $A(0)=1/N$ and $\delta A(0)=\delta^2 A(0)=0$. Denote a normalized spatial sum by brackets $[K]=N^{-3}\sum_q K(q)$. The toron-averaged $g\downarrow0$ columns have $h_\gamma=[H]$, $t'_\gamma=0$, $t'_1=[J]$, $s_\gamma=[dH]$, giving $b_0=[dH]/[H]$. The subscript $0$ denotes this weak-coupling column limit including the harmonic toron term.

## Uniform bounds and the spatial Riemann limit

Write $v=|q|$. On the principal cube $c v\le E_g\le C v$ and $E_f\ge c v$, while $u,u^{-1}$ and both energies are bounded. Near zero use the spatial sines in $E_f$. Away from zero, $w$ is bounded below and $|m|\to0$. The numerator satisfies $0\le M(q)\le C v^2$. For $q\ne0$ one has $Nv\ge2\pi$. Rewrite the bosonic hyperbolic ratios as sums of exponentials divided by $1-e^{-NE_g}$, which is bounded away from zero. The fermion ratios have denominator $1+e^{-NE_f}$. Since $N\ge4n$ and $t=n$, the exact central differences yield
\[
 \begin{split}
 |A|&\le C v e^{-cnv},\quad
 |\delta A|\le C v^2 e^{-cnv},\quad
 |\delta^2 A|\le C v^3 e^{-cnv},\\
 |F|&\le C e^{-cnv}/v,\qquad
 |\delta F|\le C e^{-cnv}.
 \end{split}
 \tag{F2}
\]
Here $\delta^2 A=\sinh^2(E_g) A$. In particular $|H|\le C v e^{-cnv}$ and $|J|\le C v^2 e^{-cnv}$. Also $n^4|d|\le C(1+(nv)^4)$ on the chosen $\mu$ interval.

For the mass derivative use $E_f=2\operatorname{arsinh}(\sqrt{(m+w)^2+|\sin q|^2}/(2\sqrt u))$, which gives $|\partial_m E_f|\le C$ for $q\ne0$. For $E=E_f$ the two exponentials in $F,\delta F$ are $e^{-nE}$ and $e^{-(N-n)E}$. A derivative of the reflected term, or of the thermal denominator, can cost $N$; use $N e^{-(N-2n)E}\le C/E$. Differentiating also $1/(u\sinh E)$ in $F$ gives
\[
 |\partial_m \delta F|\le C(1+n+1/v)e^{-cnv},\qquad
 |\partial_m F|\le C(v^{-2}+(1+n)v^{-1})e^{-cnv}.
\]
Consequently $|\partial_m H|\le C(1+(1+n)v)e^{-cnv}$. Direct differentiation gives $\partial_m d=1-m/u-(w^2+\sum a_j^2-m^2)/(2u^2)$, bounded on the whole cube. These bounds hold uniformly for $\mu$ in the chosen interval.

At $q=0$, $\delta F$ is the ratio $-\cosh((N/2-n)E_f)/(2u\cosh(NE_f/2))$. This quotient is bounded, including $m=0$. Its derivative in $m$ is $O(N)$ by differentiation of this bounded ratio (or of its two-exponential expression). At $q=0$, $E_f=|\log(1+m)|$; at $m=0$ the cosh ratio is even and smooth in $\log(1+m)$. Hence $H(0)=O(1/N)$, $\partial_m H(0)=O(1)$, $J(0)=0$ and $n^4d(0)=O(1)$. After the normalized spatial sum these terms and their needed scaled derivatives vanish in the limits below. This keeps the true harmonic mode with its own weight.

Set $\xi=nq$, $r=|\xi|$. On compact annuli $0<r_0\le r\le r_1$ the following limits are uniform in $\xi$ and $\mu$: $nE_g,nE_f\to r$, $n^2 M(q)\to2r^2$, $nA\to r e^{-r}$, $n^2\delta A\to-r^2e^{-r}$, $n^3\delta^2 A\to r^3e^{-r}$, $F/n\to e^{-r}/(2r)$, $\delta F\to-e^{-r}/2$. The thermal images vanish since $N/n\to\infty$. In particular
\[
 nH\to r e^{-2r},\qquad n^2J\to-r^2 e^{-2r},\qquad
 n^4 d\to \mu+(r^4+\textstyle\sum_j\xi_j^4)/8,\qquad \partial_m d\to1 .
 \tag{F3}
\]
The mesh in $\xi$ is $h=2\pi n/N\to0$, and $N^{-3}\sum=(2\pi n)^{-3}h^3\sum$. For each normalized sum below the nonzero scaled summands have bounds $C(1+r)^k e^{-cr}$ by (F2). For derivatives $\partial_\mu(nH)=n^{-3}\partial_m H$ has an additional $O(n^{-3})$ factor. The number of grid points in a radial ball of radius $R$ times $h^3$ is at most $(2R+h)^3$. Thus the contribution outside a fixed large ball tends to zero uniformly by summing shells, and the contribution of a ball of radius $\delta$ about zero is $O((2\delta+h)^3)$ uniformly. The annular sums converge by (F3). This proves the claimed Riemann limits and locally uniform first derivatives of $n^4b_0$ in $\mu$ without an assumption on a moving torus aspect ratio.

The radial integral $\int_0^\infty r^k e^{-2r}dr=k!/2^{k+1}$ and the spherical average $\sum_{j=1}^3\langle\omega_j^4\rangle=3/5$ give
\[
 n^4h_\gamma\to\frac3{16\pi^2},\qquad
 n^5 t'_1\to-\frac3{8\pi^2},\qquad
 n^4 b_0(\mu/n^4)\to\mu+\frac{21}{2},\qquad b_0'(\mu/n^4)\to1.
 \tag{F4}
\]
Indeed each coordinate of a uniform direction on $S^2$ is uniform on $[-1,1]$. The constant shift is $(1+3/5)(7!/2^8)/(8\cdot 3!/2^4)=21/2$. The scaled mass derivative in (F4) uses $\partial_\mu(n^4d)=\partial_m d$. The determinant of the two fit columns consequently satisfies $n^9\det[t',h]\to-9/(128\pi^4)$, uniformly on compact $\mu$ intervals.

## Returning to the original signed ensemble

The pinned $C^1$ estimates on the entire bare interval $|m|\le1/2592$ bound **each** of the six normalized column errors and its first $m$ derivative by $\exp(-N^5/4)$ for all large $N$ and all couplings in the stated range. This bound uses the same local clovers and split links at any time $2\le t<N/2$. The polynomial degree, number of tree paths, sum over the spatial sink, Haar comparison and thermal denominator in its proof are independent of where that time is placed. All limiting columns and their derivatives have at most polynomial size in $N$, including the scalar upper row: the free AP gap is $\ge c/N$ in the full bare cap, bounded trigonometric factors and at most polynomially many position sums occur, and mass differentiation costs one additional inverse. Thus the determinant and its first derivative have errors bounded by a polynomial times $\exp(-N^5/4)$. Since the reference determinant is bounded below in modulus by $c n^{-9}$ on compact $\mu$ intervals, the same holds on the original signed measure. Cramer's rule, including its differentiated quotient, transfers (F4) for the actual fitted $b$ with an error smaller than every inverse power of $n$. In particular the original fitted mass crosses zero with positive derivative throughout any preassigned fixed compact scaled interval for all sufficiently large $n$. The endpoint signs and intermediate value theorem give (F1) there. This transfers the original $3g^2$-normalized six columns and the full signed vacuum; no background-wise ratio or phase quench occurs.

At the zero $|m|\le Cn^{-4}$; this is eventually inside the bare cap but larger than the formerly stated $O(N^{-4})$ source-tensor window. The companion [signed tensor and negative-mass estimates](signed_tensor_mass_window.md) extends the undivided all-row comparison to this mass using the central free AP gap on the whole cap. Its infinite free off-diagonal bound is $C|m|/(1+|j|)^2$ for lattice displacement $j$; its finite Fourier quadrature error is $C(1+|j|)/N$. For $d\le |j|/n\le H$ multiply by $n^3$ per physical propagator. The resulting difference from the infinite mass-zero free lattice contraction is $O_{d,H}(n^{-3}+n^{-4})=o(a^2)$. Finite ranks and the original full signed cofactor normalization then transfer the separated local cubic sharpness, the other fixed on-site Wick-polynomial rotation bounds and their stipulated thermal contact subtractions as in the [signed hierarchy](signed_ward_root.md). In particular all fixed separated compact cubic test tensors have an $O_F(a^2)$ angular defect. For the fixed non-hypercubic rotation and polarized bumps of the [separated coefficient calculation](free_wilson_separated.md), the defect is $a^2 c_F+o(a^2)$ with nonzero $c_F$. This calibrates the bare mass using a fixed physical Ward separation on that same sequence. Gauge running, the interacting supersymmetry Ward hierarchy and general counterterm matching remain unresolved.

## A single mass and mixing over a compact range of physical clocks

Use $t=\lfloor Tn\rfloor$ with $0<T_-\le T\le T_+<\infty$ and the **same** box, cutoff, gauge coupling, signed measure and spectator. In the proofs of (F2)–(F4) one may replace $n$ in the momentum and row rescalings by $t$, $\mu$ there by $\lambda=t^4m$, and the mesh by $2\pi t/N$. The uniform estimates use only $t\to\infty$, $N/t\to\infty$ and bounded $\lambda$. These conditions hold uniformly on the entire clock interval at the unit-clock root $m_n$. In particular, if the two equations are fitted at each of the other observation times while keeping the mass fixed, they read
\[
 n^4 b_{\lfloor Tn\rfloor}(m_n)
 \longrightarrow \tfrac{21}{2}(T^{-4}-1)
\]
uniformly. Thus the leading fitted-mass displacement at fixed physical separation is measurable at more than the calibration time.

One can also keep the **same mixing ratio** $z_n$ from the unit-clock calibration in every insertion. In the scalar $S$ entry of the exact matrix the summand is $AF(m-d)(\cosh E_f+\cosh E_g)$. On nonzero modes $|AF|\le C e^{-ct|q|}$ by (F2). The envelopes for $d$ give $t^7 s_1\to -9/(16\pi^2)$: the annular product $AF\to e^{-2r}/2$, the sum of coshes tends to two, and $t^4(d-m)$ tends to $(r^4+\sum_j\xi_j^4)/8$. Its angular average is $r^4/5$. The radial integral is $-(2\pi^2)^{-1}(6!/2^7)/5$. The mass row $h_1=[AFd]$ is $O(t^{-7})$. For the toron, $F(0)=O(N)$ by the AP formula uniformly in the mass cap: $\sinh(bE)/(\sinh E\cosh(NE/2))\le b$ for $b=N/2-t\ge0$, using $\sinh(bE)\le bE\cosh(bE)$ and $E\le\sinh E$. Thus $A(0)F(0)=O(1)$ and normalization by $N^{-3}$ makes its contributions negligible. The exponentially small six-column error transfers these conclusions. At $t=n$, $b=0$ and $z_n=-s_1/t'_1$, giving $n^2z_n\to-3/2$.

Keeping both $m_n$ and $z_n$ fixed, the original projected Ward residuals at the other times have the uniform limits
\[
 \begin{split}
 n^7(s_1+z_n t'_1)&\longrightarrow
     \frac9{16\pi^2}(T^{-5}-T^{-7}),\\
 n^8(s_\gamma+z_n t'_\gamma)&\longrightarrow
     \frac{63}{32\pi^2}(T^{-8}-T^{-4}).
 \end{split}
\]
For the second row use $t^8 [dH]\to(3/(16\pi^2))(\lambda+21/2)$ and $t'_\gamma=0$ in the weak-coupling matrix; the signed replacement error is smaller than every inverse power of $n$. With the existing $3g^2$ normalization and the dimension-five factor $a^{-5}$ for the spatially summed divergence–spectator correlator, the two residuals are respectively $O(a^2)$ and $O(a^3)$ over this compact interval. These rates concern the two original projections and this particular spectator. No choice of a new $z$ at the observation time is used in these residuals.

## Exact replay

Run the [fixed-clock verifier](verify_fixed_clock.py) with `python3 -I -B n1/research/november_d06_rotation_recovery_20261203/verify_fixed_clock.py`. It checks finite periodic and antiperiodic image formulas with rational exponential parameters, both centered differences, the exact Wilson dispersion and its mass derivative, the two limiting projection weights, the spherical and radial moments, and the opposite scaled signs at $-11$ and $-10$. The finite image check chooses its parameters directly; the symbolic dispersion check is independent. No full-lattice root computation is claimed. The analytic uniform bounds and return to the signed gauge measure are proved above.
