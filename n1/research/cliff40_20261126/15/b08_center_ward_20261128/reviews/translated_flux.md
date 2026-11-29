# Independent review of the translated flux orbit and its regular mass zero

Human operator Li Botao. Independent AI reviewer OpenAI Codex, scope_review, 29 November 2026 in Los Angeles. Original Wilson–Majorana B08.3, issue 149. The coordinating author proposed superposing the quantized magnetic flux and electric pulses in a single commuting field. I checked the signs and derive explicit Haar-positive neighborhoods with a unique regular Ward mass zero for the conditioned sea.

Take $3\mid N$, $N\ge36$, $t=N/3$, and $|m|\le1/2592$. Keep the [original quantized $12$ flux, spin matrices and seam](../cartan_fields.md) and additionally set $U_3(s)=\exp(-i\sigma_3\phi_s)$, with $s$ the time coordinate, $\phi_1=\varepsilon=1/(16N^2)$, $\phi_{t-2}=\sigma\varepsilon$ and all other angles zero, where $\sigma=\pm1$. Keep $U_0=I$. All links commute. The magnetic flux has $b=2\sin(2\pi/N^2)$ in the third color of the $12$ clover, with both spatial seams included. The only other nonzero plane is $03$. Its four-leaf clover has third-color component

$$
 e(s)=\sin\varepsilon\,[\mathbf1_{s=0}-\mathbf1_{s=2}
          +\sigma\mathbf1_{s=t-3}-\sigma\mathbf1_{s=t-1}] .
$$

Indeed its two sine increments are $\sin(\phi_{s+1}-\phi_s)$ and $\sin(\phi_s-\phi_{s-1})$. All positive ordinary differences of the four support sites lie in $\{2,t-5,t-3,t-1\}$. Differences wrapping the time seam are at least $N-(t-1)>t+1$. The uniform temporal-origin average of $e(s)e(s+u)$ thus vanishes for $u=t,t+1$ and equals $-\sigma\sin^2\varepsilon/N$ for $u=t-1$, from the single ordered pair $(0,t-1)$.

Adjoint transport fixes color three and its propagator is exactly the original free thermal propagator. The spatial sink sum selects zero spatial momentum. Write $a=1+m$ and use $G_+(u)=a^{N-u-1}/(1+a^N)$ and $G_-(u)=-a^{u-1}/(1+a^N)$ for $0<u<N$. Magnetic-electric cross terms vanish in both readout traces because each contains the three distinct spatial gamma labels once, with only temporal gamma factors and projections remaining. The magnetic amplitudes are $c_1=2b^2(G_++G_-)(t)$ and $c_2=2b^2(G_+-G_-)(t)$. The temporal average removes the electric contribution to both $c_i$. The two traces of the centered electric mixing row are $(G_+-G_-)(t-1)$ and $-(G_++G_-)(t-1)$ times the signed autocorrelation at $t-1$. The centered factor at the earlier slice and the overall Majorana contraction sign agree with the [independently derived electric traces](cartan_fields.md). The electric $S_0$ row equals minus its mixing row and the magnetic $S_0$ row equals $-L c_i$ with $L=(a-a^{-1})/2$. Consequently the translation-averaged rows satisfy $s_i=-L c_i-\tau_i$ and

$$
 \delta_*=\frac{4\sigma b^2\sin^2\varepsilon}{N}
   [G_+(t)G_+(t-1)+G_-(t)G_-(t-1)],\qquad
 P_*=L\delta_* .
$$

Here $\delta_*=c_1\tau_2-c_2\tau_1$ and $P_*=s_2\tau_1-s_1\tau_2$ are products of the separately averaged rows. There is no symmetrization factor $1/2$ in this single-orbit measure: both independent histories are drawn from the same law. Its action and Pfaffian are invariant under translations and vertex gauges. Translating the gauge field through the fixed thermal spin seam is implemented by the corresponding seam-sign change of spinor variables; the even spin-color dimension preserves the Pfaffian orientation. This also justifies averaging the point-probe rows in the invariant conditioned law below.

**Uniform sign margin.** On the static magnetic background, temporal Fourier decomposition bounds the smallest singular value by $2/N$ on every nonexceptional frequency; the exceptional odd-period $p_0=\pi$ has real part bounded below by $2+m$. The same estimate holds throughout a static interpolation from the identity. Adding the two spatial direction-three pulses costs at most $4\sin\varepsilon<1/(4N^2)$, so the entire pulse path is invertible, and its final minimum singular value exceeds $1/N$. The oriented Pfaffian is positive throughout the cap. Also $b\ge8/N^2$ and $\sin\varepsilon\ge1/(32N^2)$. On $|m|\le1/(2592N^2)$, $N|\log a|<1/4$, so both $|G_\pm(u)|\ge1/4$ for $0<u<N$. For the whole fixed cap $|\log a|\le1/2591$ gives $|G_\pm(u)|\ge e^{-2N/2591}/2$. Therefore

$$
 |\delta_*|\ge\frac{D_N}{32N^9},
 \qquad
 D_N=1\ \ (|m|\le1/(2592N^2)),\qquad
 D_N=e^{-4N/2591}\ \ (|m|\le1/2592).
$$

**Haar-positive thickening.** For either of these two closed mass intervals fix the corresponding constant $D_N$ and set $r=2^{-80}N^{-40}D_N^2$. Condition the original one-history Wilson–Majorana integral on the union of radius-$r$ sup-link quaternion-chord neighborhoods of every gauge transform and every spacetime translate of this witness. Take the two histories independently after conditioning. The event is open and invariant, and independent of $m$. The [Haar ball and spanning-tree calculation](endpoint_rate.md) gives probability Haar at least $(r^3/16)^{3N^4+1}$. The Wilson plaquette price on it is at most $2\pi^2+1/(128N)+24N^4r$: only the uniform magnetic flux and four electric layers contribute at the witness, and a plaquette varies by at most $4r$. The smallest singular value on it is at least $1/(2N)$, since the eight changed hopping terms have total norm at most $16r$. Continuous radial interpolation gives a positive Pfaffian throughout. In particular the normalized conditioned law is a genuine probability with the original bare Wilson and sea weights.

Write $X$ for any of the six reduced one-history rows, dividing out its own positive fieldwise Pfaffian, and $\Pi X$ for the full translation average. Under the invariant conditioned law $\langle X\rangle=\langle\Pi X\rangle$. Every member of the orbit has the same $\Pi X=X_*$. The [clover and resolvent estimates](endpoint_parts.md) give the following uniform bounds for the balls:

$$
 |\Pi X|,|X_*|\le2^{11}N^4,\qquad
 |\Pi X-X_*|\le2^{15}N^5r,\qquad
 |\partial_m X_*|\le2^{12}N^5.
$$

Indeed the two maps at a point have norm at most $12$ with variations at most $48r$; the summed sink uses $N^3$ terms and the spin trace a factor four. The inverse norms on the ball and witness are at most $2N$ and $N$, and their difference is at most $32N^2r$. For a mass derivative use $\partial_m D^{-1}=-D^{-2}$. The difference of the squared inverses is at most $96N^3r$, giving $|\partial_m\Pi X-\partial_m X_*|\le2^{17}N^6r$ by replacing the same three factors. Differentiating the conditioned probability also gives the covariance with $\partial_m\log P_m=\operatorname{Tr}D^{-1}/2$ of absolute value at most $12N^5$ for the logarithmic derivative. Subtracting the deterministic $X_*$ inside that covariance yields

$$
 |\partial_m\langle X\rangle-\partial_m X_*|\le2^{21}N^{10}r .
$$

All differentiations use the same open event, a compact integration space and the stated uniform matrix bounds. Define $\delta,P$ from the conditioned full row means in the same order as their orbit values. Expanding the two products and their derivatives gives

$$
 |\delta-\delta_*|,|P-P_*|\le2^{28}N^9r,\qquad
 |\partial_m(\delta-\delta_*)|,|\partial_m(P-P_*)|\le2^{35}N^{14}r .
$$

In particular $|\delta|\ge D_N/(64N^9)$ throughout and $|\partial_m\delta|\le2^{26}N^9$. For $|L|\le1$, $3/4<L'=(1+a^{-2})/2<2$, set $R=P-L\delta$. The product bounds give $|R|\le2^{29}N^9r$ and $|R'|\le2^{37}N^{14}r$. Dividing by the determinant and differentiating the quotient proves

$$
 \left|\frac{P}{\delta}-L\right|\le2^{35}N^{18}r/D_N
     =2^{-45}N^{-22}D_N,\qquad
 \left|\partial_m(P/\delta)-L'\right|
 \le2^{68}N^{36}r/D_N^2=2^{-12}N^{-4}.
$$

Thus the conditioned mass ratio is strictly increasing with derivative greater than $1/2$. At the opposite endpoints of each stated interval its signs agree with $L$, since $|L|\ge |m|/2$ there. The numerator has the additional fixed determinant sign $\sigma$. Each conditioned law has a unique simple root in its interval, with $|m_{\rm root}|\le2^{-44}N^{-22}D_N$ by the derivative bound and the value at zero. The polynomial-radius choice gives this on the shrinking interval; the exponentially smaller radius proves endpoint orientation and uniqueness throughout the original fixed cap. The conditioning restricts every link history to the specified neighborhood, however. Its complement in the original compact Wilson integral has no sign comparison here. Additional Map 1.5.0 credit is zero.

## A polynomial radius on the entire fixed mass cap

The magnetic Wilson operator also admits a time-slice estimate uniform through $m=0$. This yields a single larger tube for all masses:

$$
 r=2^{-400}N^{-40},\qquad |m|\le1/2592 .
$$

For the static magnetic field only, write $T_i$ for the spatial adjoint unitary shifts, $W_i=I-(T_i+T_i^\dagger)/2$, $S_i=(T_i-T_i^\dagger)/(2i)$, $W=\sum_i W_i$, $S=\sum_i\gamma_i S_i$ (both sums over the three spatial axes) and $B=a+W$. The commutator norm between powers $T_1^{\pm1}$ and $T_2^{\pm1}$ is at most $4\pi/N^2<13/N^2$ by the constant plaquette, including the spatial seams. The other directional pairs commute. At continuous temporal Fourier angle $p$ the squared Wilson matrix is exactly

$$
 D(p)^\dagger D(p)=(2B)^{1/2}(H-\cos p)(2B)^{1/2},\quad
 H=(2B)^{-1/2}(B^2+I+S^2+i[B,S])(2B)^{-1/2}.
$$

The temporal $\sin p$ terms cancel because the spatial Clifford sum anticommutes with $\gamma_0$. Setting $p=0$ proves $H\ge I$, irrespective of the physical seam used in Fourier inversion. Let $E=|\log a|$. Subtracting $2B\cosh E$ in the middle expression before conjugation gives $W^2+(a-a^{-1})W+S^2+i[B,S]$. Here $S_i^2=2W_i-W_i^2$ exactly. The Clifford cross term in $S^2$ costs at most $13/N^2$, and $i[B,S]$ costs at most $26/N^2$. For $V_i=I-T_i$ the anticommutator $W_iW_j+W_jW_i$ differs from the nonnegative $V_i^\dagger W_j V_i$ by

$$
 \tfrac12 V_i^\dagger[V_i,W_j]+\tfrac12[W_j,V_i^\dagger]V_i.
$$

Only $i=1,j=2$ costs anything, at most $26/N^2$. The remaining $(2+a-a^{-1})W$ is nonnegative. Since $2B\ge2a I$, this proves $H\ge\cosh E-33/N^2$. Each spectral value $\cosh\omega$ of $H$ can therefore be written with $\omega\ge0$ and $\omega\ge E-9/N$, using $\cosh E-\cosh\omega\ge(E-\omega)^2/2$ for $E\ge\omega\ge0$.

At circular temporal distance $u\le N/2$ the absolute value of the antiperiodic inverse Fourier coefficient of $(\cosh\omega-\cos p)^{-1}$ is

$$
 \frac{e^{-\omega u}(1-e^{-\omega(N-2u)})}
 {(1+e^{-\omega N})\sinh\omega}\le N e^{-\omega u},
$$

also at $\omega=0$ by continuity. Thus this coefficient has operator norm at most $2^7N e^{-Eu}$ in the functional calculus of $H$. Each $(2B)^{-1/2}$ has norm below one, and the range-one numerator from the right factor $D^\dagger$ costs less than $2^5$ after allowing $e^E<2$ for a shifted separation. Write $G_0$ for the static magnetic inverse. We have proved $\|(G_0)_{vw}\|\le2^{12}N e^{-E\operatorname{dist}(v,w)}$ on whole spatial slices. Independently $\|G_0\|\le N$ by the preceding static singular-value bound.

Adding the two spatial pulses changes the Wilson matrix only on the two diagonal time blocks $1,t-2$, by norm at most $4\varepsilon$. In the inverse Neumann term with $j$ perturbations there are at most $2^j$ intermediate time words. In the ordered list of intermediate times delete loops between equal times, leaving at most two distinct intermediate times. Keep the exponential decay on the remaining path from $v$ to $w$, which uses at most three of the original propagator bounds. All other propagators have norm at most $N$, since they are blocks of $G_0$. This estimates the product of block norms without changing any operator ordering. The sum of path distances is at least $\operatorname{dist}(v,w)$. Summing the resulting geometric majorant with ratio $8\varepsilon N=1/(2N)$ gives the pulsed witness bound

$$
 \|(D_{\rm witness}^{-1})_{vw}\|\le2^{38} N e^{-E\operatorname{dist}(v,w)} .
$$

For the entire radius-$r$ neighborhood, weight time blocks by $e^{E\operatorname{dist}(v,w)}$. The weighted witness block supremum is at most $2^{38}N$ and its weighted row-sum norm at most $2^{38}N^2$. The range-one link perturbation has weighted row norm at most $32r$. The product of row norms bounds the row norm of a product; a left row norm times a right block supremum bounds its block supremum. The resolvent series consequently bounds the inverse block supremum by $2^{39}N$ and the inverse difference from the witness by $2^{82}N^3r$ in these weights. Squaring the inverses gives block suprema at most $2^{78}N^3$ for the squared inverse and $2^{122}N^5r$ for its difference, using one free time sum and expanding the difference in the original order. These are also the needed derivative bounds because $\partial_m D^{-1}=-D^{-2}$.

After the spatial-origin average, the summed sink and normalized source have norms at most $12N^{3/2}$ and $12N^{-3/2}$ and their variations are at most $48r$ times the corresponding spatial factors. The centered shift costs at most $e^E$ and the spin trace four. For each full translated row $\Pi X$ this gives

$$
 \begin{aligned}
 |\Pi X|,|X_*|&\le2^{50}N e^{-Et},&
 |\Pi X-X_*|&\le2^{96}N^3r e^{-Et},\\
 |\partial_m X_*|&\le2^{89}N^3e^{-Et},&
 |\partial_m\langle X\rangle-\partial_m X_*|
 &\le2^{138}N^8r e^{-Et}.
 \end{aligned}
$$

For the last bound, changes in the inverse square and the two endpoint maps cost at most $2^{136}N^5r e^{-Et}$. The same conditional covariance argument as above adds at most $24N^5$ times the row error. All estimates apply also after time translations since they depend on circular separations and the number of pulse sheets.

In the exact determinant the $G_+$ term at positive mass, or the $G_-$ term at negative mass, has magnitude at least $e^{-Eu}/(2\max(1,a))$ at both separations. Hence $|\delta_*|\ge 2^{-6}N^{-9}e^{-2Et}$. All products of two rows and their derivatives retain the same exponential. In detail $|P-P_*|,|\delta-\delta_*|\le2^{148}N^4r e^{-2Et}$, their derivative differences are bounded by $2^{192}N^9r e^{-2Et}$, and $|\delta'|\le2^{143}N^4 e^{-2Et}$. Therefore $|\delta|\ge2^{-7}N^{-9}e^{-2Et}$ and the quotient rule applied to $R=P-L\delta$ gives

$$
 |P/\delta-L|\le2^{157}N^{13}r,\qquad
 |\partial_m(P/\delta)-L'|\le2^{310}N^{26}r .
$$

The chosen radius gives both endpoint signs and a unique simple root on the whole fixed cap, with $|m_{\rm root}|\le2^{-242}N^{-27}$. Its gauge- and translation-invariant tube has the positive Haar lower bound proved above with this polynomial radius. All statements here concern the conditioned original law.
