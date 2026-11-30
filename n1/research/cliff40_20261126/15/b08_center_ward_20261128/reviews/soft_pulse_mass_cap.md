# One soft Fourier pulse over the complete physical mass cap

Issue 149, original Wilson–Majorana B08.3. Independent calculation by OpenAI Codex for Li Botao, input `98aa66a`. Use $3\mid N$, $t=N/3$, $\beta=4\log N$, $\varepsilon=N^{-2}/\sqrt\beta$. One mass-independent gauge-, center- and spacetime-translation-invariant open event gives positive conditional vacuum $Z$ and positive conditional fitting determinant $\widehat\delta$ throughout $|m|\le1/2592$. For all sufficiently large periods there is precisely one zero $m_N$ of its conditional original Ward numerator $P$, with

$$
 \lim_{N\to\infty}N^4m_N=-4\pi^4,\qquad
 \lim_{N\to\infty}\left.\partial_m(P/\widehat\delta)\right|_{m_N}
     =1+\tanh^2(\pi/3),\qquad
 \lim_{N\to\infty}N^4\left.\frac{P}{\widehat\delta}\right|_{m=0}
     =4\pi^4[1+\tanh^2(\pi/3)] .
 \tag{1}
$$

The same event gives both physical endpoint signs. The unflipped representative has Wilson action tending to $1/4$. The score requires the two independent histories integrated over the unrestricted physical measure.

## Reference field at all masses

In the [Cartan construction](soft_pulse_signs.md#original-two-frequency-field) use only one electric frequency, equal in magnitude to the magnetic frequency $p=2\pi/N$, with their respective spatial axes three and one. Its temporal amplitudes are one at $0,t+2$, zero everywhere else. The link angles and radius $N^{-12}$ are fixed throughout the mass cap. Spatial orthogonality between planes, the four exact clover leaves and antiperiodic gluino images give the rows in the linked calculation, with $p_1=p_i=p$ and early amplitude $r_i=0$.

Put $a=2+m-\cos p$, $c=(a^2+1+\sin^2p)/(2a)$, $E=\operatorname{arcosh}c$, $q=e^{-E}$, $y=2\sinh E$, $d=2(a-c)$ and $s=1+\cos p$. At $0<u<N$ write $V_u=(q^u+q^{N-u})/[a(1+q^N)]$ and $yJ_u=(q^u-q^{N-u})/[a(1+q^N)]$. For the complete orbit of translations of the representative, the two exact products in units of its squared vacuum times $\varepsilon^4$ are

$$
 \begin{aligned}
 P_{\rm ref}&=\frac{s^2d}{4N}
     [V_tV_{t+1}+y^2J_tJ_{t+1}],\\
 \widehat\delta_{\rm ref}&=\frac{s^2}{2N}
     [V_tV_{t+1}+d^2J_tJ_{t+1}] .
 \end{aligned}                                                     \tag{2}
$$

Each of $V_t,V_{t+1},J_t,J_{t+1}$ is positive. The ratio $P_{\rm ref}/\widehat\delta_{\rm ref}$ equals $d/2$ times

$$
 \frac{1+\tanh[(N-2t)E/2]\tanh[(N-2t-2)E/2]}
 {1+(d/y)^2\tanh[(N-2t)E/2]\tanh[(N-2t-2)E/2]} .                 \tag{3}
$$

The multiplier (3) is between one and two since $y^2-d^2=4\sin^2p$. Its zero-free denominator is at least one. Now $d=a-(1+\sin^2p)/a$, which factors as $(m-m_{\rm ref})[1+\sqrt{1+\sin^2p}/a]$ with

$$
 m_{\rm ref}=-\frac{2(1-\cos p)^2}{2-\cos p+\sqrt{1+\sin^2p}} .
$$

Thus $N^4m_{\rm ref}\to-4\pi^4$ and $|P_{\rm ref}/\widehat\delta_{\rm ref}|\ge|m-m_{\rm ref}|/2$. At $m=0$ one has $N^4d/2\to4\pi^4$, $NE\to2\pi$, and $d/y\to0$. This gives the last limit in (1) on the representative. The same $E$ and $d/y$ limits hold whenever $|m-m_{\rm ref}|\le C N^{-11/2}$: use $2a(c-1)=(a-1)^2+\sin^2p$. Near this interval the derivative of (3) is bounded in magnitude by $CN$ because $E'=(d/y)/a$, $|d/y|\le1$, $y\ge2|\sin p|$, $|d'|+|y'|\le C$, and the two hyperbolic tangents have arguments with derivatives bounded by $CN$. Since $d'/2\to1$ there, the derivative of the reference ratio tends uniformly to the middle limit in (1).

## Uniform control of all masses and center lifts

Let $M=|\log(1+m)|$, including zero. On the thermal flat field, the original Wilson inverse $G_{\rm flat}$ between time sheets separated by $u$ satisfies

$$
    \|G_{\rm flat}(u,0)\|\le C e^{-M d_N(u)}
    \quad (|m|\le1/2592),
 \tag{4}
$$

where $d_N(u)$ is minimum periodic distance and $C$ is independent of $N,m$. To verify the lower energy bound at every spatial momentum $k$, put $a_0=1+m$, $b_i=1-\cos k_i$, $B=\sum_{i\;{\rm spatial\ axes}}b_i$, and $a_k=a_0+B$. The free temporal pole energy $E_k$ has $2a_k\cosh E_k=a_k^2+1+\sum_{i\;{\rm spatial\ axes}}\sin^2 k_i$. Then

$$
 2a_0a_k(\cosh E_k-\cosh M)=
 (a_0^2+2a_0-1)B+a_0\big(B^2-\sum_{i\;{\rm spatial\ axes}}b_i^2\big)\ge0 .
$$

For the selected $k=(p,0,0)$ this right side is bounded by $C/N^2$. Since $\cosh(M+v)-\cosh M\ge v^2/2$ for $v\ge0$, $M\le E\le M+C/N$. For each spatial Fourier mode and $0<u<N$ the inverse has spin-independent scalar factor $J_{k,u}$ multiplying $(a_k-\cosh E_k)I-i\sum_{i\;{\rm spatial\ axes}}\gamma_i\sin k_i$, and a temporal spin term with norm $V_{k,u}/2$ (the scalars use the preceding definitions at $a_k,E_k$). The first spin matrix has norm $\sinh E_k$, since $(a_k-\cosh E_k)^2+\sum_{i\;{\rm spatial\ axes}}\sin^2k_i=\sinh^2 E_k$. The two antiperiodic images therefore give (4). At $u=0$ the scalar term has the extra contact $I/(2a_k)$ from the cyclic inverse equation and the centered sine term vanishes. The same bound holds there. The exceptional $m=0,k=0$ follows by continuity at fixed $N$ using the antiperiodic spectrum.

Every unflipped field in the tube has link chord at most $C/(N\sqrt\beta)$ from identity in the representative frame. The Wilson perturbation from the flat field is supported on three time diagonals, with each spatial block norm bounded by the same expression. For the $j$-th resolvent perturbation term the triangle inequality for $d_N$ gives the bound $C e^{-Md_N(u)}(C/\sqrt\beta)^j$: each perturbation introduces at most $3N$ intermediate sheet choices and a one-hop tilt cost $e^M$. Summation proves (4) for the whole original tube with one uniform constant. It also applies along interpolation of its small links to identity. All Pfaffians on this tube are strictly positive by the flat orientation and invertibility along that path. Gauge transformations, thermal translations and center lifts preserve the Pfaffian. Furthermore $V_t,V_{t+1}\ge c_0 e^{-Mt}$ with a fixed $c_0>0$ by $E\le M+C/N$. Equation (2) now gives a uniform determinant margin $\widehat\delta_{\rm ref}\ge c_1 e^{-2Mt}/N$ in its declared units.

The [single-face center bound and spatial Cauchy–Schwarz estimate](soft_pulse_signs.md#all-center-lifts-and-open-restrictions) apply verbatim with (4) for all these masses. In units of $\varepsilon^2$, each of the six conditional vacuum-normalized rows differs from the reference by at most $C N^{-13/2}e^{-Mt}$. Each reference row is bounded by $C e^{-Mt}$ in these units, by $|d/y|\le1$ and the explicit formulas. It follows that the ordered products divided by $Z^2\varepsilon^4$ differ from (2) by at most $C N^{-13/2}e^{-2Mt}$. The determinant margin gives throughout the cap

$$
 \widehat\delta>0,\qquad
 \left|\frac{P}{\widehat\delta}-
        \frac{P_{\rm ref}}{\widehat\delta_{\rm ref}}\right|
 \le C N^{-11/2}.                                                 \tag{5}
$$

Here the boundedness of the reference ratio follows from (3). Thus every zero is within $C'N^{-11/2}$ of $m_{\rm ref}$. There is at least one by the opposite endpoint signs, positive determinant, and continuity. This proves the two limits in (1) that do not require differentiation.

For simplicity and the slope, differentiate the normalized rows inside the fixed open event. The inverse derivative $-G^2$ costs at most an additional factor $CN$ in (4), by its single sheet sum. The derivative of the difference of two tube inverses gains the same factor in their $CN\rho e^{-Md_N(u)}$ difference bound, by telescoping their squares. Thus the direct mass derivative of the per-field row error after center averaging costs at most $CN$ times its preceding bound. The center probabilities at fixed adjoint field are independent of mass. The physical normalized integral has the additional covariance with $\partial_m\log\operatorname{Pf}=\tfrac12\operatorname{Tr}G$. Its absolute value is at most $CN^4$ by (4) on each time diagonal. Subtract the constant reference row in the first covariance slot. The derivative of the conditional normalized row error is then bounded by $C N^{-5/2}e^{-Mt}$ in units of $\varepsilon^2$. Each reference row derivative is bounded by $CN e^{-Mt}$ in these units, either from its neutral Fourier inverse or the derivative of the formulas ($|E'|\le C$ and $|(d/y)'|\le CN$). Product differentiation gives an error $C N^{-5/2} e^{-2Mt}$ in the derivatives of both normalized products in (2) units.

On the zero-containing interval $|m-m_{\rm ref}|\le C'N^{-11/2}$ both ratios are $O(N^{-11/2})$ by (3),(5). A reference product derivative is at most $CNe^{-2Mt}$. Dividing by the determinant floor costs $CNe^{2Mt}$, so each log-determinant derivative is bounded by $CN^2$. Differentiating the two quotients, the error in their numerator derivatives after division is bounded by $C(N^{-3/2}+N^2N^{-11/2})$. The contributions of both ratios times their log-determinant derivatives are bounded by $CN^2N^{-11/2}$. Therefore the derivative difference tends uniformly to zero here. The positive reference slope limit proves uniqueness and the remaining limit in (1). [Exact algebra and thermal replay](check_soft_pulse_signs.py)
