# Independent review of the separated electric–magnetic clover product

Issue 149, Wilson–Majorana B08. Distinct AI review by OpenAI Codex for Li Botao. Fix $m=1/2592$, $3\mid N$, $\beta=4\log N/K$ with $K>0$ fixed. The lower and upper sites are separated by $r$ time steps at the same spatial position. The straight temporal transporter acts on both upper clovers by the same adjoint rotation in $SO(3)$, hence commutes with their color cross product.

**Four-face observable.** Write $F_{\mu\nu}^{\parallel}(r)$ for the upper clover transported to the lower site and $F_{\mu\nu}$ for its lower counterpart. At their common root,
$$
 (F_{01}\times F_{23})\cdot(F_{01}^{\parallel}(r)\times F_{23}^{\parallel}(r))
 =(F_{01}\cdot F_{01}^{\parallel}(r))(F_{23}\cdot F_{23}^{\parallel}(r))
 -(F_{01}\cdot F_{23}^{\parallel}(r))(F_{23}\cdot F_{01}^{\parallel}(r)).
$$
The worker takes one half of four positively oriented leaves per clover. Expanding the two products gives rooted four-face tests with total connecting length at most $2r+8$. The established comparison bounds the error in their scaled mean by $C_{m,\gamma}\beta^{-\gamma}$ for every $0<\gamma<1/11$ on the prescribed short-path window. The complementary Maxwell curl rows have zero mixed covariance at every momentum. If $C_E(r),C_B(r)$ denote the single-color diagonal covariances of the clovers multiplied by $\sqrt\beta$, the two Maxwell averages above multiplied by $\beta^2$ are $9C_E(r)C_B(r)$ and $3C_E(r)C_B(r)$, respectively. [Four-face comparison](positive_mass_ribbon_fourth_moment.md) · [Worker clover](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/wilson_lattice.hpp#L114-L129)

**Contact and sign.** The squared clover multiplier in plane $\mu\nu$ is $|(1+e^{-ik_\mu})(1+e^{-ik_\nu})/2|^2=(1+\cos k_\mu)(1+\cos k_\nu)$. Put $b_i=1-\cos k_i$, $H=1+b_1+b_2+b_3$ and $B=b_2+b_3$. The electric integrand before temporal integration is
$$
 (1+\cos k_1)\left[1+B+\cos k_0-\frac{(1+H)B}{H-\cos k_0}\right].
$$
The polynomial has support at separations $0,\pm1$. For $r\ge2$ set $\eta=\operatorname{arcosh}H$, so the temporal Fourier coefficient of $(H-\cos k_0)^{-1}$ is $I_r=e^{-r\eta}/\sinh\eta$ away from the single spatial zero. With normalized integration $d^3k/(2\pi)^3$ on $[-\pi,\pi]^3$,
$$
 C_E(r)=-\int (1+\cos k_1)(1+H)B I_r\,\frac{d^3k}{(2\pi)^3}<0,
 \qquad C_B(r)=\int (1+\cos k_2)(1+\cos k_3)B I_r\,\frac{d^3k}{(2\pi)^3}>0 .
$$

**Limit.** Write $q=rk$. Then $r\eta(q/r)\to |q|$ and $r^2 B(q/r)\to(q_2^2+q_3^2)/2$. Throughout the cube $\eta(k)\ge c|k|$ for a constant $c>0$, by continuity of the ratio with limit one at zero. Since $B(k)\le |k|^2/2$ and $\sinh\eta\ge\eta$, the rescaled integrands are dominated by $C|q|e^{-c|q|}$. The limiting magnitudes are identical,
$$
 \lim_{r\to\infty}r^4 C_B(r)
 =-\lim_{r\to\infty}r^4 C_E(r)
 =\frac{2}{(2\pi)^3}\frac{8\pi}{3}\int_0^\infty s^3e^{-s}\,ds
 =\frac4{\pi^2}.
$$
For $0<p<1/88$ choose $8p<\gamma<1/11$. When $r\le\beta^p$, the four-face error multiplied by $r^8$ is bounded by $C_{m,\gamma}\beta^{8p-\gamma}$. Thus the original signed mean multiplied by $r^8\beta^2$ tends to $-96/\pi^4$ when $r\to\infty$. Strict negativity holds uniformly on the integer interval $2\le r\le\beta^p$ for sufficiently large $N$, because $-6r^8C_E(r)C_B(r)$ has positive infimum there and on all integers $r\ge2$. This concerns the rooted clover observable. The Ward product at $N/3$ also contains the separated gluino propagator.
