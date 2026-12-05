# Sharp cell row count on static thermal fields

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, derivation. Use the [cell pin and active-row threshold](cell_spectral_reduction.md) on the running torus of even side $N=32\cdot3^j$, volume $V=N^4$ and Wilson coefficient $\beta=4\log N/K_0$. For each fixed rescaled energy $y>0$ there are admitted fields with $E=S_W/4=yV/\beta$ on which, for every intermediate ternary cell width $b$ dividing $N/32$ with $b/\beta^{1/4}\to\infty$,
$$
 \lim_{j\to\infty}\frac{\beta}{V}\#\{\text{active auxiliary spin-colour rows}\}
 =\frac{6696000}{\pi^2}y .
 \tag{1}
$$
Their original massless Pfaffian is positive and the complete terminal top coefficient divided by that Pfaffian is bounded uniformly. Taking $y=9/2$ attains the [limiting mean rescaled energy density](running_energy_law.md).

### Static thermal singular-value bound

Take time-independent spatial links and identity temporal links. In the temporal Fourier block at $p=(2h+1)\pi/N$, the November Wilson matrix $H_0$ of the [local form comparison](plaquette_low_mode_count.md) obeys $\gamma_4H_0=\gamma_4 B+i\sin p$, with $\gamma_4B$ Hermitian. Indeed its spatial Wilson scalar and temporal cosine are Hermitian and commute with $\gamma_4$, whereas the skew spatial spin terms anticommute with $\gamma_4$. Thus $S=(H_0^*H_0)^{1/2}=((\gamma_4B)^2+\sin^2p)^{1/2}$ commutes with $\gamma_4B$. For every unit vector $v$, the original half overlap $2D=1+H_0S^{-1}$ satisfies
$$
 2\|Dv\|\ge|\operatorname{Im}\langle v,2\gamma_4Dv\rangle|
 =|\sin p|\langle v,S^{-1}v\rangle
 \ge |\sin p|/7 ,
$$
using $\|H_0\|\le7$. Even $N$ and the thermal seam give $\sigma_{\min}(D)\ge\sin(\pi/N)/14\ge1/(7N)$. The [oriented positive-mass continuation](spectral_mass.md) gives $p_0>0$. For terminal width $B=N/32>1$, the contact is $c_B=(1-B^{-1})/2$, the pin strength $t_B=1/(B c_B)$ and the coisometry $Q_B$ has rank $r=12\cdot32^4$. The [original terminal coefficient](adaptive_original_terminal_ratio.md) therefore satisfies
$$
 \frac{T_B}{p_0}=c_B^{r/2}
 |\det(1+t_B Q_B D^{-1}Q_B^*)|^{1/2}
 \le (c_B+224)^{r/2}.
 \tag{2}
$$

### Staggered magnetic plaquettes

Set $U_2(x)=\exp(i\theta\sigma_3)^{x_1\bmod2}$, with $\sigma_3$ the third Pauli matrix, and take all other links equal to one. Choose $\theta\in(0,\pi)$ by $1-\cos\theta=y/\beta$ for sufficiently large $N$. Each positive $12$-face has transport $\exp(\pm i\theta\sigma_3)$, and the other orientations have identity transport. This gives the stated energy exactly and strict positivity of all original collars once $2y/\beta<240^{-2}$.

A positive $12$-face based at $z$ is inspected at the origin when its nearest vertex has lattice distance at most four. In each of the first two coordinates exactly two integer bases have any given nonnegative distance to $\{0,-1\}$. The other two coordinates have multiplicity one at distance zero and two at every positive distance. Counting distances at most four gives the coefficient of $u^4$ in $4(1+u)^2/(1-u)^5$, equal to $4(70+70+15)=620$. Translation gives the same count at each site. With $s=b^{-2}$ the [cell potential](cell_spectral_reduction.md) is constant and the active eigenvalues of the internal Neumann operator $L_C$ on each cell $C$ satisfy $L_C<t$, where
$$
 M^2=s^2+900\cdot620\cdot4\sin^2\theta,\qquad t=2s+M,
 \qquad \lim_{j\to\infty}\beta t^2=4464000\,y .
$$
Here $\beta\sin^2\theta=2y-y^2/\beta$ and $\sqrt{\beta}\,s\to0$.

Write the internal gradient on positively oriented edges as covariantly shifted forward value minus the value at the initial site, so $L_C$ is half the gradient squared in the given site and edge inner products. Its difference from the free gradient has norm at most the adjoint rotation chord $2|\sin\theta|$. Only direction two occurs, and every terminal site is reached by at most one such edge. The singular values of the gradient change by at most that chord by min–max. Thus the active count lies between the free counts at the strict thresholds
$$
 t_\pm=\tfrac12\big(\sqrt{2t}\pm2|\sin\theta|\big)^2 .
$$
The minus sign gives a positive unsquared difference eventually. Both $t_\pm/t\to1$, and $b\sqrt{t_\pm}\to\infty$. This comparison includes all three colours and four spins.

For a free cell, one spin-colour copy has Neumann eigenvalues $\sum_{\mu\ {\rm directions}}(1-\cos(\pi k_\mu/b))$, $0\le k_\mu<b$. At threshold $t'\downarrow0$ every included $k_\mu/b$ tends uniformly to zero by $1-\cos z\ge2z^2/\pi^2$ on $[0,\pi]$. Taylor's inequality sandwiches the count between nonnegative-orthant ball counts of radii $(b/\pi)\sqrt{2t'}(1+O(t'))$ with the relative errors tending to zero. When $b\sqrt{t'}\to\infty$, covering each lattice point by its outward unit cube bounds the count between the orthant ball volumes at radii differing from the original by at most two. The strict boundary does not affect the limit. The four-ball of radius one has volume $\pi^2/2$, so the limit of the count divided by $b^4(t')^2$ is
$$
 \frac{1}{16}\frac{\pi^2}{2}\frac{4}{\pi^4}=\frac1{8\pi^2}.
$$
Apply this to $t_-$ and $t_+$ on all $V/b^4$ cells, multiply by twelve, and use $12\cdot4464000/(8\pi^2)=6696000/\pi^2$ to obtain (1). The original physical rows contribute $12V/b^4$, with $\beta/b^4\to0$. Consequently $V/\beta$ is the sharp deterministic order for this cell pin even at $y=9/2$. Equation (2) holds on the same family. Its gauge probability and the integrated terminal-to-vacuum comparison on unrestricted fields are undetermined.
