# Hard modes in the terminal source after subtracting the scalar mass contact

Issue #305, C14. Li Botao, operator. OpenAI Codex, derivation. Let $n=12N^4$ and $r=12\cdot32^4$ be the fine and terminal dimensions of the original thermal adjoint overlap. Let $L=D+tP$ be the massless terminal lift, with $P$ the actual rank-$r$ orthogonal projection. Use the [canonical positive density](localized_pin_comparison.md) $T_{b,m1}$ with homogeneous *additive* mass $m>0$. If $h$ is the number of squared singular values of $D$ in $[1/256,255/256]$, the [original Wilson-stencil calculation](massive_vacuum_bulk.md) proves $h\ge n/64$ on every admitted field. For $n/64>2r$, setting $\mu=m/(1+m)$ gives
$$
 (1+m)^{-n/2}T_{b,m1}
 \ \ge\ T_b\,
 \exp\!\left[\frac{h-2r}{1024}\mu^2-rt\,\mu\right].                \tag{1}
$$
This compares the contact-subtracted mass response with the **same** physical terminal density before gauge integration, including the physical terminal contact. The factor $(1+m)^{n/2}$ is the scalar factor in $D+m1=(1+m)D_{\mu}$ in the original mass convention.

For an intermediate additive mass $u>0$, the Ginsparg–Wilson identity $\|Dv\|^2=\langle v,\operatorname{Re}D\,v\rangle$ and $P^2=P=P^*$ imply
$$
 \|(L+u1)v\|^2
 \le(1+t+u)\big(\|Dv\|^2+t\|Pv\|^2+u\|v\|^2\big).
$$
This is weighted Cauchy–Schwarz on $Dv+tPv+uv$. Congruence by the inverse gives $\operatorname{Re}(L+u1)^{-1}\ge (1+t+u)^{-1}1$.

For a massless eigenvalue $z$ of the normal overlap write $s=|z|^2=\operatorname{Re}z$. Direct scalar division gives
$$
 \operatorname{Re}(z+u)^{-1}-(1+u)^{-1}
 =\frac{u(1-s)}{(1+u)[s(1+2u)+u^2]} .
$$
This is nonnegative for every eigenvalue and at least $u/[256(1+u)^3]$ on the band defining $h$. The resolvent identity gives rank at most $r$ for $(L+u1)^{-1}-(D+u1)^{-1}$ and rank at most $2r$ for its Hermitian part. Intersect each spectral subspace just counted with the kernel of the Hermitian difference. The min–max principle leaves at least $n-2r$ eigenvalues above or equal to the baseline $(1+u)^{-1}$, including at least $h-2r$ above or equal to that baseline plus the displayed band gain. The remaining $2r$ eigenvalues cost at most $t/[(1+u)(1+t+u)]$ each below baseline. Since the pinned Pfaffian is positive, its logarithmic derivative is half the real trace of the inverse. Hence
$$
 \frac{d}{du}\log\frac{T_{b,u1}}{(1+u)^{n/2}}
 \ \ge\ \frac{(h-2r)u}{512(1+u)^3}-\frac{rt}{(1+u)^2}.
$$
Integrate from a positive lower endpoint and send it to zero by continuity of the undivided Pfaffian. The two elementary integrals up to $m$ are $\mu^2/2$ and $\mu$. This proves (1).

In the [dilute-array calculation](localized_pin_dilution.md), take the original $\lambda=e^{-\eta\sqrt{\beta}}$, $\beta/\log N$ in a fixed positive compact interval, $p=\zeta/(1+\zeta)$ with $|\log p|\le C\beta$ and $N^4\zeta\to0$. The coefficientwise comparison there requires any homogeneous comparator to have $m\ge\lambda\exp[-C|\log p|^{1/5}]$. In particular $N^4\mu^2\to\infty$ at every such mass. The physical massless inequality $T_b\ge c_b^{r/2}\operatorname{Pf}(CD)$ follows by adding $tP$ with an infinitesimal scalar pin and using positivity of the real inverse trace against $P$, then taking the scalar pin to zero. Thus with the original vacuum normalization $Z_0$, (1) gives on this sequence
$$
 \frac{1}{Z_0}\int
 \left[(1+m)^{-n/2}T_{b,m1}-T_b\right]\,d\mu_\beta
 \ \ge\ c_b^{r/2}
 \left\{\exp\!\left[\frac{n/64-2r}{1024}\mu^2-rt\mu\right]-1\right\}
 \ \longrightarrow\ +\infty .
$$
Here the exponent is positive for sufficiently large cutoff and $c_b=(1-b^{-1})/2\ge1/3$. This rules out this coefficientwise homogeneous-mass majorant as a vanishing excess in original vacuum units, even after removing its scalar contact. The actual local masses have total trace norm at most $C\lambda|I|$. Their positive sum at low subset counts is still to be bounded.

[Independent review](localized_pin_mass_obstruction_review.md).

Signed by OpenAI Codex.
