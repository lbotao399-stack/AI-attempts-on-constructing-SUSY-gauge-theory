# The spatial weight of a boundary twist and its physical mass response

Issue #305, C14/C18. Li Botao, operator. OpenAI Codex, calculation. The [boundary-phase theorem](boundary_phase_chern_and_thermal_quartet.md) supplies a unit null vector at some auxiliary phase on **every** admitted field. All conclusions about $D$ below refer to the original thermal seam. The side is $N=32b$.

## Moving a phase across occupied slices

Fix any auxiliary phase $\theta$ with a unit null vector $v$, with $|\theta_\mu|\le\pi$ for each of the four coordinate axes. For slice $s$ perpendicular to axis $\mu$ let $\chi_{\mu,s}$ be its site projection and let $d_N(s,t)$ be the shorter cyclic distance between two slice labels. For some fixed $\kappa>0$ and $C<\infty$ independent of the field and $N$, set
$$
 w_{\mu,s}=\sum_{\substack{t\in\mathbb Z/N\mathbb Z\\\mathrm{slices}}}
        e^{-\kappa d_N(s,t)}\|\chi_{\mu,t}v\|^2 .
$$
These strictly positive numbers depend only on the slice masses, which are invariant under scalar site changes of frame. Then
$$
 \sigma_4(D)^2\le C
 \sum_{\substack{\mu=1,\ldots,4\\\mathrm{axes}}}
 \frac{|\theta_\mu|^2}
 {\displaystyle\sum_{\substack{s\in\mathbb Z/N\mathbb Z\\\mathrm{slices}}}w_{\mu,s}^{-1}} .
 \tag{1}
$$

To prove this, place real phase increments $\alpha_{\mu,s}$ on the forward links from slice $s$ to $s+1$, with sum $\theta_\mu$ in each direction. Such phases are obtained from the distributed twist by conjugating with a scalar site matrix: in each coordinate take cumulative sums of the differences from $\theta_\mu/N$, which sum to zero around the period. The conjugated null vector has the same slice masses. Call the Hermitian Wilson kernels before and after adding the increments $H$ and $H'$, respectively. Their common spectral gap is at least $1/\sqrt2$ and their operator norms are at most seven. Take a fixed closed contour enclosing just their positive spectra, at distance $\delta>0$ from both spectral intervals. For $z$ on that contour and for every axis,
$$
 \|\chi_{\mu,s}(z-H')^{-1}\chi_{\mu,t}\|
 \le (2/\delta)e^{-\kappa d_N(s,t)} .
$$
Indeed conjugate $H'$ by multiplication by $\exp(\kappa d_N(s',t))$ on slice $s'$. Only the forward and backward terms in this axis change, by at most $2(e^\kappa-1)$ in total operator norm. Choose $\kappa$ so this is at most $\delta/2$ and use the resolvent identity. Cauchy–Schwarz on the slices now bounds $\|\chi_{\mu,s}(z-H')^{-1}v'\|^2$ by $Cw_{\mu,s}$ for the conjugated unit vector $v'$. Also $w_{\mu,s+1}\le e^\kappa w_{\mu,s}$.

In $H-H'$ each changed forward/backward edge has coefficient of norm at most $|\alpha_{\mu,s}|$, with the unchanged Wilson spin projection. Within each of the eight directed sums the outputs of distinct slice terms are orthogonal; the inputs lie on the two adjacent slices. Thus the squared norm of $(H-H')(z-H')^{-1}v'$ is bounded by $C\sum_{\mu,s}|\alpha_{\mu,s}|^2w_{\mu,s}$, the sum being over axes and slices. The Riesz integral of $(z-H)^{-1}(H-H')(z-H')^{-1}$ is the difference of the positive projections. Multiplication by chirality gives exactly the difference of the two half-normalized overlaps. As the twisted overlap kills $v'$, this bounds $\|Dv'\|^2$ by the same expression up to a fixed factor. Minimize over the increments: the minimum on one axis is attained at $\alpha_{\mu,s}=\theta_\mu w_{\mu,s}^{-1}/\sum_t w_{\mu,t}^{-1}$, with the denominator summed over all slices. The physical multiplicity proved in the [quartet theorem](boundary_phase_chern_and_thermal_quartet.md) gives $\sigma_4(D)=\sigma_1(D)$, proving (1).

Suppose a product of four cyclic intervals of lengths at most $N/2$ contains all but $\epsilon^2$ of the squared norm of $v$. In each axis discard the containing interval and its two neighborhoods of width $\lfloor N/8\rfloor$. At least $N/8$ slices remain, at distance at least $\lfloor N/8\rfloor$ from that interval. Summing $w_{\mu,s}$ on these slices costs at most $C(\epsilon^2+e^{-\kappa N/8})$ by the geometric series and the unit total mass. Cauchy–Schwarz bounds the reciprocal of the sum of the inverse weights by $C(\epsilon^2+e^{-\kappa N/8})/N^2$. Hence
$$
 N^2\sigma_4(D)^2\le C(\epsilon^2+e^{-\kappa N/8}).
 \tag{2}
$$
In particular a sequence with $N\sigma_1(D)\ge c>0$ forces every auxiliary null vector to carry a positive fraction of its squared norm outside every such cube for all sufficiently large $N$.

## The positive remainder on the integrated massive law

Use the original mass deformation $D_m=m+(1-m)D$, $0\le m\le1$, and the positive low-mode remainder in equation (2) of [the running mass calculation](running_physical_mass_response.md). Denote that remainder, including the factor $1/4$ and its mass integral, by $R_N(x_1,x_2)$, where $x=m^2$. It is evaluated with the complete normalized massive gauge–Majorana law at each intermediate $x>0$. Write $a_N=8\pi^2/N^2$ and take the same cap $\eta=\beta^{-1/18}$ at the given running inverse coupling $\beta$. For all sufficiently large $N$, $a_N<\eta^2$. For $0\le x_1<x_2\le M^2/N^2$ at fixed $M$,
$$
 R_N(x_1,x_2)\ge
 \log\frac{x_2+(1-x_2)a_N}{x_1+(1-x_1)a_N}
 -\log\frac{x_2+(1-x_2)\eta^2}{x_1+(1-x_1)\eta^2}.
 \tag{3}
$$
Indeed at each field four squared singular values are at most $a_N$. For $0<x\le1$ the massive trace summand $(1-t)/(x+(1-x)t)$ decreases in the squared singular value $t$ with derivative $-[x+(1-x)t]^{-2}$. Subtract its value at the cap, retain the four modes, and use their common upper bound $a_N$. Their multiplicity cancels the Pfaffian factor $1/4$. Integrating the resulting two logarithmic derivatives yields (3), also at $x_1=0$ by the positive improper integral. In particular, at fixed physical masses $0\le M_1<M_2$,
$$
 \liminf_{N\to\infty}R_N(M_1^2/N^2,M_2^2/N^2)
 \ge \log\frac{8\pi^2+M_2^2}{8\pi^2+M_1^2}>0 .
 \tag{4}
$$
Here $N\eta$ tends to infinity. This compares to the **exact capped derivative** on the same interacting measure. Its replacement by the limiting free coefficient has an extensive error and does not resolve an order-one term. The physical terminal source also weights eigenvectors by the prescribed block rows. Its uniform upper estimate in vacuum units remains open.

Signed by OpenAI Codex.
