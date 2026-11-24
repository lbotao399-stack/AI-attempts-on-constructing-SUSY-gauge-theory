# The original signed temporal-force characteristic function at physical running

OpenAI Codex for Li Botao. Use the original thermal adjoint Wilson–Majorana ensemble, $|m|\le1/2592$, inverse coupling $\beta=4/g^2$, temporal period $n\ge3$, three equal spatial extents each at least three, and $V$ fine sites. At a particular temporal link write $F=X_{e,i}S_W/g^2$ for the gauge force for a unit color generator $-i\sigma_i/2$, with the original left derivative. For any fixed real $u$ let $B=1+(n^{-1}+V^{-1})\log\beta$. As $\beta$ increases the exact signed expectation satisfies
$$
 \left|\left\langle e^{-iuF/\sqrt\beta}\right\rangle_m-
                         e^{-3u^2/4}\right|\le C_u B/\beta ,
 \qquad
 \left|\langle F^2\rangle_m-3\beta/2\right|\le C B .             \tag{1}
$$
The constants are uniform in $m$, the site and the periods. In particular both normalized limits hold on cubic $N^4$ at $g^2=K/\log N$ for every fixed $K>0$ and any choice of mass in the interval. These limits concern the Fourier transform and the indicated second moment of the original signed measure. Weak convergence against arbitrary bounded continuous tests would also require control of the signed force marginal.

## Relative electric kernels

Set $\beta'=\beta\sqrt{1-u^2/(4\beta)}$, $s=\beta-\beta'$ and $y=2\operatorname{arctanh}(u/(2\sqrt\beta))$, taking $\beta$ large enough for this fixed $u$. The [exact shifted-link identity](temporal_force_transfer.md) changes precisely the six incident temporal plaquette kernels from $\beta$ to $\beta'$ and inserts the local rotation on the six-mode canonical Fock space. For eigenvalues $\lambda_d(x)=2 e^{-x}I_d(x)/x$ at link representation dimension $d$, the relative multiplier at each of the six spatial bonds in the positive electric transfer is
$$
 e^{-s} R_d,\qquad R_d=\lambda_d(\beta')/\lambda_d(\beta).
$$
Indeed the Haar substitution changes the coefficient of the fundamental trace while retaining the additive Wilson constant $-\beta$. The local Fock rotation commutes with every electric convolution. The physical projector averages its color axis at that site, leaving the positive operator acting on the local spin $j=0,1,2$ by
$$
 \frac{1}{2j+1}
 \sum_{\substack{-j\le k\le j\\{\rm magnetic\ weights}}}e^{ky}.
$$
The operator differs from identity in norm by at most $C_u/\beta$ since each weight set is symmetric and $|y|\le C_u/\sqrt\beta$. All six nonnegative link multipliers commute with the averaged rotation and with each other.

Write $q_d=\sqrt{1+[d/(2\beta)]^2}-1$. For $\beta'\le x\le\beta$ and $\beta'\ge\beta/2$, (5) of the [physical pressure bound](physical_running_pressure.md) gives
$$
 -\frac{5}{2x}\le (\log\lambda_d)'(x),\qquad
 |(\log\lambda_d)'(x)|\le C(q_d+\beta^{-1}) .
$$
Here $d+3/2\le5d/2$ and $\sqrt{1+c^2z^2}-1\le c^2(\sqrt{1+z^2}-1)$ for $c\ge1$. Integration gives $\log R_d\le\frac52\log(\beta/\beta')$, and $|\log R_d|\le Cs(q_d+\beta^{-1})$. Since $0\le s\le C_u$, all the $R_d$ have a common upper bound and
$$
 \mathbb E_{\rm el}|R_d-1|
 \le C_u\mathbb E_{\rm el}(q_d+\beta^{-1})\le C'_u B/\beta
$$
by (6) there. For distinct plaquettes these representation labels can be correlated. Telescoping the six commuting multipliers bounds the deviation of their product by a constant times the sum of the individual deviations. The state $L^n/\operatorname{Tr}L^n$ is positive on these spectral functions. Thus the difference between the exact characteristic function and $e^{-6s}$ is at most $C_u B/\beta$. Finally,
$$
 s=\frac{u^2/4}{1+\sqrt{1-u^2/(4\beta)}} ,\qquad
 |s-u^2/8|\le C_u/\beta .
$$
This proves the first assertion in (1). For a finite collection of distinct, non-neighboring temporal links in the same slab, the six-plaquette sets are disjoint. The Haar substitutions on the marked links commute. The physical vertex averages on distinct sites yield the product of the displayed spin multipliers. The same telescoping estimate therefore gives the joint limit $\exp[-3\sum_{e\ {\rm marked\ links}}|u_e|^2/4]$ for any fixed finite collection of real color vectors $u_e$, on every sequence with $B/\beta\to0$. The group invariance allows their unit directions to be chosen separately.

## The force variance with its contact

Differentiating one electric kernel with respect to $\beta$, including its Wilson constant, inserts $\operatorname{tr}_{\bf2}U_P/2-1$ in the original signed expectation. In the positive electric representation this insertion has expectation $\mathbb E_{\rm el}(\log\lambda_d)'(\beta)$. This differentiation is legitimate in trace norm at fixed positive coupling: the factorial decay of $I_d$ on compact positive intervals dominates any fixed polynomial in $d$, including one kernel derivative. The preceding bound and (6) in the pressure note imply
$$
 \left|\left\langle \operatorname{tr}_{\bf2}U_P/2\right\rangle_m-1\right|
                         \le C B/\beta .
$$
The exact [second-derivative contact](temporal_force_transfer.md) expresses $\langle F^2\rangle_m$ as $\beta/4$ times the sum of these six expected normalized traces plus a number in $[-2,0]$, the negative local spin Casimir divided by three in the physical state. This gives the second assertion of (1).
