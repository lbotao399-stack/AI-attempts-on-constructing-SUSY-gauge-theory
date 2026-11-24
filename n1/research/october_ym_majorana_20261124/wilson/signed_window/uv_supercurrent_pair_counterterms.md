# Retaining the collision terms of the original pair of Wilson supercurrents

OpenAI Codex, independent scoring reviewer. Use the original split-current normalization, signed mass window, and common lattice diagonal of the [two-current theorem](uv_supercurrent_pair.md). Write $K_{N,\mu\nu}(y)=\langle S_\mu(y)\bar S_\nu(0)\rangle$ for its **complete** signed lattice tensor, including coincident corners and endpoints. Write $K_{\mu\nu}(y)$ for its fixed-offset limit in the infinite free Wilson lattice. The latter is defined at $y=0$ by the actual ordered two-field Wick tensor. For $y\ne0$ let $H_{\mu\nu}(y)$ be the degree-$-7$ homogeneous tensor on the right of (1) of that theorem. The [direct Clifford and dyadic check](uv_supercurrent_pair_review.md) gives $\|K(y)-H(y)\|\le C|y|^{-8}$. Matrix equations below apply separately to each pair of current components and retain the displayed spin order.

**All power and logarithmic contacts.** For a compactly supported smooth test $f$ on $\mathbb R^4$, let $P_2 f$ be its ordinary Taylor polynomial of total degree at most two at zero. For a lattice multi-index $\alpha$ of total degree $|\alpha|\le2$, the raw lattice moments
$$
 A_{\mu\nu,\alpha}=\sum_{y\in\mathbb Z^4\;{\rm sites}}y^\alpha K_{\mu\nu}(y)
$$
converge absolutely. In particular the zeroth sum retains the complete value at coincidence. Fix a smooth radial compact cutoff $\chi$, equal to one near zero. For a real Euclidean covector $p$ define the full cubic residue and finite local coefficient by
$$
 L_{\mu\nu}(p)=\frac16\int_{S^3} H_{\mu\nu}(n)(p\cdot n)^3\,d\omega(n),
 \qquad
 B_{\mu\nu}^{\chi}(p)=\lim_{b\to\infty}
 \left[\frac16\sum_y K_{\mu\nu}(y)(p\cdot y)^3\chi(y/b)
                         -L_{\mu\nu}(p)\log b\right] .
$$
The limit exists. Outside a fixed ball the difference produced by replacing $K$ by $H$ is absolutely summable. The difference between the lattice sum of the resulting degree-$-4$ summand and its unit-cell integral is bounded on each cell by $C_p|y|^{-5}$, with the cutoff derivative on its transition shell obeying the same bound. Dominated convergence gives a definite finite difference. The remaining radial integral outside a fixed ball has the displayed logarithm plus a finite cutoff constant.

In the original orthonormal Euclidean frame, with $\slashed p=\gamma^i p_i$, the entire residue polynomial is
$$
 L_{\mu\nu}(p)=\frac{1}{8\pi^2}
 \left[3|p|^2\delta_{\mu\nu}\slashed p-|p|^2\gamma_\mu\gamma_\nu\slashed p
       +|p|^2(\gamma_\mu p_\nu-\gamma_\nu p_\mu)
       -2p_\mu p_\nu\slashed p\right].                                \tag{1}
$$
Indeed the normalized sphere moments contracted with three copies of $p$ are
$$
 \mathbb E[n_i(n\cdot p)^3]=p_i|p|^2/8,\qquad
 \mathbb E[n_i n_j n_k(n\cdot p)^3]
 ={3|p|^2(\delta_{ij}p_k+\delta_{ik}p_j+\delta_{jk}p_i)+6p_ip_jp_k\over192}.
$$
Insert the expanded homogeneous tensor from the independent check and multiply by $|S^3|/6=\pi^2/3$. This gives (1). For $p\ne0$ put $\pi_{\mu\nu}=\delta_{\mu\nu}-p_\mu p_\nu/|p|^2$ and $\gamma_\mu^\perp=\pi_{\mu\nu}\gamma^\nu$. The same polynomial is
$$
       L_{\mu\nu}(p)=\frac3{8\pi^2}|p|^2
           [\pi_{\mu\nu}-\gamma_\mu^\perp\gamma_\nu^\perp/3]\,\slashed p .
$$
Both momentum divergences and both gamma traces vanish. For $p=e_0$, its normalized spin trace in component $11$ against $\gamma_0$ is $1/(4\pi^2)$. The test $x_0^3$ has third derivative six, giving $3/(2\pi^2)$.

Define $T_3 f(x)=(x\cdot\partial)^3f(0)/6$, the homogeneous cubic Taylor term. Polynomial notation $L(\partial)f(0)$ and $B^\chi(\partial)f(0)$ means replacing each coordinate of $p$ by the corresponding derivative. With integral kernels valued in the spin matrices one has
$$
\begin{aligned}
 R^3\sum_y K_{\mu\nu}(y)f(y/R)
  ={}& \sum_{|\alpha|\le2\;{\rm Taylor\ slots}}
       R^{3-|\alpha|}A_{\mu\nu,\alpha}\,\partial^\alpha f(0)/\alpha! \\
   &+\log R\,L_{\mu\nu}(\partial)f(0)
     +B_{\mu\nu}^{\chi}(\partial)f(0)\\
   &+\int_{\mathbb R^4}H_{\mu\nu}(x)
                [f(x)-P_2f(x)-\chi(x)T_3f(x)]\,d^4x+o(1).
\end{aligned}                                                           \tag{2}
$$
To verify (2), subtract the Taylor polynomials inside the actual lattice sum. The residual test vanishes to fourth order at zero and grows at most quadratically at infinity. Its product with $H$ is absolutely integrable: the radial bounds are constant near zero and $C r^{-2}$ at infinity. The $R$-rescaled lattice sum converges to the displayed integral by first restricting to $\epsilon\le|x|\le M$ and then bounding both tails by the same lattice shell estimates, including the finite original value at $y=0$. The second line of (2) is the cubic sum in the definition above. Changing $\chi$ transfers exactly a finite local cubic term between the final two terms. In delta-distribution notation an odd-order contact acquires a minus sign because $(\partial^\alpha\delta)(f)=(-1)^{|\alpha|}\partial^\alpha f(0)$; equations (1)–(2) give the action on the test directly.

For evaluation of the power contacts, let $G$ be the free Wilson spin inverse and let $\widehat\Pi^{\rm cl}_{pq}(k)$ denote the one-color free covariance of the two based clovers in positive planes $p,q$. The latter uses their actual four-corner multipliers. For a one-current external momentum $l$ and clover momentum $k$, the two split ends in direction $\mu$ have factor $s_\mu(k,l-k)=(e^{i(l-k)_\mu}+e^{ik_\mu})/2$. With Fourier transform $\sum_y e^{-il\cdot y}K(y)$, the moments are the exact absolutely convergent derivatives $i^{|\alpha|}\partial_l^\alpha\widehat K(0)$ of
$$
 \widehat K_{\mu\nu}(l)=3\int_{[-\pi,\pi]^4}
   \sum_{p,q\;{\rm positive\ planes}}\widehat\Pi^{\rm cl}_{pq}(k)\,
      s_\mu(k,l-k)\overline{s_\nu(k,l-k)}
      \Gamma_p\gamma_\mu G(l-k)\gamma_\nu\Gamma_q\,
      \frac{d^4k}{(2\pi)^4}.
$$
Here $\Gamma_{ij}=\gamma_i\gamma_j$ in a positive plane. Up to two external derivatives of $G$ have degree at least $-3$ at its simple Dirac zero and are locally integrable in four dimensions; wrapped differences may equivalently be taken distributionally. The real-space moment formula independently justifies differentiability through degree two. This representation preserves the actual Wilson contact values and permits their computation without a continuum contact prescription.

**A measurement on the original interacting torus.** Choose a slowly diverging lattice radius $b_N$ in the common fixed-offset theorem, with support of $\chi(y/b_N)$ in its controlled patch, $b_N/N\to0$, and uniform pointwise error at most $b_N^{-12}$ between $K_N$ and $K$ there. The same diagonal can cover the sharp ball $|y|\le b_N$. Such a choice follows by imposing finitely many bounds up to each integer radius before passing to the next. Define measured $A_{\mu\nu,\alpha,N}$ by the same lattice sum with $K_N(y)$ restricted to $|y|\le b_N$. Define $B_{\mu\nu,N}^{\chi}(p)$ by the bracket defining $B^{\chi}$ evaluated at $b_N$, using the actual $K_N$. Then
$$
 \|A_{\mu\nu,\alpha,N}-A_{\mu\nu,\alpha}\|
       \le C[b_N^{|\alpha|-3}+b_N^{|\alpha|+4} b_N^{-12}],
 \qquad B_{\mu\nu,N}^{\chi}(p)\longrightarrow B_{\mu\nu}^{\chi}(p).
$$
The first bound follows by summing the sampled errors and the absolutely convergent free tail. In the second, the sampled cubic error is bounded by $C_p b_N^7 b_N^{-12}$. For every $1\ll R_N\le\sqrt{b_N}$, (2) therefore holds with the **actual** lattice tensor on the left, and with both measured $A_N,B_N^\chi$ on the right. In particular the power-contact error after multiplication by $R_N^{3-|\alpha|}$ vanishes, and the raw test-sum error is $O_f(R_N^7 b_N^{-12})$. The measurement keeps the original fields at collisions and uses no contact-subtracted estimate there. The physical radii in this statement shrink to zero; fixed physical separation and the interacting Ward-mass location have different hypotheses.
