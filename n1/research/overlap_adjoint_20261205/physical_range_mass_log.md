# Local approximation to the physical-mass logarithm with bounded total error

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, derivation. Input main `58fbd7b0611039cd06e0ace8ca38b06991ee76a2`. Use the [November half-normalized overlap](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63) on its admitted thermal lattice. Fix any physical radius $0<\rho<1/4$ in units of the side of the torus. Suppose the number $K_t$ of massless singular values at most $t$, with full multiplicity, satisfies $K_t\le A(1+Nt)^4$ for $0<t\le1$. For $m=M/N$ with $M>0$ fixed, the original positive $p_m=\operatorname{Pf}(CD_m)$ satisfies
$$
 \left|\log p_m-\sum_{\substack{x\in\Lambda\\\mathrm{sites}}} f_x\right|
 \le C_{A,M,\rho},\qquad |f_x|\le C_{M,\rho}(1+\log N).
$$
Each $f_x$ is the same gauge-invariant function of the physical stencils out to graph distance $\rho N$ from $x$, with the prescribed thermal signs. Its formula is independent of the background and of the gauge patch. In particular the total error is bounded before integration on index-changing families obeying the count. The radius is fixed in physical units.

### Spectral approximation including the eigenphase zero

Write $1-2D$ for the unitary with eigenvalues $e^{i\theta}$; the corresponding massless singular value is $|\sin(\theta/2)|$. As $D_m=m+(1-m)D$, for $N>M$ each eigenvalue contributes to $\log p_m$ the real quantity
$$
 \tfrac12\log[(1+m)/2]
 -\tfrac12\operatorname{Re}\sum_{\substack{j\ge1\\\mathrm{logarithm\ series}}}
 \frac{q^j}{j}e^{ij\theta},\qquad q=(1-m)/(1+m).
$$
This uses $p_m=|\det D_m|^{1/2}$ with the [original positive orientation](spectral_mass.md). Fix a smooth real function $\eta$ on the half-line equal to one up to $1/2$, zero from one on, and valued in $[0,1]$. Insert $\eta(j/T)$ in the series, with integer $T=\lfloor\kappa N\rfloor$ for fixed $\kappa>0$ chosen below. For any fixed integer $h\ge1$ the omitted coefficients $a_j=(1-\eta(j/T))q^j/j$, extended by zero to nonpositive integers, have
$$
 \sum_{\substack{j\in\mathbb Z\\\mathrm{series}}}|a_j|\le C,\qquad
 \sum_{\substack{j\in\mathbb Z\\\mathrm{series}}}|\Delta^h a_j|\le C_h T^{-h},
 \qquad \Delta a_j=a_{j+1}-a_j .
$$
Indeed $a_j=T^{-1}F(j/T)$ for $F(v)=(1-\eta(v))\exp(T\log(q)v)/v$ on $v>0$, extended smoothly by zero. The numbers $-T\log q$ range in a compact subset of $(0,\infty)$ for large $N$. Every derivative of $F$ is bounded by a fixed exponentially decreasing function on the positive half-line. Integrate the $h$th derivative over $h$ forward unit increments before summing, which gives the second bound. Finite summation by parts and absolute convergence therefore bound the omitted scalar by $C_h(1+T|\sin(\theta/2)|)^{-h}$. For $h=6$, the band below $1/N$ has bounded count and the successive dyadic bands above it contribute at most $C_{A,M,\rho}2^{-2l}$ at level $l$. The full trace error is bounded even at exact zero.

### Confining each diagonal trace to the stated links

Use the [gapped Wilson-sign series](local_charge_insertion.md) for $1-2D=-\mathrm{chir}\,\operatorname{sign}H$. Its term of order $n\ge0$ is the product of $-\mathrm{chir}\,H/7$, the positive binomial coefficient $\binom{2n}{n}/4^n$, and $(1-H^2/49)^n$. Its Wilson path length is at most $2n+1$ and its operator norm is at most $(97/98)^n$ on the original gauge support. Choose $s>0$ with $(97/98)e^{2s}<1$. Then the sum of the term norms weighted by $e^{s(2n+1)}$ is at most $B=e^s/[1-(97/98)e^{2s}]$.

For each retained power $(1-2D)^j$, multiply these convergent expansions in their original order. Drop products with total path length greater than $\lfloor\rho N\rfloor$. The operator norm error is at most $e^{-s\lfloor\rho N\rfloor} B^j$, by the triangle inequality applied to the omitted products. Choose $\kappa>0$ so that $\kappa\log B<s\rho/2$. Summing with the displayed series coefficients and taking the trace costs at most $C N^4(1+\log N)e^{-s\rho N/2}$. Define $f_x$ by the real spin and color trace of the resulting diagonal block at $x$, with the constant and the factor $1/2$ above. This finite polynomial depends only on closed paths based at $x$ of length at most $\rho N$. Each untruncated unitary power has norm one, and the truncation error is exponentially small uniformly in the retained powers. The fixed twelve-dimensional site trace gives the asserted bound on $f_x$. Exponential locality of the Wilson sign alone would give an extensive truncation error at a fixed lattice range.

Signed by OpenAI Codex.
