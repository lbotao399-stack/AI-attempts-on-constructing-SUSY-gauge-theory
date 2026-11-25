# The two-form metric on every finite torus

Fix the kernel penalty $k>0$, smoothing index $j\ge4$ and amendment $l\ge0$. For every blocking history of index $j$, $D$ is its diagonal two-form precision and $H$ its amended two-form precision. On every positive torus side $n$, both act on all six plaquette components at all $n^4$ sites. The source counting inner product is $\langle x,y\rangle=x^\mathsf{T}y$ for real fields. At level $m\le N$, $j$ is the schedule value $J(m)$. The constructed price table gives
$$
0<\eta_j,\qquad
\eta_j\langle x,x\rangle\le \langle x,Hx\rangle\le\Omega_j\langle x,x\rangle,
\qquad
\eta_j\langle x,x\rangle\le \langle x,Dx\rangle\le\Omega_j\langle x,x\rangle .
$$
The same prices serve every $N,m,n$ at that stage, including $n=1$. [Numeric and Floor](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PREC/Stacks.lean#L56-L68) · [Horizon.Suffices.all](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PREC/Stacks.lean#L119-L139)

**The geometric estimate.** Let $M$ be the product of the block lengths in the history. For real momenta with $|p_i|<5\pi/4$ in each of the four directions, the principal Fourier mode of the cumulative averaging filter satisfies
$$
|\mathrm{smooth}(p/M)|\ge e^{-4j\,\mathrm{plankCost}}e^{-8\,\mathrm{plankCost}}>0 .
$$
Here $\mathrm{plankCost}$ is the source's positive one-direction averaging constant. Its estimate at any cumulative length $M'\le M$ is $|\mathrm{plank}_{M'}(p_i/M)|\ge e^{-\mathrm{plankCost}\, M'/M}$. The four directions give the factor $4$. Each earlier cumulative length is at most one third of the next, yielding the source's bound $8$ for the additional filter factors. The upper alias bounds and this principal lower bound control the two reciprocal, positive diagonal symbols of $D$ and $D^{-1}$. If their entries are bounded above by $C$, their product is one in each two-form component, so each is at least $C^{-1}$. [One-direction estimate](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Lines.lean#L154-L196) · [History product](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Train.lean#L149-L194) · [Uniform symbol estimates](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Bend.lean#L155-L194) · [Diagonal bounds](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Hall.lean#L76-L103)

**Amendment and transfer to every period.** For the lattice coboundary $d_2$ from two-forms to three-forms, the source proves
$$
H^{-1}=D^{-1}+l(d_2D^{-1})^*(d_2D^{-1}),\qquad Hd_1=Dd_1,
$$
where $d_1$ is the lattice curl. The second identity follows by multiplying the first by $Dd_1$ and using $d_2d_1=0$. The nonnegative square and the uniform upper bound on its symbol give a positive interval $[v,C]$ for $H^{-1}$ at every real momentum. Spectral inversion gives $[C^{-1},v^{-1}]$ for $H$. For the original Fourier matrix $F$, $F^*F=FF^*=n^4 I$. Writing $y=n^{-4}F^*x$ gives
$$
\langle x,x\rangle=n^4\langle y,y\rangle,\qquad
\langle x,Hx\rangle=n^4
\sum_{\substack{p\in(2\pi/n)(\mathbb Z/n\mathbb Z)^4\\\mathrm{Fourier\ modes}}}
\langle y(p),\widehat H(p)y(p)\rangle .
$$
Here $\widehat H(p)$ is the two-form symbol and the mode inner product is Hermitian. The same $n^4$ multiplies both sides of the mode estimate, which therefore gives the same physical interval for every side. [Amended inverse](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Amend.lean#L95-L119) · [Reciprocal intervals](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Warm.lean#L110-L143) · [Fourier transfer](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Hall.lean#L18-L60)

**An explicit lower bound and its sharp top-history value.** If $D^{-1}\le C I$, write $q(p)_i=e^{ip_i}-1$ for the forward-difference symbol. The operator $\widehat d_2(p)$ is exterior multiplication by $q(p)$. Its exterior-algebra identity gives
$$
\widehat d_2(p)^*\widehat d_2(p)
=|q(p)|^2 I-\widehat d_1(p)\widehat d_1(p)^*,\qquad
|q(p)|^2=4\sum_{\substack{i\in\{0,1,2,3\}\\\mathrm{Euclidean\ axes}}}\sin^2(p_i/2)\le16.
$$
Consequently
$$
\langle x,H^{-1}x\rangle
=\langle x,D^{-1}x\rangle+l\|d_2D^{-1}x\|^2
\le (C+16l C^2)\|x\|^2,\qquad H\ge (C+16l C^2)^{-1} I .
$$
At the empty history $D=I$. For $q(p)\ne0$ the symbol of $d_2^*d_2$ has eigenvalue zero on $q(p)\wedge\Lambda^1$ and $|q(p)|^2$ on $\Lambda^2(q(p)^\perp)$, each of complex dimension three, with the Hermitian orthocomplement taken in the four-dimensional coefficient space. A real eigenfield on the torus is obtained by taking a nonzero real or imaginary part of the Fourier eigenfield. Maximizing each of the four sine squares on the momentum grid gives the exact smallest eigenvalue
$$
\lambda_{\min}(H)=\frac{1}{1+16l\sin^2\!\big(\pi\lfloor n/2\rfloor/n\big)}.
$$
For $n=1$ only the zero mode occurs and $H=I$. For even $n$ the minimum is $(1+16l)^{-1}$. [Fourier grid](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/CellFourier/Mesh.lean#L14-L24) · [Coboundary symbol](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Exterior/Initial.lean#L65-L75) · [Exterior identity](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Masks.lean#L69-L86) · [Top history](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Heart.lean#L140-L155)

**The physical supplier.** The direct clip coefficient is restricted to at most half the amended symbol's lower bound to obtain the root factorization $H=cI+R^*R$. The uniform two-form estimate already holds before that restriction. The catalogue chooses stage prices before the block lengths. Matching the clips and lengths to that catalogue constructs the horizon, and the repair keeps its beds and lower prices exactly. The paid trajectory supplies this match. The distinct three-form estimate on $\operatorname{ran}d_2$ and the stationary Hessian bound have their own domains. [All-side assembly](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Ground.lean#L69-L114) · [Catalogue](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Priced.lean#L67-L93) · [Horizon](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Rack.lean#L87-L104) · [Repair](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Craft.lean#L153-L166) · [Paid supplier](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Calendar.lean#L108-L124) · [Three-form range](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Craft.lean#L32-L42)
