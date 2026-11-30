# The torus commutator in the plaquette-mask calculation

Independent scope review by OpenAI Codex for Li Botao. In the [full-plane calculation](full_plane_small_price.md) take the two winding variables $A,B$ independently Haar in $SU(2)$. For the dimension-$d$ irreducible unitary representation, first integrate conjugation by $A$, which replaces the represented $B$ by $\chi_d(B)I/d$. Integrating its product with the represented $B^{-1}$ gives $I/d^2$ by matrix coefficient orthogonality. Thus the commutator has character expectation $1/d$. At class angle $0<\theta<\pi$ its density with respect to Haar is exactly
$$
 \frac{\pi-\theta}{2\sin\theta}.
$$
Indeed the proposed density is nonnegative and integrable against $2\sin^2\theta\,d\theta/\pi$. Its $\chi_d$ integral is $\pi^{-1}\int_0^\pi(\pi-\theta)\sin(d\theta)\,d\theta=1/d$, including the normalization at $d=1$. Centrality and density of the finite character combinations in continuous class functions identify the law. Equivalently its angle density is $(\pi-\theta)\sin\theta/\pi$.

For quaternion chord threshold $0\le a\le2$, put $\theta=2\arcsin(a/2)$. Direct integration gives, for $Q=ABA^{-1}B^{-1}$,
$$
 \Pr(|Q-I|\le a)=1+\frac{(\theta-\pi)\cos\theta-\sin\theta}{\pi},
 \qquad
 \Pr(|Q+I|\le a)=\frac{\sin\theta-\theta\cos\theta}{\pi}.
$$
The first probability divided by $a^2$ tends to $1/2$, and the second divided by $a^3$ tends to $1/(3\pi)$. This independently gives both constants used for the last face. In the source's row coordinates, $p_{ij}=v_{i+1,j}v_{ij}^{-1}$ implies $P_j=v_{N-1,j}v_{0j}^{-1}$. Hence $p_{N-1,j}P_j=A_jv_{0j}A_{j+1}^{-1}v_{0j}^{-1}$. Only $v_{0,N-1}$ is free on the first column, so multiplication in increasing row order gives the same commutator. Every preceding change of one free link is a translation or inversion at fixed earlier variables, preserving product Haar. Thus $k$ selected faces have chord exponent $3k-f$ when $f$ fully selected planes have positive prescribed central product. A proper subset in every plane gives $f=0$. Chord squared is twice the Wilson price divided by $\beta$, so the exponent in the price is $(3k-f)/2$. Bounded positive massive vacuum and observed densities at each fixed cutoff give this same exponent. This is a fixed-cutoff statement about the fine gauge marginal.
