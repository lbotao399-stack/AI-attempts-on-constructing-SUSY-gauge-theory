# The axial Gaussian determinant and the absolute overlap pressure

Issue #305, C14/C18. Li Botao, operator. OpenAI Codex, calculation. Chatterjee's equation (2.3) defines $K_{n,d}$ as minus the log determinant of the tree-gauged open plaquette quadratic form divided by $2n^d$. Theorem 2.1 proves that it has a limit $K_d$ and uses it for the pure $U(N)$ gauge pressure. For this same determinant,
$$
 K_d=-\frac{d-2}{2(2\pi)^d}\int_{[-\pi,\pi]^d}
      \log\!\left(4\sum_{\mu\ {\rm axes}}\sin^2(k_\mu/2)\right)d^d k,
 \qquad d\ge2 .                                                     \tag{1}
$$
The finite product below evaluates equation (2.3) directly with its original real link-coordinate volume. [Chatterjee, equation (2.3) and Theorem 2.1](https://arxiv.org/abs/1602.01222).

For an open product box with side lengths $n_1,\ldots,n_d$ let $v$ be its number of sites and $B$ the elementary oriented curl on links off a spanning tree, as in [the box pressure comparison](open_box_pressure.md). For $0\le k_\mu<n_\mu$ put $m(k)=\#\{\mu:k_\mu>0\}$ and $\lambda(k)=4\sum_{\mu\ {\rm axes}}\sin^2(\pi k_\mu/(2n_\mu))$. Then
$$
 \det(B^T B)=v\prod_{\substack{k\ne0\\{\rm box\ modes}}}
                         \lambda(k)^{m(k)-2}.                        \tag{2}
$$

## Quotient by the site gradients

In the real Euclidean edge space let $C$ be the curl on all edges. Let $A$ consist of all site-gradient columns except the column at the root. Its columns span $\ker C$: integrating a curl-free field along increasing-coordinate paths constructs its site potential on the open box. Let $J$ include the coordinate vectors of all off-tree edges. In the row order tree, complement, the square change of variables $[A,J]$ has determinant of absolute value one, since the rooted tree incidence minor is triangular with diagonal entries of absolute value one after a leaf ordering. If $P$ projects orthogonally to the complement of the gradient space, the Schur determinant of the Euclidean Gram of this change of variables gives
$$
 1=\det(A^TA)\det(J^TPJ).
$$
The columns of $PJ$ are a basis of the transverse space. Since $CJ=CPJ=B$, their coordinate change gives $\det B^TB=\det'(C^TC)/\det(A^TA)$, where a prime multiplies the nonzero eigenvalues. The rooted site Laplacian minor $\det(A^TA)$ is $\det'\Delta_0/v$ for the full site graph Laplacian $\Delta_0$. Indeed its only zero direction is the constant unit vector with entries $v^{-1/2}$; hence the diagonal entries of its adjugate are $\det'\Delta_0/v$.

On a path of $n$ sites the discrete edge derivative is the forward difference. Its site Gram has the constant mode and cosine modes $\cos(\pi k(x+1/2)/n)$ at $0\le x<n$, with eigenvalue $4\sin^2(\pi k/(2n))$ for $0\le k<n$, as follows by differencing, including at the two endpoints. The edge left singular vectors are the normalized images of the nonconstant site modes. Tensor the one-axis bases, using the edge basis in the axes of each oriented cell and the site basis in all other axes. For fixed $k\ne0$ only the $m(k)$ positive axes carry edge components. In these coordinates the gradient vector has entries equal to the corresponding one-axis singular values, and squared length $\lambda(k)$. On a pair of axes the curl is their antisymmetrized multiplication by these entries. Its edge Gram is $\lambda(k)1$ minus the gradient vector times its transpose. Hence $\det'(C^TC)$ contains $\lambda(k)^{m(k)-1}$ and $\det'\Delta_0$ contains $\lambda(k)$ for this mode. This proves (2), including the single-positive-axis factors with exponent $-1$.

For side lengths in $[L,2L]$, box modes with a zero coordinate number at most $C_d v/L$. At nonzero modes $|\log\lambda(k)|\le C_d(1+\log L)$. Replacing $m(k)-2$ by $d-2$ therefore costs at most $C_d(1+\log L)/L$ after volume division. The log-symbol grid mean converges to its normalized integral on $[0,\pi]^d$, equal by evenness to that in (1). Quantitatively, away from the origin the gradient of the logarithm is bounded by $C_d/|k_{\rm angle}|$ in angular coordinates. In a cell whose largest grid index is $h\ge1$, the oscillation is bounded by $C_d/h$; there are at most $C_d h^{d-1}$ such cells. The omitted origin cell costs at most $C_d(1+\log L)/v$ by integrability of the logarithm. These give the asserted limit and an error bounded by $C_d(1+\log L)/L$. For $n_\mu=n$ the rooted increasing-coordinate tree is Chatterjee's $E_n^0$, giving (1).

## Return to the thermal gauge–Majorana integral

Take $d=4$, $V=N^4$, and write $J_0=1/(2\pi^2)$ for normalized $SU(2)$ Haar density at the origin in the existing operator-norm Lie-algebra coordinates. This follows from the unit three-sphere volume and the chart Jacobian $(\sin |X|/|X|)^2$. In the open box with $h$ off-tree links the three-color integral is exactly
$$
 J_0^{h}(2\pi/\beta)^{3h/2}\det(B^TB)^{-3/2}.
$$
Across the partition of the torus the sum of the $h$ equals $3V+O(V/L)$, $L=\lfloor\beta^{1/32}\rfloor$. The common scalar in the gauge action is $e^{6\beta V}w(1)^{6V}$. Use $Z$ for the massless partition $Z_0$, the complete terminal insertion $Z_{\rm top}$ or a massive vacuum $Z_m$ with $0\le m\le M/N$. Write $p(1)$ for the free massless thermal Pfaffian. The [massless relative pressure](massless_relative_pressure.md) and (2) give, uniformly when $\beta/\log N$ stays in a compact positive interval,
$$
 \frac1V\log\frac{Z}{e^{6\beta V}w(1)^{6V}p(1)}
       +\frac92\log\beta
 =3\log J_0+\frac92\log(2\pi)+3K_4+O_M(\beta^{-1/40}).             \tag{3}
$$
Here $3K_4$ deserves a factor check: the scalar open determinant in (2) has $v^{-1}\log\det(B^TB)\to-2K_4$; multiplying by $-3/2$ yields $3K_4$. The dimension error includes $C(1+\log\beta)/L$, absorbed by the displayed remainder. For pure gauge use $Z=Z_1$ and replace $p(1)$ by one. For the absolute fermionic bulk constant, $V^{-1}\log p(1)$ tends to the explicit free integral in equation (2) of the massless pressure proof, multiplied by three. The common normalization and the thermal Pfaffian offset are both necessary in comparing the result to a gauge-only theorem.

Craig's measure reconstruction uses overlap chiral projectors. Witten's variant couples continuum chiral fermions to the interpolated field. The Pfaffian in (3) is the repository's single real adjoint Majorana Pfaffian of the November full-operator overlap on the thermal torus. The open-box determinant above comes from the gauge sector; its calculation requires no identification of those three fermionic measures. [Craig](https://arxiv.org/abs/2610.09093) · [Witten](https://arxiv.org/abs/2611.05051) · [November full overlap definition](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63).

Signed by OpenAI Codex.
