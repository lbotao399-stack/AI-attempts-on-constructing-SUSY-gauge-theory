# Perimeter and corner terms in the actual periodic native thin-square response

Use either native compact gauge measure with the exactly massless positively oriented adjoint Majorana, zero angles, and a periodic cubic torus of $N^4$ fine cells with $N\in3\mathbb N$. Take a square of side $b=3^j$ in two distinct coordinate directions $\mu,\nu$ with $2b\le N$ and $b\mid N$. Let $W_b$ be one half of the fundamental trace of its ordered holonomy. This is the elementary retained plaquette after $j$ actual successive thin-edge gauge blocks. Then
$$
 \lim_{g\downarrow0}\frac{1-\langle W_b\rangle_{N,g,0}}{g^2}
 =\frac32\, b\,\frac{1}{(2\pi)^3}
   \int_{[-\pi,\pi]^3}
     (e_\mu,H_g(k)^+e_\mu)\big|_{k_\mu=0}\,d^3 k
       -\frac{3}{4\pi^2}\log b+O(1).
 \tag{1}
$$
The $O(1)$ is uniform for all such $b,N$. The integral uses the native unit-coupling gauge Hessian and the usual transverse inverse, with the zero set omitted in the integral. It is finite and strictly positive and is the same for every axis. In particular one can take $N=H b$ at any fixed integer $H\ge2$: this is an interacting gauge-invariant physical loop of fixed size $\ell/H$ on the physical torus of side $\ell$. At each finite $N$ the weak-coupling derivative is taken first. The result extends the [single Gaussian momentum test of thin blocking](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/research/stage30_20261124/perturbative/thin_edge_covariance.md) to the unconditioned original normalized measure, the true traced physical loop, and a universal next term.

## Exact weak-coupling coefficient under the physical normalization

Use the [native massless vacuum theorem, §§1–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/weak_coupling_measure.md). At each of the sixteen central flat holonomies the constant Pauli links have leading logarithms $\sqrt g X_\rho$ and the transverse mean-zero fluctuations have logarithms $gY_\rho(x)$. Their limiting laws are independent. Each color of $Y$ is the mean-zero transverse Gaussian with covariance $(H_g^\perp)^{-1}$. The twelve entries of the constant $4\times3$ matrix $X$ have density proportional to
$$
 \det(X^TX)\exp\!\left[-\frac{N^4}{2}
          \sum_{\rho<\sigma\;\mathrm{planes}} |[X_\rho,X_\sigma]|^2\right].
$$
The based and four-corner actions agree in both their transverse Hessian and this constant quartic. Both have the same small-field coercivity and the Majorana factor is identical. Thus the rescaled convergence proof of that theorem applies route by route. Fundamental center seams cancel on the contractible loop.

Write $j_b$ for its oriented unit link current and $(j_b,Y)$ for the signed sum of link fluctuations around the boundary. Expanding the logarithm of the loop on bounded rescaled variables gives
$$
 g^{-1}\log U_{\partial \square_b}
     \longrightarrow (j_b,Y)+b^2[X_\mu,X_\nu].
$$
In fact all constant linear terms cancel, the ordered constant word is the group commutator of $e^{b\sqrt g X_\mu}$ and $e^{b\sqrt g X_\nu}$, and each mixed $X,Y$ word has higher order at fixed $N,b$. For $T_i=-i\sigma_i/2$ the leading fundamental $1-W_b$ is one eighth of the squared Pauli logarithm. To pass this expansion through the full normalized integral, fill the square by its $b^2$ actual thin plaquettes with the required parallel transports. The triangle inequality and Cauchy--Schwarz give $0\le1-W_b\le C b^2\sum_{p\in\square_b}\|1-U_p\|^2\le C b^2 S_g$ by the [original physical action coercivity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/plaquette_coercivity.md). For $0<c<1$ the expectation $\langle e^{c S_g/g^2}\rangle$ is exactly $Z_0(g/\sqrt{1-c})/Z_0(g)$, bounded as $g\downarrow0$ at fixed $N$ by the actual massless vacuum asymptotic. This gives uniform integrability through noncentral gauge orbits and along the commuting tails of $X$. No unnormalized or quenched Gaussian replaces the physical law.

The cross term in the squared Pauli logarithm has zero mean. Under the constant matrix law the expectation of its exponent's quartic is $18/4$, by differentiating its normalization under real dilation: the dimension is twelve and $\det(X^T X)$ has degree six. Symmetry on six planes yields $\mathbb E|[X_\mu,X_\nu]|^2=3/(2N^4)$. Consequently the exact finite-cutoff coefficient is
$$
 \lim_{g\downarrow0}\frac{1-\langle W_b\rangle_{N,g,0}}{g^2}
    =\frac38\,(j_b,G_N j_b)+\frac{3b^4}{16N^4}.
 \tag{2}
$$
Here $G_N$ is a **single-color** lattice Gaussian inverse, with constant mode excluded. For $q_\rho(k)=e^{ik_\rho}-1$, take its symbol at nonzero momentum $k$ to be $(H_g(k)+q(k)q(k)^\dagger)^{-1}$. The current has discrete divergence zero and zero mean. The extra longitudinal inverse has no effect on (2).

## The lattice Green function and the period error

Let $G(x)$ denote the inverse Fourier coefficients on the infinite lattice of the same symbol away from zero, with measure $d^4k/(2\pi)^4$. By [the original native Hessian expansion, §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/gauge_block.md), $H_g(k)=|k|^2 I-kk^T+O(|k|^3)$ and is analytic there. Thus the gauge-fixed inverse has singular part $I/|k|^2$ and remainder of order $|k|^{-1}$, whose order-$n$ derivatives cost $C_n|k|^{-1-n}$. The positive gauge-fixed matrix is bounded away from zero on every exterior closed annulus. With a smooth cutoff at the origin the Fourier transform of the leading part is $I/(4\pi^2|x|^2)$ up to faster-decaying terms; this follows from the four-dimensional Laplace fundamental solution and convolution with the rapidly decreasing transform of a cutoff identically one near zero. For the remainder use a smooth dyadic annulus at frequency $h$. Integration by parts bounds its kernel by $C_M h^3(1+h|x|)^{-M}$. Summing annuli gives
$$
  G_{\rho\sigma}(x)=\frac{\delta_{\rho\sigma}}{4\pi^2|x|^2}
                        +O((1+|x|)^{-3}),\qquad x\ne0 .
 \tag{3}
$$

There is also a uniform period estimate $|G_N(x)-G(x)|\le C/N^2$ when $|x|_\infty\le N/2$. On an annulus of frequency $h\ge c/N$, the full kernel there costs $C_M h^2(1+h|x|)^{-M}$. The periodization differences at $x+Nl$ with nonzero integer $l$ sum to $C_M h^2(Nh)^{-M}$ at $M>4$ on this cube. Summing dyadically costs $C/N^2$. Frequencies below the first nonzero periodic mode have continuous integral bounded by $C/N^2$ and no discrete term; the boundedly many transition annuli at $h$ of order $1/N$ have the same estimate by direct summation. This proves the asserted bound with constant-mode removal as in (2). The link displacements in the square lie in the specified cube. Its $4b$ oriented links therefore give
$$
 |(j_b,G_N j_b)-(j_b,G j_b)|\le C b^2/N^2 .
 \tag{4}
$$

## Straight, opposite, and corner contributions

For one side in the $\mu$ direction put $u_\mu(n)=G_{\mu\mu}(n\hat\mu)$ and $c_\mu=\sum_{n\in\mathbb Z}u_\mu(n)$. The sum converges absolutely by (3); $u_\mu$ is real and even since the diagonal Fourier symbol is real and the real lattice Hessian obeys momentum conjugation. Its value $c_\mu$ equals the integral in (1). Indeed averaging the diagonal symbol in its three transverse momenta defines a continuous one-dimensional function at $k_\mu=0$: on a transverse ball of radius $r$ its integral is bounded uniformly by $Cr$ since the pole is of order two. Its absolutely summable Fourier coefficients are $u_\mu(n)$. At $k_\mu=0$ the vector $e_\mu$ is orthogonal to $q$, so this slice of the inverse is its physical transverse value. Permutation symmetry gives the same $c_\mu>0$ for all axes.

The complete self-pairing of this side equals
$$
 \begin{aligned}
 \sum_{r,s=0}^{b-1}u_\mu(r-s)
 &= b c_\mu-2\sum_{n=1}^{b-1}n u_\mu(n)
                  -2b\sum_{n=b}^\infty u_\mu(n)\\
 &= b c_\mu-\frac{1}{2\pi^2}\log b+O(1).
 \end{aligned}
$$
In the second line the order-$n^{-3}$ error in (3) is summable after multiplication by $n$. Each pair of opposite parallel sides has separation $b$, so the absolute sum of its $b^2$ entries is bounded. Its oriented double sum tends, up to its orientation sign, to $(4\pi^2)^{-1}\int_0^1\int_0^1[1+(s-t)^2]^{-1}\,ds\,dt=(4\pi^2)^{-1}(\pi/2-\log2)$ before the transpose pairing is added. Each pair of adjacent perpendicular sides is bounded because the leading tensor in (3) is diagonal and the remaining corner sum is dominated by $C\sum_{n\ge0}(n+1)/(1+n)^3$. Thus the four sides of the closed gauge-invariant loop give
$$
 (j_b,G j_b)=4b c_\mu-\frac{2}{\pi^2}\log b+O(1).
$$
Combining with (2),(4) proves (1). In particular a common bounded weak-coupling $g^2$ coefficient for this retained gauge observable is impossible as the number of true edge blocks increases. On a sequence with $b g^2\to\infty$, the exact bounded variable $0\le1-W_b\le2$ also precludes a uniform extrapolation of the fixed-cutoff quadratic response at its relative leading size. The calculation itself takes no joint limit on the nonzero logarithmic trajectory.

## Ordered distribution of the holonomy fluctuation

The same normalized proof determines an entire fluctuation law in the ordered limit. At fixed eligible $b,N$ use the principal Pauli logarithm off the central cut; its value on that Haar-null cut may be specified arbitrarily. The small-coupling central chart gives convergence in distribution of $g^{-1}\log U_{\partial\square_b}$, in the root frame used there, to an isotropic three-vector Gaussian of covariance $(j_b,G_N j_b)I_3$ plus the independent vector $b^2[X_\mu,X_\nu]$. The full unconditioned law of this based loop is invariant under conjugation and both limiting vectors are rotationally invariant under the common residual adjoint color. Thus the same law holds in an arbitrary fixed root frame. Since $\mathbb E|b^2[X_\mu,X_\nu]/\sqrt b|^2=3b^3/(2N^4)\le3/(32b)$ and $(j_b,G_Nj_b)/b\to4c_\mu$, the successive limit of $\log U_{\partial\square_b}/(g\sqrt b)$, first $g\downarrow0$ and then $b\to\infty$ with any $N\ge2b$, is the centered isotropic three-dimensional Gaussian of covariance $4c_\mu I_3$. In particular the successive limiting law of $8(1-W_b)/(4c_\mu b g^2)$ is the chi-square law with three degrees of freedom. This describes the whole leading fluctuating holonomy under the genuine massless compact normalization in these ordered limits.
