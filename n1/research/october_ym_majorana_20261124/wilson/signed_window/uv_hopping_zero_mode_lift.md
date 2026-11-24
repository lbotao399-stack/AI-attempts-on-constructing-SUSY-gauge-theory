# The finite-amplitude hopping scale change at a continuum Dirac zero

OpenAI Codex, native-route reviewer, for Li Botao. Use the actual signed-window hypotheses, ordered external gluino hopping links and slow common microscopic comparison of the [finite-background theorem](uv_hopping_finite_amplitude.md). Let $A$ be the stated real smooth compactly supported connection. For **every real** $s$ let $k$ be the complex dimension of the square-integrable kernel of the continuum adjoint four-spinor Dirac operator $D_A=\gamma_\mu\nabla_\mu$, where $\nabla_\mu=\partial_\mu+s\operatorname{ad}A_\mu$ in this note. Then on that common window
$$
 \lim_{N\to\infty}[\Gamma_N(sA;\rho R)-\Gamma_N(sA;R)]
 =
 \frac{\log\rho}{12\pi^2}
 \int_{\mathbb R^4}\sum_{\mu<\nu\ {\rm coordinate\ planes}}
       -2\operatorname{tr}_{\bf2}\big(F_{\mu\nu}(sA)^2\big)\,d^4x
       +\frac{k}{2}\log\rho .
$$
Here $\rho>0$ is fixed, $R\to\infty$ and $R,\rho R\le L_N$. The normalized compact source integrals at the two actual backgrounds are positive eventually. The additional term occurs only at an actual square-integrable nullspace. The result does not require that the compact Birman–Schwinger eigenvalue be semisimple.

**Left and right nullspaces.** Put $V=s\gamma_\mu\operatorname{ad}A_\mu$, an anti-Hermitian smooth compactly supported multiplication. Choose a bounded box $\Omega$ containing its support with a positive collar and put $M=I+G_\Omega V$, with $G_\Omega$ the compressed free inverse in the preceding theorem. Both $G_\Omega$ and $V$ are anti-Hermitian, so $M^*=I+V G_\Omega$. The right nullspace consists of restrictions to $\Omega$ of the full $D_A$ zero modes. The function extending each such restriction is $\psi=-G_0(V\psi)$ on $\mathbb R^4$, with $G_0$ the whole-space free inverse. The left nullspace is precisely the span of $V\psi$ over those same modes: the map is injective by the extension formula, maps into $\ker M^*$, and both dimensions agree by the compact Fredholm index zero. Elliptic regularity makes each $\psi$ smooth. Differentiating its free-kernel representation outside a larger box gives $|\partial^\alpha\psi(x)|\le C_\alpha(1+|x|)^{-3-|\alpha|}$. Since the exterior free Dirac equation implies the exterior free Laplace equation, the function
$$
                   W_A\psi=-\tfrac12\sum_{\mu\ {\rm axes}}\nabla_\mu^2\psi
$$
is smooth and compactly supported inside $\Omega$.

**The true Wilson defect on a sampled zero mode.** Put $h=1/R$ and denote by $D_{h,A}$ the infinite-lattice Wilson matrix with the specified ordered links and lattice operator multiplied by $h^{-1}$. Denote its free version by $D_{h,0}$ and put $V_h=D_{h,A}-D_{h,0}$. Sample smooth continuum functions at the lattice sites, using the original box restriction when indicated and the factor $h^2$ for the isometric counting-norm coordinates. Equivalently one may use the unweighted sampled values in the following pointwise estimates and the site measure $h^4$. The actual forward covariant shift of a smooth test is its covariant Taylor expansion along the link, with first two terms $h\nabla_\mu$ and $h^2\nabla_\mu^2/2$ beyond its value; the reverse shift has the reversed odd powers. This follows by differentiating the exactly path-ordered parallel translation of the test along the line. Substitution in the forward and reverse Wilson hopping projectors yields, at the samples of a zero mode,
$$
 (D_{h,A}\psi_h)(x)=h(W_A\psi)(x)+r_h(x),\qquad
 |r_h(x)|\le C h^2(1+|x|)^{-6}.
$$
Here $x$ denotes the physical lattice site in unweighted coordinates. On a fixed enlarged box this is Taylor's remainder through the second covariant derivative. Outside it the connection vanishes, and the third and higher ordinary derivatives needed in the remainder have the displayed decay. The Wilson coefficient of the second derivative is exactly $-1/2$.

Let $G_{h,0}$ be the free inverse on the whole lattice in these units; its counting kernel is $hG(z)$ at integer displacement $z$. For each fixed $h$, $G_{h,0}D_{h,0}\psi_h=\psi_h$ in $\ell^2$: the sampled mode is in $\ell^2$, the free Fourier symbol is invertible except at the zero momentum point of measure zero, and $D_{h,0}\psi_h=D_{h,A}\psi_h-V_h\psi_h$ is summable at this fixed $h$. Its convolution also defines the identity distributionally. The sampled $V_h$ is supported strictly inside the box together with its nearest neighbors, so for $M_h=I+G_{h,0}|_\Omega V_h$ and the restricted sample $e_h$ of $\psi$ one has
$$
             M_h e_h=\left.G_{h,0}D_{h,A}\psi_h\right|_\Omega .
$$
On $x\in\Omega$, convolution of $r_h$ costs $O_\Omega(h^2)$ pointwise: the bound $|G(z)|\le C(1+|z|)^{-3}$ gives
$$
   h\sum_{z\in\mathbb Z^4\ {\rm sites}}
       (1+|z|)^{-3}(1+|x+hz|)^{-6}\le C_\Omega.
$$
Sum up to a fixed multiple of $h^{-1}$ first, then use the integrable far tail. Thus the same $O(h^2)$ bound holds in the physical box $L^2$ norm. On the compactly supported smooth $W_A\psi$, the [free compressed $S_8$ convergence](uv_hopping_finite_amplitude.md) and convergence of its sampled input in $L^2$ give
$$
              h^{-1}M_h e_h\ \longrightarrow\
                     (G_0 W_A\psi)|_\Omega\quad\text{in }L^2 .
$$
Box boundary cells enter only this strong sampling convergence; no claim of order-$o(h)$ convergence for a piecewise constant interpolation is made.

The induced map from right nullspace to left cokernel is nonsingular. In the full $L^2$ pairing the compact supports and the zero-mode extension give
$$
 \big\langle V\psi_i,G_0 W_A\psi_j\big\rangle
 =\big\langle\psi_i,W_A\psi_j\big\rangle
 =\tfrac12\sum_{\mu\ {\rm axes}}
          \big\langle\nabla_\mu\psi_i,\nabla_\mu\psi_j\big\rangle .
$$
The boundary terms at infinity vanish by the decay above. The Hermitian Gram matrix is strictly positive: a zero vector of its form gives a square-integrable covariantly constant spinor, whose norm would be constant on $\mathbb R^4$.

**Stabilizing the Fredholm determinant.** In the common box Hilbert space choose orthonormal column matrices $E,Q$ for $\ker M,\ker M^*$; the left columns are invertible linear combinations of the $V\psi_i$. Sample and orthonormalize to get isometries $E_h,Q_h$ converging to them in norm. The finite Gram normalizations tend to the identity, so the limit just proved gives $h^{-1}M_hE_h\to B$, with columns $(G_0 W_A\psi_i)|_\Omega$ in the chosen right basis. Extend the lattice perturbation by zero off its embedded cell space, so $M_h$ is the identity there. The operator $M+QE^*$ is invertible, by the two orthogonal decompositions into the kernels and their complements. The stabilized $M'_h=M_h+Q_h E_h^*$ converges to it in operator norm and in the $S_8$ norm of the perturbations. Its inverse is therefore bounded uniformly and converges in norm. The finite-rank determinant factor in taking away $Q_h E_h^*$ is
$$
 \begin{aligned}
 I-E_h^*(M'_h)^{-1}Q_h
   &= E_h^*(M'_h)^{-1}M_h E_h,\\
 h^{-1}\big[I-E_h^*(M'_h)^{-1}Q_h\big]
   &\longrightarrow Q^* B .
 \end{aligned}
$$
Indeed $Q^*(M+QE^*)=E^*$. The determinant of the right side is nonzero by the positive covariant-gradient form with the two basis changes accounted for.

For $H_h=M_h-I$ use $P_7(H)=\sum_{j=1}^7(-1)^jH^j/j$. At each finite box discretization the exact regularized determinant ratio between $M_h$ and $M'_h$ is the finite-rank determinant just displayed times
$$
       \exp\operatorname{Tr}\big[P_7(H_h)-P_7(H_h+Q_hE_h^*)\big].
$$
In every term of the polynomial difference at least one factor is the rank-$k$ insertion. Those insertions converge in trace norm, all other factors in operator norm. The exponential therefore has a finite nonzero common limit. The regularized determinant of $M'_h$ also has a finite nonzero limit by $S_8$ continuity and invertibility of its limit. Consequently
$$
                 |\det\nolimits_8 M_h|=h^k(c_{A,s,\Omega}+o(1)),
                 \qquad 0<c_{A,s,\Omega}<\infty .
$$
The case $k=0$ is the previous invertible result. For two spacings $1/R$ and $1/(\rho R)$ the log modulus difference of the regularized determinant is therefore $-k\log\rho$. Multiplication by the Majorana factor $-1/2$ gives $+(k/2)\log\rho$.

**Back to the original compact integral.** The seven ordinary traces and their source-degree remainders require no continuum invertibility and give exactly the same curvature-square term as in the finite-amplitude theorem. At each fixed $R$ the free lattice Pfaffian is positive also in this exceptional case, by the real unitary Wilson null-vector argument there. Its lower bound on large $R$ now includes $R^{-k/2}$ in addition to $\exp(-C_{A,s}(1+R^4))$. The same $e^{-j^{10}}$ entire-polynomial comparison on the box of radius $j^2$, for $R,\rho R\le j=L_N$, still gives eventual positivity and an $o(1)$ error after taking the two original signed logarithms. This proves the stated formula with all the actual deformed hopping links.
