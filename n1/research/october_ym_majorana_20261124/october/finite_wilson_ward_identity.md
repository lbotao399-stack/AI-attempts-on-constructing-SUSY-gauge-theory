# The regulated Wilson Hessian on the finite torus

At positive regulator $\mu$, the original bare Wilson determinant is one half the vector log determinant minus the ghost log determinant. Let $P$ be this function in the source's link coordinates near the identity. On every top path with four matching Wilson action jets, the second derivative of the regulated determinant at zero equals $D^2P(0)$. In a simple gauge group global conjugation invariance forces $DP(0)=0$. Consequently the term involving the second derivative of the gauge transformation drops out when local gauge invariance is differentiated twice. For every complex site field $y$ its lattice gradient has entries $y(x+\hat\mu)-y(x)$ along the directed links. In either slot, for every complex link field $v$,

$$
D^2P(0)[v,\mathrm{gradientA}\,y]
=D^2P(0)[\mathrm{gradientA}\,y,v]=0 .
$$

At site momentum $q$ the forward difference on direction $\mu$ multiplies the wave by $\exp(iq_\mu)-1$, with $q_\mu$ the source's angular lattice momentum. For arbitrary momenta of the two waves, contracting either slot of the finite Hessian with the corresponding vector of these four multipliers gives zero. On the same torus the Hessian's color matrix is a multiple of the source color metric at each fixed pair of momenta and directions. [Finite Ward identities](OctoberFiniteWard.lean) · [Color matrix](finite_two_wave_color_matrix.md)

The periodic torus of side $n$ has $n^4$ sites and $4n^4$ directed positive links. The site gradient vanishes precisely on constant site fields, since a field in its kernel is constant along each edge and a lattice path connects every pair of sites. Writing $G.\mathrm{lieDim}$ for the dimension of the source Lie algebra, rank-nullity gives

$$
\begin{aligned}
\dim_{\mathbb C}\ker(\mathrm{gradientA}) &= G.\mathrm{lieDim},\\
\dim_{\mathbb C}\operatorname{im}(\mathrm{gradientA}) &= (n^4-1)G.\mathrm{lieDim},\\
\dim_{\mathbb C}\bigl(\text{link fields}/\operatorname{im}(\mathrm{gradientA})\bigr)
  &= (3n^4+1)G.\mathrm{lieDim}.
\end{aligned}
$$

The Hessian descends to this quotient in both slots. Its rank on the quotient is a separate question. [Gradient kernel and quotient dimension](OctoberGradientKernel.lean)

For two waves of opposite momenta with the same color and link polarization, complex conjugation interchanges the arguments of the second Taylor coefficient. Its symmetry makes the coefficient real. Each unsigned permutation of the four lattice directions preserves the bare Wilson determinant germ. The Hessian evaluated at permuted link directions equals the Hessian at the original directions with the inverse permutation applied to the momenta. In particular an axial momentum leaves the three transverse diagonal responses equal. [Reality and permutation identities](OctoberFinitePolarization.lean)
