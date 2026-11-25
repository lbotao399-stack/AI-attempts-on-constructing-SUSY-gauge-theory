# Finite two-wave color matrix

Fix a positive torus side, two lattice momenta $q_0,q_1$, and two link directions $d_0,d_1$. Let $P$ be a real function of the link variables, analytic at zero and invariant there as a germ under every constant group conjugation. The source's $\mathrm{noteAt}(P,2)$ is the complex multilinear extension of $D^2P(0)/2!$. Evaluating it on the two specified Fourier waves with free real color polarizations gives a complex-valued bilinear form. Each of its real and imaginary parts is an adjoint-invariant real bilinear form $B$ on the source color space.

For colors $u,x,y,z$, differentiating $B(\operatorname{Ad}_{\exp(tu)}x,\operatorname{Ad}_{\exp(tu)}y)=B(x,y)$ at $t=0$ gives

$$
B([u,x],y)=-B(x,[u,y]),
\qquad B([x,y],z)=B(x,[y,z]).
$$

Together these identities give

$$
B([x,y],z)=B(x,[y,z])
=-B(x,[z,y])
=B([z,x],y)
=B(z,[x,y]).
$$

Thus the subspace of $v$ satisfying $B(v,z)=B(z,v)$ for every $z$ contains every bracket. It is consequently an ideal. The source simple Lie algebra has a nonzero bracket, so this ideal is the whole color space. Its invariant symmetric form theorem makes $B$ a real multiple of the source inner product, with normalization

$$
\langle x,y\rangle_{\mathbb R}
=-\frac{\operatorname{Re}\operatorname{tr}(G.\mathrm{colorMat}(x)G.\mathrm{colorMat}(y))}
{G.\mathrm{repDim}}.
$$

In the source orthonormal color basis, $i,j$ label the two wave colors, $k$ is any fixed basis label, and $\delta_{ij}$ is the supplied color metric. Combining the real and imaginary parts yields

$$
\mathrm{noteAt}(P,2)\bigl(\mathrm{glyph}(q,(i,j),d)\bigr)
=\delta_{ij}\,\mathrm{noteAt}(P,2)\bigl(\mathrm{glyph}(q,(k,k),d)\bigr).
$$

Both momenta and both directions stay fixed throughout the calculation. [Lean proof](OctoberColorMatrix.lean)

On the original top Wilson path, this color decomposition holds together with the two lattice Ward identities and descends to the quotient by site gradients. [Quotient dimension and direction dependence](finite_wilson_ward_identity.md)
