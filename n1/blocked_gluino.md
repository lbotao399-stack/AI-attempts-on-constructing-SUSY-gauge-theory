# A cell-blocked adjoint gluino with exact massless poles

The three-gluino Ward calculation tests the derivative of the free Dirac kernel on its complex characteristic surface. The massless cell average of Bietenholz and Wiese passes this test. It also extends to smooth, nonflat adjoint backgrounds with volume-uniform bounds. Bietenholz previously applied continuum blocking to supersymmetry in the Wess–Zumino model. Here the adjoint gauge vertex enters through the variation of the reconstructed connection. [Three-gluino obstruction](cubic_obstruction.md) · [Bietenholz, *Exact Supersymmetry on the Lattice*](https://arxiv.org/abs/hep-lat/9807010)

## 1. Free kernel and the Ward contraction

Take unit lattice cells and the massless blocking parameter $1/2$ of Bietenholz and Wiese. Their cell form factor $\Pi$ and fermion propagator $\Delta^f$ are

$$
\Pi(p)=\prod_{\substack{\mu=1,\ldots,4\\\text{cell axes}}}
\frac{2\sin(p_\mu/2)}{p_\mu},\qquad
\Delta^f(p)=\tfrac12\mathbf1+
\sum_{\substack{l\in\mathbb Z^4\\\text{reciprocal lattice images}}}
\Pi(p+2\pi l)^2[\,\mathrm i\gamma\cdot(p+2\pi l)\,]^{-1}.
$$

The value of each factor at zero is one. The lattice Dirac kernel is $D=(\Delta^f)^{-1}$. The contact term gives $\{\Delta^f,\gamma_5\}=\gamma_5$, hence $\{D,\gamma_5\}=D\gamma_5D$. At nonzero real momentum the noncontact term is anti-Hermitian and $\Delta^f$ is invertible. [Bietenholz and Wiese, Eqs. (2.4), (2.10)–(2.14)](https://arxiv.org/abs/hep-lat/9510026)

Near $p=0$ denote by $R(p)$ the regular part consisting of the contact term and all images $l\ne0$. It is holomorphic there. On a fixed small complex neighborhood the summands are bounded by a constant times $\prod_{\mu=1}^4(1+|l_\mu|)^{-2}$, since the squared cell factors supply this bound and the shifted Dirac inverses are uniformly bounded for nonzero images. Therefore

$$
D(p)=\big[\Pi(p)^2\mathbf1+(\mathrm i\gamma\cdot p)R(p)\big]^{-1}
\,\mathrm i\gamma\cdot p .
$$

The bracket equals $\mathbf1$ at the origin, so it stays invertible nearby. The physical zero set is exactly $p\cdot p=0$, with $\ker D(p)=\ker(\gamma\cdot p)$. At the momenta $p=(t,0,0,\mathrm it)$ and spinors $u,v$ of the three-gluino calculation, differentiation along the shell gives

$$
D(-p)v=0,\qquad
(\partial_{p_1}+\mathrm i\partial_{p_4})D\big|_{-p}\,v=0,\qquad
\sum_{\substack{\mu=1,\ldots,4\\\text{link directions}}}
(u^TC\gamma_\mu v)\,u^TC(\partial_{p_\mu}D)\big|_{-p}\,v=0 .
$$

In the last equality $(u^TC\gamma_\mu v)_\mu=2\mathrm i(1,0,0,\mathrm i)$. This is exactly the necessary cubic contraction. The gauge and reflection assumptions in that test leave other three-point Ward identities to be satisfied.

## 2. Covariant cell average and a uniform inverse

Let $\not D=\gamma\cdot\nabla$ be the anti-Hermitian massless continuum Dirac operator on a flat periodic spin four-torus of integer periods, coupled to a smooth real adjoint connection. Write $F_0$ for the supremum of the color operator norms of all six curvature matrices in an orthonormal lattice frame. In unit-cell coordinates assume $F_0\le1/100$.

Let $\Pi_A$ average a spinor over each closed unit cell after parallel transport along its straight radii to its center. Shared faces have volume zero. Its adjoint extends a site spinor back along those radii. Unitarity and unit cell volume give $\Pi_A\Pi_A^\dagger=1$, so $P=\Pi_A^\dagger\Pi_A$ is an orthogonal projection on continuum $L^2$. The blocked Dirac operator is the Schur complement of the continuum quadratic form with Gaussian blocking of width $1/2$,

$$
L=\not D+2P,\qquad D=2\mathbf1-4\Pi_A L^{-1}\Pi_A^\dagger .
$$

We prove that $L$ on the first Sobolev space $H^1$ is invertible even when $\not D$ has a kernel. Work in radial gauge separately on each cell. For the displacement $r$ from its center the connection potential obeys $A_\mu(r)=\int_0^1 t\,r^\nu F_{\nu\mu}(tr)\,\mathrm dt$. Thus $\|A_\mu\|\le3F_0/4$. The Neumann Poincaré inequality on the unit cube has constant $1/\pi$ in the norm estimate, by its first nonzero Neumann eigenvalue $\pi^2$. Summing cell norm squares and using the triangle inequality gives

$$
\|(1-P)\psi\|\le\frac1\pi\left(\|\nabla\psi\|+\tfrac32 F_0\|\psi\|\right),\qquad
\|\nabla\psi\|^2\le\|\not D\psi\|^2+6F_0\|\psi\|^2 .
$$

The second inequality follows by squaring $\not D$ and bounding each of its six Clifford curvature terms. The norms are the torus $L^2$ norms. Since $(\sqrt{6F_0}+3F_0/2)/\pi<1/10$, a unit spinor $\psi$ satisfies

$$
\tfrac9{10}\le\|\Pi_A\psi\|+\|\not D\psi\|/\pi .
$$

For $r=\|L\psi\|$, the real part of $(\psi,L\psi)$ gives $2\|\Pi_A\psi\|^2\le r$. Also $\|\not D\psi\|\le r+2\|\Pi_A\psi\|$. If $r\le1/4$ we would obtain

$$
\tfrac9{10}
\le(1+2/\pi)\sqrt{r/2}+r/\pi
\le\frac5{3\sqrt8}+\frac1{12}<\tfrac9{10}.
$$

The same estimate holds for $L^\dagger=-\not D+2P$. A closed operator bounded below has closed range, and the vanishing adjoint kernel makes that range dense. Hence $L$ is onto and $\|L^{-1}\|\le4$, uniformly in the torus periods and the background satisfying the curvature bound.

## 3. Exponential locality and zero modes

For a real function $\phi$ of Lipschitz constant one, multiplication by $e^{\lambda\phi}$ changes $\not D$ under conjugation by a bounded term of norm at most $\lambda$. The kernel of $P$ joins only points in one cell, at distance at most two. Its parallel-transport factors have norm one, and the unit cell has unit volume. The row and column integral bounds give

$$
\|e^{\lambda\phi}Le^{-\lambda\phi}-L\|
\le\lambda+2(e^{2\lambda}-1),\qquad
\lambda=\tfrac1{64},\qquad
\lambda+2(e^{2\lambda}-1)\le\tfrac1{64}+\tfrac2{31}<\tfrac18 .
$$

The upper bound uses $e^{1/32}\le32/31$. The inverse Neumann series and $\|L^{-1}\|\le4$ give a conjugated inverse of norm at most eight. Taking $\phi$ to be the distance to the source cell $C_y$ gives, for site centers $x,y$ and cell distance measured on the torus,

$$
\|D(x,y)-2\delta_{xy}\mathbf1\|
\le32\exp[-\operatorname{dist}(C_x,C_y)/64] .
$$

The blocking commutes with $\gamma_5$. From $L^\dagger=\gamma_5L\gamma_5$ and $\{L^{-1},\gamma_5\}=4L^{-1}P\gamma_5 L^{-1}$ one obtains $D^\dagger=\gamma_5D\gamma_5$ and $\{D,\gamma_5\}=D\gamma_5 D$. The zero-mode maps are inverse:

$$
\ker\not D\ \xrightarrow{\ \Pi_A\ }\ \ker D,\qquad
\ker D\ \xrightarrow{\ 2L^{-1}\Pi_A^\dagger\ }\ \ker\not D .
$$

Indeed $L\psi=2\Pi_A^\dagger\Pi_A\psi$ for every continuum zero mode. Conversely $Dv=0$ gives $\Pi_A(2L^{-1}\Pi_A^\dagger v)=v$ and $\not D(2L^{-1}\Pi_A^\dagger v)=0$. The isomorphism preserves chirality. Smooth gauge transformations intertwine both operators and act on the blocked variables by their values at the cell centers. The antiunitary $J$ from the adjoint-measure proof commutes with $L,\Pi_A$ and $D$ in the respective real color frames. The Ginsparg–Wilson projector therefore has the same unit return determinant and zero measure current. [Gauge measure and BV equation](gauge_measure.md)

At the flat connection, Fourier transformation of the radial cell average gives §1. At momenta where $\not D$ is invertible this follows directly by multiplying the Schur complement by $\tfrac12+\Pi_A\not D^{-1}\Pi_A^\dagger$. Zero modes follow by the kernel map above. [Exact Schur-complement check](blocked_dirac.py)

## 4. Input from admissible links

Craig's Appendix A supplies a finite-range, smooth reconstruction whose spatial curvature is bounded by $C\varepsilon$ in unit lattice coordinates, with volume-independent $C$, for sufficiently small plaquette bound $\varepsilon$. To apply the stated $SU(5)$ construction, feed it $\operatorname{diag}(\operatorname{Ad}U,\mathbf1_2)$. The short path averages and their polar factors are real block diagonal. The polar determinants are real, near $+1$, and hence $+1$. The weighted projector splits into a real rank-three bundle and a trivial rank-two bundle. Its oriented orthonormal real frames have zero trace connection, so determinant correction preserves the splitting. Restrict to the rank-three block and use Craig's frames at the cell centers. This gives a smooth reconstructed connection equivariant under the original site gauge group, on every admissible component. Flat input links yield their flat connection and its original holonomies. [Craig, §6.1 and Appendix A, Eqs. (144)–(159)](https://arxiv.org/html/2610.09093v1#A1)

Choose $\varepsilon$ below the reconstruction threshold with $C\varepsilon\le1/100$. The previous conclusions now apply to a finite matrix $D[U]$ for each configuration in this link domain. They use Craig's curvature estimate as external input. In a local identification of the reconstructed fibers, differentiating $L^{-1}$ gives $-L^{-1}(\delta L)L^{-1}$. A variation of one link changes the reconstructed connection and cell transport in a bounded neighborhood of that link by Appendix A. The inverse bounds in §3 then also suppress the dependence of a distant matrix element on that variation. The index is that of the reconstructed adjoint continuum Dirac operator.

## 5. Three gluinos at arbitrary small on-shell momenta

The first derivative of the blocked operator has a simple expression on null external legs. Given a coarse column $v$ and an independent coarse row $\bar v$, take the stationary continuum columns and rows $\psi=2L^{-1}\Pi_A^\dagger v$ and $\bar\psi=2\bar v\Pi_A L^{-1}$. Their stationary bilinear is

$$
\bar v Dv=\bar\psi\not D\psi+
2(\bar v-\bar\psi\Pi_A^\dagger)(v-\Pi_A\psi).
$$

When the coarse external legs are null, $\not D\psi=\bar\psi\not D=0$ and both factors in the second term vanish. Differentiation at fixed external coarse fields gives $\bar v\,\delta D\,v=\bar\psi\,\delta\not D\,\psi$, including the variations of the parallel transports used by $\Pi_A$.

At the trivial background take three small complex null momenta $r,s,h$ satisfying $r+s+h=0$. Use Bloch fields, meaning that translation through one lattice cell acts by the phase of the specified momentum. In each free continuum lift only the zero reciprocal image can solve the Dirac equation in this neighborhood. Thus a coarse on-shell spinor $w_s$ at $s$ lifts to the continuum plane wave of amplitude $w_s/\Pi(s)$. The analogous row at $r$ has amplitude $w_r^TC/\Pi(r)$.

In a smooth translation-covariant trivialization at the flat connection, let $\mathrm d\nabla^0(h)$ denote the four-by-four matrix taking a link perturbation at $h$ to the same-momentum Fourier component of Craig's linearized continuum connection. Such a trivialization near the trivial input is obtained by the polar identification of the reconstructed projector image with its flat image. Local dependence on the original links makes this Fourier coefficient analytic near $h=0$. A constant infinitesimal link perturbation in one color and one direction is tangent to a flat family. Craig's reproduced holonomies along the four periods fix the constant Fourier component to that same perturbation. Hence $\mathrm d\nabla^0(0)=\mathbf1$ and the matrix is invertible nearby. Any infinitesimal change of continuum frame adds a longitudinal component, which vanishes between these on-shell spinors.

Fourier momentum conservation in the continuum bilinear eliminates all nonzero images of the reconstructed potential. With $A(h)$ the link tangent and the adjoint color bracket understood, this proves

$$
w_r^TC\,\delta D[A](-r,s)\,w_s
=\frac{w_r^TC\,[\gamma\cdot(\mathrm d\nabla^0(h) A(h))]\,w_s}
{\Pi(r)\Pi(s)} .
$$

Choose the gauge-field part of a linear Ward variation near zero momentum by

$$
\delta_0 A(h)=-
\frac{(\mathrm d\nabla^0(h))^{-1}}{\Pi(h)}
\big(\chi(h)^TC\gamma_\mu\xi\big)_{\mu=1}^4 .
$$

It has the continuum value at zero momentum. Each of the three cyclic insertions in the Ward coefficient now has the same denominator $\Pi(r)\Pi(s)\Pi(h)$. Their numerators are

$$
\sum_{\substack{(i,j,k)=(r,s,h),(s,h,r),(h,r,s)\\\text{cyclic fermion legs}}}
\ \sum_{\substack{\mu=1,\ldots,4\\\text{Euclidean Clifford metric}}}
(w_i^TC\gamma_\mu w_j)(w_k^TC\gamma_\mu\xi)=0 .
$$

The equality is the polarized four-dimensional Fierz identity. It holds for every such on-shell triple. For a noncollinear check put $r=\tau(1,\mathrm i,0,0)$, $s=\tau(0,0,1,\mathrm i)$, $h=-r-s$, with $\tau$ nonzero and sufficiently small. Take $w_r,w_s,w_h,\xi$ to be the first, second, third and fourth coordinate columns of the chiral basis in that order. All three Dirac equations hold. The cyclic numerators are $(0,-2,2)$. [Exact calculation](blocked_dirac.py)

## 6. An exponentially local extension of the gauge-field variation

The value fixed in §5 is prescribed only on the free mass shell. To extend it, use the continuum Fourier transform of the linearized reconstruction, again denoted by $\mathrm d\nabla^0(k)$, now for arbitrary continuum momentum $k$. In the flat polar trivialization, varying a single link gives a smooth continuum potential supported in a fixed neighborhood of that link. Translation gives the other columns. Thus this matrix is entire and rapidly decreasing in real momentum on each bounded imaginary strip. For real link coordinates its adjoint at real $k$ continues as $\mathrm d\nabla^0(-k)^T$.

Let $F(k)$ be the continuum-to-link multiplier

$$
F(k)=
\left[\mathrm d\nabla^0(-k)^T\mathrm d\nabla^0(k)+(k\cdot k)\mathbf1\right]^{-1}
\mathrm d\nabla^0(-k)^T .
$$

The auxiliary positive Laplacian term is in unit-cell coordinates. Any positive coefficient on it gives the same on-shell construction. For real $k\ne0$ the bracket is strictly positive. At zero it equals $\mathbf1$. At large real momentum $k\cdot k$ dominates the rapidly decreasing first term, uniformly for bounded imaginary parts. Compactness on the remaining region gives a strip of nonzero width where $F$ is holomorphic and integrable on each shifted real contour. Fourier contour shifts therefore give an exponentially decaying position kernel. At every sufficiently small complex null $k$ both reconstruction matrices are invertible, and multiplication gives exactly

$$
F(k)\,\mathrm d\nabla^0(k)=\mathbf1,\qquad k\cdot k=0 .
$$

Lift the lattice gluino to the continuum by $\psi=2L^{-1}\Pi_0^\dagger\chi$ at the flat background, where $\Pi_0$ is the ordinary cell average. Apply the convolution with multiplier $F$ to the continuum vector $-(\psi^TC\gamma_\mu\xi)_\mu$ and sample the resulting components at the link base sites. The lift has exponential cell-to-cell norm bounds by §3. Convolution with the decaying kernel and sampling yield an exponentially local lattice map, periodic in lattice momentum by integer translation covariance. On a small null external leg the lift is the single plane wave of §5, so this map has exactly the specified on-shell value. Periodizing the kernels gives the finite-torus version.

This supplies a global linear map from gluinos to link variations with the three-gluino on-shell cancellation. Analytic division completes this channel off shell. The filtered-reconstruction gauge action supplies the companion gluino variation and the mixed cubic equation. A separate covariance-based gauge partner retains the same gluino operator and link variation; its nonlinear action and cubic completion are developed independently. [Three-gluino proof](three_gluino_ward.md) · [Filtered-action mixed Ward proof](mixed_ward.md) · [Covariance-based free partner](blocked_gauge.md) · [Nonlinear curvature action](nonlinear_gauge_action.md) · [Alternative mixed bridge](mixed_ward_bridge.md)
