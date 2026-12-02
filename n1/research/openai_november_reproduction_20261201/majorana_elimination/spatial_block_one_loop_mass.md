# How much of the original one-loop gluino mass a spatial block integrates

Li Botao, human operator. OpenAI Codex and distinct OpenAI Codex AI reviewer `transfer_review`, [Issue 107][issue], Wilson–Majorana B08. Use the original normalization and zero-external-momentum scalar projection in the [Wilson mass calculation][pole]. Expand the [exact spatial block marginal](spatial_block_wilson_marginal.md) at flat exterior, take the thermodynamic limit at fixed block size $L$, then increase $L$. The following calculation includes the exchange graph of the induced four-gluino interaction.

## Scalar quadratic form on a color polarization

At nonzero midpoint momentum $k$ in the Brillouin zone use the source's $\widehat k_\mu=2\sin(k_\mu/2)$, $W=|\widehat k|^2/2$, and $D=W^2+\sum_{\mu\;\mathrm{axes}}\sin^2 k_\mu$. For the link polarization $a$ in the orthonormal axis basis, let $V(a)$ be the linear combination of the source vertices $V_\mu=\gamma_\mu\cos(k_\mu/2)-i\sin(k_\mu/2)$ with coefficients $a_\mu$. The free Wilson spin matrix is $D_W=W+i\sum_{\mu\;\mathrm{axes}}\gamma_\mu\sin k_\mu$. With the factor $2g^2$ removed ($g$ is the bare coupling), the tadpole and exchange graph together have scalar form
$$
 \langle a,K a\rangle=\tfrac12|a|^2+
   \tfrac14\operatorname{tr}\!\left[V(\bar a)D_W^{-1}V(a)\right].
$$
The bar conjugates the polarization coefficients only. The trace of one adjoint color generator vanishes and the quadratic vacuum term from the Pfaffian cancels in the normalized propagator. The exact Ward identity $V(\widehat k)=-iD_W$ kills the longitudinal and both mixed terms: the trace term with one input $\widehat k$ is minus the associated tadpole. On $\widehat k\cdot a=0$ the scalar part of both vertices vanishes. The three-gamma trace is zero and the two-gamma trace gives
$$
 \langle a,K a\rangle=\tfrac12 |a|^2+
   \frac{W}{D}\sum_{\mu\;\mathrm{axes}}\cos^2(k_\mu/2)|a_\mu|^2 .
$$
Since $D=2W+2\sum_{\mu<\nu\;\mathrm{axis\ pairs}}(1-\cos k_\mu)(1-\cos k_\nu)$, the bounds on the transverse subspace are $I/2\le K\le I$. Tracing over all four axes as in the source gives $\operatorname{tr}K/|\widehat k|^2=1/|\widehat k|^2+2/D$.

## Conditional Maxwell covariance and its complementary contribution

The linearized lattice curl $d(k)$ in midpoint frames is exterior multiplication by $i\widehat k$. Dividing by $|\widehat k|$ gives a partial isometry $J$ from transverse links onto exact faces (the range of the curl). Write $\Pi=JJ^*$ for the exact-face orthogonal projection. In the normalized Maxwell tangent law the face covariance is $\Pi$. On each length-$L$ cube the selected spatial columns of the curl form $d_{\rm cell}$; different cubes have disjoint incident plaquettes. Its Gram inverse is the covariance $\Gamma$ in the [block calculation, (3)](spatial_block_wilson_marginal.md). The direct sum of $d_{\rm cell}\Gamma d_{\rm cell}^*$ over cubes is an orthogonal projection $P\le\Pi$. In the linear Maxwell integral, completing the square in the selected links at specified exterior gives exactly this conditional face covariance. The residual component in $\Pi-P$ is the Gaussian conditional mean as the exterior varies. These components are independent. Equivalently, the projection of any exterior-dependent conditional mean onto the selected curl range vanishes by the normal equations. One can fix a spanning tree and four independent winding circulations using only frozen edges: all temporal links are frozen, and every spatial link on a temporal guard slice is frozen. This removes gradients and harmonic gauge potentials while leaving all selected variables free. The zero Fourier mode of a bounded-range link covariance contributes zero per site in the infinite-volume limit at fixed $L$.

Pull the mass form to faces by $T=JKJ^*/|\widehat k|^2$, with its zero mode omitted. Write $b_L$ for the stiffness coefficient supplied by the cell, and use the source's $b_{\rm pole}$ for the complete graph. If $V$ denotes the number of lattice sites in a periodic tiling, then
$$
 b_L=8\lim_{V\to\infty}\operatorname{Tr}(TP)/V,\qquad
 b_{\rm pole}-b_L=8\lim_{V\to\infty}\operatorname{Tr}(T(\Pi-P))/V.
 \tag{1}
$$
Here $8=2\beta g^2$ in the source's $\beta=4/g^2$ units. The trace is on one color's face space; the adjoint Casimir was already included in $2g^2$. In the volume average the zero-momentum diagonal spin projection reads only the diagonal Fourier blocks of the covariance, including for the periodic cell schedule. At fixed $L$ the kernel $P$ has finite range and period $L$. Its Fourier diagonal is bounded and continuous; the integrable singularity $|\widehat k|^{-2}$ gives convergence of the punctured Fourier sums (near zero sum over radial integer shells). This defines (1) without a massless zero-mode inverse. The normalization reproduces the source integral when $P=\Pi$.

There are $3(V-1)$ independent exact faces on the torus and $3(L-2)(L-1)^3$ independent selected columns per cube. The latter rank follows from the two temporal Dirichlet boundaries. The missing rank per site tends to
$$
 \delta=3-3(L-2)(L-1)^3/L^4\le15/L .
$$
On exact faces $T\ge I/32$ since $|\widehat k|^2\le16$. At $|\widehat k|\ge r$ the upper bound is $I/r^2$. At lower momenta use the three polarizations and $|\widehat k|\ge2|k|/\pi$. Integrating over the larger ball of radius $\pi r/2$ with normalized measure $d^4k/(2\pi)^4$ gives
$$
 \frac{\delta}{4}\le b_{\rm pole}-b_L
 \le \frac{3\pi^2r^2}{32}+\frac{8\delta}{r^2}
 \quad(r>0),\qquad
 b_{\rm pole}-b_L\le\pi\sqrt{3\delta}.
 \tag{2}
$$
With the source's certified $b_{\rm pole}>26057112/10^7$ and $L=2^{24}$ this gives $b_L>26005/10^4$. This is an analytic choice of $L$.

## Order of the missing contribution

A boundary trial gives $b_{\rm pole}-b_L\le C/L$ with an absolute constant $C$. Normalize plane-wave norms per lattice site. For a unit exact face in the two polarizations generated by spatial vectors perpendicular to the spatial part $\widehat k_s$, a spatial link potential of length $1/|\widehat k|$ suffices. Multiply it by a cutoff supported on the selected spatial edges, equal to one off collars of width $\ell$ and with first differences at most $C/\ell$. One may sample a common site cutoff at the initial endpoint, with a two-site guard on all faces. The discrete product rule bounds the squared curl error by
$$
 C\left(\ell/L+1/(L\ell|\widehat k|^2)\right).
$$
The collar contains at most $C\ell L^3$ plaquettes per cube; in it the target curl has bounded amplitude. Take $\ell$ to be the next integer above $1/|\widehat k|$, with minimum one, whenever it fits in a quarter cube. Otherwise use the zero trial. Thus the squared distance to the selected curls is at most $C\min(1,1/(L|\widehat k|))$.

The remaining unit face is purely electric in direction $\widehat k_s/|\widehat k_s|$. In space it is the gradient of a potential of amplitude $1/|\widehat k_s|$. Cutting off this potential on inner vertices by the same collar construction gives squared spatial gradient error at most $C\min(1,1/(L|\widehat k_s|))$, with uniformly bounded squared gradient norm. In each time interval subtract the mean from the unit time plane wave and sum its differences to obtain a Dirichlet temporal primitive. Use this primitive times the compact spatial gradient as the trial spatial links. Their magnetic curl vanishes. Their electric curl has precisely the mean-subtracted temporal profile. The squared lost mean is at most $\min(1,4/(L^2|\widehat k_0|^2))$ by the finite geometric series. Hence the squared projection loss is bounded by a constant times the sum of the spatial and temporal errors. Exceptional directions with $\widehat k_s=0$ are a null set in the limiting integral.

To bound (1), divide these three errors by $|\widehat k|^2$ using $K\le I$. For the first two polarizations the integral of $|\widehat k|^{-3}$ is finite in four dimensions. For the electric spatial error first integrate $1/|\widehat k|^2$ in time momentum, obtaining at most $C/|\widehat k_s|$; the remaining spatial integral of $|\widehat k_s|^{-2}$ is finite. For the temporal error the spatial integral of $1/|\widehat k|^2$ is bounded uniformly in $k_0$, and the one-dimensional integral of $\min(1,4/(L^2|\widehat k_0|^2))$ is at most $C/L$. Together with (2) this gives
$$
 0<\liminf_{L\to\infty} L(b_{\rm pole}-b_L)
 \ \le\limsup_{L\to\infty} L(b_{\rm pole}-b_L)<\infty,
 \qquad \liminf_{L\to\infty}L(b_{\rm pole}-b_L)\ge15/4 .
$$
This identifies the exterior share of the original perturbative mass graph. The original signed Ward numerator at the physical separation $N/3$ still requires an interacting remainder estimate on the proposed mass trajectory.

[Finite algebra and geometry replay](check_spatial_block_wilson_marginal.py).

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[pole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/one_loop_mass.md
