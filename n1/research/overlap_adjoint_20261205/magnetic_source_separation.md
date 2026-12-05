# Landau degeneracy separates the homogeneous mass test from the actual source

Issue #305, C14, untwisted thermal adjoint overlap, main input `5d3cf602455d5b6c8211b55625a2f04f5bea3fd4`. Li Botao (operator), OpenAI Codex (derivation). Use $N=32\cdot3^j$, $V=N^4$, the original running $\beta=4\log N/K_0$ and the fixed terminal rank $r=12\cdot32^4$. The physical terminal top density is $T_b$, $b=N/32$, the massless fine vacuum density is $p_0$, and $G_3(m)$ is the [same-field three-mass comparison](compensated_massless_endpoint.md). For each fixed $0<\rho<1$, there are positive-measure sets with $\beta E/V\to9/2$, $E=S_W/4$, on which
$$
 T_b\le C_r p_0,\qquad
 {G_3(\rho/N)\over G_3(1/N)}\le\exp[-c_\rho N^2/\sqrt\beta],
 \qquad
 {G_3(1/N)\over p_0}\ge\exp[c N^2/\sqrt\beta].                 \tag{1}
$$
Constants may depend on a fixed temporal holonomy margin. The first estimate controls every physical terminal word with its contacts. The second fails the proposed homogeneous two-mass margin on the very same sets, even after integrating numerator and denominator over each set.

### Many physical modes at a nonzero thermal gap

Use the [explicit magnetic cell and index proof](magnetic_flux_multiplicity_review.md). In the $12$ plane tile a cell of side $n$, the least $2\cdot3^k\ge (2\pi^2\beta)^{1/4}$. Put one unit of diagonal fundamental flux through that cell, and multiply its second-direction links at first coordinate $s$ by $\exp[i(-1)^s\theta\sigma_3]$. The angle satisfies
$$
 \cos(2\theta)={1-9/(2\beta)\over\cos(2\pi/n^2)},\qquad
 \beta E/V=9/2 .
$$
The two charged adjoint lines have continuum two-dimensional index of absolute value two. On the fixed smooth cell the [lattice index theorem](https://link.springer.com/article/10.1007/s11005-026-02080-w) and the gapped homotopy from dimensionless mass $M/n$ to one transfer this to the actual Wilson mass. Adding the alternating term continuously and turning on either spatial Bloch phase preserves the gap throughout, since the largest plaquette chord tends to zero. For the auxiliary static block at $p_3=p_4=0$, each charged line has two two-spin copies, giving at least $8(N/n)^2$ kernel directions across all spatial cell characters. The two **physical** time momenta $p_4=\pm\pi/N$ each shift the Wilson matrix from this auxiliary block by at most $\pi/N$. The half-sign resolvent formula with gap $1/\sqrt2$ costs at most $\pi/(\sqrt2N)$ in Dirac norm. These two physical subspaces supply at least $16(N/n)^2$ singular directions below $3/N$. Their temporal wave functions have precisely the two specified Fourier momenta. Identity temporal links give a lower gap $\sin(\pi/N)/14$ on the whole fine space by the [static Fourier estimate](static_source_review.md).

### Stability on complete fluctuating layers

In the distributed temporal-root coordinates fix a holonomy margin $\delta>0$ as in [the thermal layer estimate](thermal_layer_source_control.md). Keep all initial spatial links within fundamental chord $c/N$ of the magnetic base, for any fixed $c>0$. On each Fourier block this and the site-dependent temporal roots change the overlap from the central comparator by at most $C_{c}/N$ by the uniform Wilson gap. The two auxiliary magnetic test spaces embedded at $p_4=\pm\pi/N$ thus span a space on which the static reference $D_*$ has norm at most $C_{c}/N$. Its vectors $v$ satisfy
$$
 \|v\|_{\ell^\infty_{\rm time}\ell^2_{\rm space}}
 \le\sqrt{2/N}\,\|v\|_2
$$
by the two Fourier factors and orthogonality. Now allow arbitrary spatial offsets on whole layers subject to $\sum_t e_t\le c_\delta$ in those same coordinates. The reference Green estimate and the Wilson-resolvent estimate in the thermal proof bound $\|D_*^{-1}(D-D_*)\|_{\ell^\infty\to\ell^\infty}\le C_\delta\sum_t e_t$. Take $c_\delta$ small enough that for $A=1+D_*^{-1}(D-D_*)$, $\|A^{-1}-1\|_{\ell^\infty\to\ell^\infty}<1/(2\sqrt2)$. For every test vector put $u=A^{-1}v$. Then
$$
 \|u-v\|_2\le\sqrt N\,\|(A^{-1}-1)v\|_{\ell^\infty}
 \le\tfrac12\|v\|_2,\qquad
 \|D u\|_2=\|D_*v\|_2\le (2C_c/N)\|u\|_2 .
$$
In particular the singular multiplicity survives changes much larger than $1/N$ on many complete layers. The lower gap $1/(C_\delta N)$ from the same theorem also survives. On the positive-trace holonomy caps there is no fundamental center jump. The change in the normalized Wilson energy $E/V$ is bounded by $C(c+1+\sum_t e_t)/N$ by telescoping the four links per face. Hence $\beta E/V\to9/2$ uniformly. Decreasing $c_\delta$ gives strict fundamental collars throughout at sufficiently large $N$. These choices permit perturbations of order $1/\sqrt\beta$ on a number of complete time layers growing as $\sqrt\beta$. The exact conditional Haar coordinates give positive volume.

### Testing the two integrals on the same gauge fields

The lower gap gives $T_b/p_0\le(1/2+32C_\delta)^{r/2}$. For a squared singular value $u$, the scalar contribution to $G_3(1/N)/p_0$ is $f(v)^{1/4}$, where $v=(1-u)/(N^2u)$ and $f(v)=(1+v)^3(1+3v)/(1+2v)^3$. It is at least one. On each of the $16(N/n)^2$ directions just constructed, $v\ge v_*>0$ at large $N$, with $v_*$ independent of $N$. Since $f$ increases strictly on $(0,\infty)$, these factors give at least $f(v_*)^{4(N/n)^2}$. For the second inequality in (1) every factor of $G_3(\rho/N)/G_3(1/N)$ is at most one. On the indicated directions
$$
 \sup_{v\in[v_*,\infty)} {f(\rho^2 v)\over f(v)}<1,
$$
by strict increase, continuity and the endpoint limit $\rho^2$. Finally $n^4\le162\pi^2\beta$. This proves (1) and the associated restricted integral comparisons. The [rank-limited terminal comparison](terminal_profile_floor.md) avoids the growing number of physical mass deformations in (1).

The [original-measure estimate](static_source_review.md) gives logarithmic rate $-9$ in units $V\log N$ for the entire region of bounded temporal variation and fixed holonomy margin, allowing arbitrary magnetic base links. Thus (1) rules out a uniform fieldwise comparison of the homogeneous mass test with the physical source in this region. It gives no failure of the unrestricted homogeneous integral test, and the unrestricted physical C14 estimate remains open.

Signed by OpenAI Codex.
