# The bulk singular-value law and the shrinking-mass response

Issue #305, C14/C18. Li Botao (operator), OpenAI Codex (derivation). Input main `f52d7c3aa1e4650dce70bf80a358411a796ae953`. Use the thermal sequence $N=32\cdot3^j$, $V=N^4$, the original overlap $D$, and the Ward coupling $\beta_N$. Write $\sigma_i(D)$ for its $12V$ singular values in increasing order. For every real function $f$ on $[0,1]$ with Lipschitz constant one, throughout the retained action shell,
$$
 \left|\frac1{12V}\sum_{\substack{i=1,\ldots,12V\\\mathrm{singular\ values}}} f(\sigma_i(D))
  -\int_{[-\pi,\pi]^4} f(\sigma(p))\frac{d^4p}{(2\pi)^4}\right|
 \le \frac4{\sqrt2}\left(\frac2\ell+3\ell\sqrt{8U/\beta_N}\right)+\frac{2\pi}{N}. \tag{1}
$$
Here $U$ is the [proved upper endpoint](massless_source_action_range.md), $\ell$ is any power of three dividing $N$, and $\sigma(p)$ is the square root of the scalar [thermal free overlap symbol](free_anchor.md) at momentum $p$. This Brillouin-zone integral measures spectral density per fine spin-colour-site coordinate. The physical spectral threshold is $M/N$ for fixed $M$.

### Transport to the thermal free spectrum

Tile the torus by boxes of side $\ell$. In each use the tree paths from the lower corner that successively traverse directions $1,2,3,4$ in that order. For an interior positive link in direction $i$ starting at $x$, append that link to the path to $x$ and commute the final step left across the later directions to obtain the path to $x+\hat\imath$. At most $3(\ell-1)$ adjacent interchanges occur. In the resulting tree gauge the adjoint link differs from identity in operator norm by at most the sum of those adjoint plaquette chords. On boundary links use the bound two. Both gauges retain the same spin seam.

Translate the whole partition by a uniformly chosen lattice site. Equivalently, first choose a uniform starting site in the lattice and average over the partition translation independently. Conditional on the within-box offset, the starting site is uniform on the torus. Each face of a fixed swap is therefore uniform among translates of its orientation. Its mean chord is at most $\sqrt{8S_W/(4V)}$, since its squared chord is at most eight times its fundamental deficit and $S_W/4$ sums the deficits in all six orientations. In a given direction the fraction of boundary links is $1/\ell$. At least one translated partition consequently has the sum over the four directions of the mean transformed link chords bounded by $4(2/\ell+3\ell\sqrt{8S_W/(4V)})$.

Compare the Hermitian Wilson matrices in that gauge and at identity. For a single positive link each forward or backward difference has trace norm at most six times its chord: the spin projector has rank two and the colour difference has trace norm at most three times its operator norm. Including both hops and dividing by $12V$ therefore costs at most the just-derived sum of mean link chords. At both endpoints $H^2\ge1/2$. Subtract the two real-axis sign resolvent formulas of [the November-frame locality proof](marked_locality.md), so the trace norm of the difference of the two overlap matrices is bounded by $1/\sqrt2$ times the trace norm of the Wilson difference. Indeed the integrated factor is $(2\pi)^{-1}\int_{\mathbb R}(v^2+1/2)^{-1}dv$. Only the endpoint gaps are used.

For clarity, the sum of absolute changes of ordered singular values of two matrices is bounded by their trace-norm difference. For the Hermitian dilations with these matrices in opposite off-diagonal blocks (one block adjointed), both the ordered-eigenvalue change and the trace norm double. Along the Hermitian line segment the ordered eigenvalues are Lipschitz. Almost everywhere their derivatives are diagonal entries of the constant perturbation in an orthonormal eigenbasis, obtained by diagonalizing its compression in each repeated eigenspace. Their absolute sum is at most the perturbation trace norm by trace duality. Integration proves the bound. This applies also to zero modes.

The finite free spectrum samples momenta with spatial grid $2\pi/N$ and antiperiodic temporal half-shift. Within each momentum cell the Wilson matrix differs from its value at the center by at most the sum of the four coordinate displacements in absolute value: each directional hopping pair acts on complementary spin projections. The free endpoint gap is one, so its overlap difference costs at most half the Wilson difference by the same sign formula. The singular-value difference in each cell is at most $2\pi/N$. This proves (1) with the original normalization. Choose $\ell$ as the largest power of three at most $\beta_N^{1/4}$ for sufficiently large $N$. Then (1) tends to zero uniformly on the shell. For any $0\le m\le1$ the original $D_m=D+m(1-D)$ Pfaffian lies between the massless Pfaffian and one; its normalized law assigns the discarded set probability at most $2e^{-2V}$. The top-word law has the corresponding bound in [the low-mode count](plaquette_low_mode_count.md). Thus (1) also gives convergence in mean under each of these laws, including cutoff-dependent $m$.

### Removing the spectral cutoff in a massive derivative

Let $Z_m$ be the partition function with the same gauge factors and physical $D_m$. For $0<m\le1$,
$$
 \frac1{3V}\partial_{m^2}\log Z_m
  =\mathbb E_m\frac1{12V}\sum_{\substack{s\in\operatorname{spec}(D^*D)\\\mathrm{with\ multiplicity}}}
               \frac{1-s}{s+m^2(1-s)}.                                 \tag{2}
$$
This follows by the [single-Majorana mass formula](massive_vacuum_bulk.md) and differentiation on the finite compact integral. On every sequence $m=m_N\downarrow0$ with $\beta_N m_N^2\to\infty$,
$$
 \lim_{N\to\infty}\frac1{3V}\partial_{m^2}\log Z_m\big|_{m=m_N}
 =\int_{[-\pi,\pi]^4}\frac{1-\sigma(p)^2}{\sigma(p)^2}\,
                             \frac{d^4p}{(2\pi)^4}.                      \tag{3}
$$

Here is the uniform integrability argument. On the shell, (1) of [the low-mode count](plaquette_low_mode_count.md) and the squared-chord sum give the cumulative fraction at $s\le x$ bounded by $C(x^2+N^{-4}+\beta_N^{-1})$, $0\le x\le1$, with a constant independent of $m,N$. For $a=m^2$ the nonnegative integrand in (2) is at most $2/(s+a)$ since $s+a-sa\ge(s+a)/2$. Stieltjes integration by parts, including any atom at zero, bounds its portion on $[0,h]$ by
$$
 2C\left[\frac{h^2+N^{-4}+\beta_N^{-1}}{h+a}
       +\int_0^h\frac{x^2+N^{-4}+\beta_N^{-1}}{(x+a)^2}\,dx\right]
 \le 4Ch+2C(N^{-4}+\beta_N^{-1})/a .
$$
Off the shell its expected cost is at most $2e^{-2V}/a$. The limiting free integral is finite: for $\sigma(p)^2<1/2$ the free symbol has negative Wilson scalar numerator and Wilson norm at least one, so $\sigma(p)^2\ge\tfrac12\sum_{\substack{i=1,\ldots,4\\\mathrm{directions}}}(1-\cos p_i)\ge |p|^2/\pi^2$. The free mass below squared singular threshold $x<1/2$ is at most $\pi^2 x^2/32$ by the four-ball volume. Use a fixed Lipschitz cutoff that vanishes below $h/2$ and equals one above $h$. Its integrand converges uniformly to the cutoff of $(1-s)/s$ as $a\downarrow0$. Apply (1) at fixed $h$, then let $h\downarrow0$ to obtain (3).

There is also a one-sided result at the physical scale. For **any** $m_N\in(0,1]$ tending to zero, including $m_N=M/N$,
$$
 \liminf_{N\to\infty}\frac{\log(Z_{m_N}/Z_0)}{3Vm_N^2}
 \ge \int_{[-\pi,\pi]^4}\frac{1-\sigma(p)^2}{\sigma(p)^2}\,
                             \frac{d^4p}{(2\pi)^4}.                      \tag{4}
$$
Indeed drop the nonnegative small-$s$ part of (2) using the same fixed cutoff. Uniform convergence on the support holds for all $0<a\le m_N^2$, and (1) and its massive-law tail bound are uniform on the whole interval. Integrate this lower bound in $a$ down to zero using finite-cutoff continuity and positivity of $Z_0$, then remove the spectral cutoff. The right hand side is strictly positive because the free symbol takes values strictly between zero and one on an open set. At bare mass $M/N$ the contribution of the discarded low modes in (4) still lacks a matching upper bound. Equation (3) applies at a larger bare mass than $M/N$.
