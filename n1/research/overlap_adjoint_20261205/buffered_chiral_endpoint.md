# Exact continuum spectral weight of the weak-coupling chiral comparison

Issue #305, adjoint overlap B02. Li Botao (operator), OpenAI Codex. Fix physical side $\ell>0$, lattice spacing $a=\ell/N$, and a complex smooth time smearing $h$ with compact support in $(0,\ell/2)$, constant in space. Use the source $F_h$ of [the chiral bilinear calculation](fixed_resolution_chiral_reflection.md), extended linearly in the test function. Take $\beta\to\infty$ first at each permitted $N$, and then $N\to\infty$. This order is fixed throughout. The first limit is the free normalized Gram form by [the sixteen-orbit residue](reflected_weak_coupling_limit.md); these sources are insensitive to center signs. The result for the diagonal is
$$
 3\left|\int h(t)\,dt\right|^2+
 6\sum_{\substack{n\in\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ momenta}}}
 \frac{
 \left|\int h(t)e^{-2\omega t/\ell}\,dt\right|^2+
 e^{-2\omega}\left|\int h(t)e^{2\omega t/\ell}\,dt\right|^2}
 {(1+e^{-\omega})^2},\qquad \omega=2\pi|n|.
$$
The time integrals run from $0$ to $\ell/2$. This strictly positive quadratic form for $h\ne0$ fixes a positive comparison margin for any finite linearly independent dictionary of these physical smearings.

## Thermal Fourier calculation

At the free field the centered one-point traces vanish exactly. The mixed term is obtained by summing the squared Hilbert–Schmidt norm of the positive-to-negative chiral block between each reflected pair of time slices, weighted by $a^2\overline{h(as)}h(at)/2$. This uses the two distinct unit site weights before extending linearly to complex $h$. The spatial Fourier transform is unitary and $h$ is spatially constant, so the trace adds each spatial momentum once. In the donor notation of [the fixed-period inverse](ward_mass_compact_residue.md), set $p=(2\pi n/N,k)$ with $k$ antiperiodic. The vector part of $D^{-1}$ is
$$
 V(p)=-i\gamma\cdot\sin p\,(R+b-1)^{-1},\qquad
 b=\sum_{\substack{1\le\mu\le4\\\mathrm{axes}}}(1-\cos p_\mu),
 \qquad R^2=(b-1)^2+|\sin p|^2 .
$$
The scalar contact disappears between opposite chiralities. Reflection across $t=1/2$ gives a signed slice difference $1-s-t$. Reversing this difference changes the sign of the temporal vector contribution; the chiral squared norm below is the same for either sign. The physical support gives a positive distance from both reflection planes, uniformly for all sufficiently large $N$.

Here are explicit bounds justifying passage from finite thermal sums to the continuum symbol. Write spatial momenta in the principal cube. With $u_\mu=1-\cos p_\mu$, $R^2=1+2\sum_{\mu<\nu\;\mathrm{axis\ pairs}}u_\mu u_\nu$, so $R\ge1$ and
$$
 R+b-1\ge b\ge 2|p|^2/\pi^2 .
$$
The first time derivative of the denominator is bounded by $C|k|$ and its second derivative by $C$, with $C$ independent of $N$: differentiate the expression for $R^2$, use $R\ge1$, $u_\mu\le2$, and $|\sin k|\le|k|$. Differentiating the numerator and quotient then gives $\|\partial_k^j V(p)\|\le C_j |p|^{-1-j}$ for $j=0,1,2$ off the origin. For $n\ne0$ this periodic function is smooth in $k$. Integrating its second derivative gives at most $2C_2 |2\pi n/N|^{-2}$. Two integrations by parts bound the integral Fourier coefficient at any nonzero integer $d$ by $C |2\pi n/N|^{-2}/d^2$. In the discrete antiperiodic temporal transform sum the aliases $d+lN$, $l\in\mathbb Z$, with signs $(-1)^l$. When $d/N$ stays a fixed distance from the integers the result is at most $C_{\rm supp}/|n|^2$. Its square is summable over the three-dimensional integer grid. The zero spatial mode was evaluated exactly in the [free thermal anchor](fixed_resolution_chiral_reflection.md); its squared norm contributes $3a^2|\sum_{t\;\mathrm{time\ slices}}h(at)|^2$.

For fixed $n\ne0$ and fixed temporal mode $k=(2l+1)\pi/N$, Taylor expansion at the origin gives
$$
 \frac1N V(2\pi n/N,k)\ \longrightarrow\
 \frac{-2i\gamma\cdot(2\pi n,(2l+1)\pi)}
 {|2\pi n|^2+((2l+1)\pi)^2}.
$$
The factor two comes from the literal half-normalized overlap. On either temporal-frequency tail $|l|>L$ in the principal cube the summand before its phase has norm bounded by $C/(1+|l|)$ and successive differences by $C/(1+|l|)^2$, from the first derivative estimate. The partial geometric sums of the phases are bounded by $2/|1-e^{2\pi i d/N}|$. Discrete summation by parts gives a tail bounded by $C_{\rm supp}/L$ uniformly in $N$; the same argument applies to the continuum series. This proves convergence to the thermal Fourier series uniformly in the buffered time lag, meaning the difference from its value at $d/N$ tends to zero. The spatial square-summable majorant and the physical time Riemann sums then permit taking both limits in the quadratic form.

For $0<x<1$ the scalar antiperiodic Green function of $-\partial_x^2+\omega^2$ is
$$
 \frac{e^{-\omega x}-e^{-\omega(1-x)}}{2\omega(1+e^{-\omega})}.
$$
This follows by summing the signed integer translates of $e^{-\omega|x|}/(2\omega)$; equivalently its Fourier denominator is $\omega^2+((2l+1)\pi)^2$. Applying the temporal derivative $-2\gamma_4\partial_x$ and the spatial multiplier $-2i\gamma\cdot(2\pi n)$ to this scalar function yields the two spin residues $\gamma_4\mp i\gamma\cdot(n/|n|)$ multiplying $e^{-\omega x}$ and $e^{-\omega(1-x)}$, each divided by $1+e^{-\omega}$. Their chiral blocks are orthogonal in Hilbert–Schmidt inner product, since $(\gamma_4\pm i\gamma\cdot(n/|n|))^2=0$. The squared norm of each spin block is four, using the rank-two chiral trace and the vanishing chiral trace of $\gamma_4\gamma_j$ for spatial $j$. Three colors and the factor $1/2$ give six for each squared exponential. Taking $x=(s+t-1)/N$ yields the asserted factorization into physical time integrals. Finite $N$ seam signs do not affect the squared norm.

## A strictly positive comparison margin

If the displayed limit vanishes, its zero mode implies $\int h(t)dt=0$. The modes $n=(k,0,0)$ for each integer $k\ge1$ imply $\int h(t)e^{-4\pi kt/\ell}dt=0$. The pushforward of the finite complex measure $h(t)dt$ by the injective coordinate $e^{-4\pi t/\ell}$ therefore annihilates all polynomials on a compact real interval. Uniform polynomial density implies the measure is zero and $h=0$. More quantitatively, for a finite independent family the row vectors of these moment readings span the dual of its coefficient space, since their common kernel is zero. A finite subcollection already spans. Their positive weights in the first formula give a finite Gram lower bound by its smallest eigenvalue. This yields a positive margin depending only on the physical dictionary and $\ell$, uniform for the free comparison at sufficiently large cutoffs by entrywise convergence and polarization.

At the interacting running coupling the same normalized dictionary differs by the [signed matrix integral of connected plaquette-energy insertions](reflected_weak_coupling_limit.md). A uniform negative change smaller than the comparison margin is sufficient for eventual positivity in this dictionary. Estimating that integral on the prescribed running family remains open, as does the corresponding upper bound for its physically normalized correlators.

Signed by OpenAI Codex.
