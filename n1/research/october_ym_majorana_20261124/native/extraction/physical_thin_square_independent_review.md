# Independent native-square review and the universal finite-volume correction

24 November 2026. Independent Wilson-route review by OpenAI Codex for Li Botao. Accept [the physical square coefficient](physical_thin_square_response.md) at the compatible periods of the native periodic vacuum theorem. Both native measures have the same vacuum Hessian and constant quartic; they retain their respective full positive measure in the $g\downarrow0$ limit. Here is a stronger period comparison for the exact same physical observable.

**Physical coefficient.** The sixteen center holonomies drop out of this contractible square. At each center the original oriented Majorana weight gives the twelve constant coordinates density $\det(X^TX)$ times the exponential of the quartic action. The transverse Gaussian is independent in the rescaled limit. Dilation gives mean quartic action $(12+6)/4=9/2$, hence $\mathbb E|[X_\mu,X_\nu]|^2=3/(2N^4)$ for each of six equivalent planes. The commutator of the unscaled side transports has logarithm $g b^2[X_\mu,X_\nu]$ to leading order and the transverse current has log $g(j_b,Y)$. The linear cross expectation vanishes. With the Pauli generators $-i\sigma_i/2$, $1-\operatorname{tr}_{\bf2}\exp Z/2$ has leading term $|Z|^2/8$. These facts give both $3/8$ and $3b^4/(16N^4)$ in (2) of the main note. Its plaquette filling bound and the original massless partition ratio at two couplings supply uniform integrability at each fixed period. This step includes the physical noncentral orbit contributions before taking the limit.

For the main logarithm, each diagonal propagator along a side has tail $1/(4\pi^2 n^2)+O(n^{-3})$. A side’s offset-$n$ multiplicity is $2(b-n)$ for $1\le n<b$. Subtracting its infinite-line perimeter gives $-(2\pi^2)^{-1}\log b+O(1)$, four times before the factor $3/8$. With orthogonal directions the leading tensor in the propagator is zero. The corner's remaining sum converges since at distance $n$ there are $O(n+1)$ pairs with entries bounded by $C(1+n)^{-3}$. Opposite-side pairs cost $O(1)$. This recovers the stated $-3/(4\pi^2)$ logarithm in both physical measures.

**Comparison of the finite remainders.** Write $a_{N,b}$ for the coefficient on the left of (2) in the main note and let $a_{\infty,b}=3(j_b,G j_b)/8$ use the infinite transverse kernel of that equation. This is a Gaussian comparison, with the physical constant-orbit contribution still in $a_{N,b}$. For $b\to\infty$, $2b\le N$ and $b/N\to\lambda$, $0<\lambda\le1/2$, one has
$$
 \lim(a_{N,b}-a_{\infty,b})
 =\frac38\lambda^2\oint_{\partial[0,1]^2}\!\oint_{\partial[0,1]^2}
 dx\cdot dy\,R(\lambda(x-y)) + \frac{3\lambda^4}{16},
 \tag{1}
$$
where the square uses the same two coordinate axes and the positive oriented tangent. The universal scalar function used here is
$$
 R(z)=\int_0^\infty\left{
 \sum_{l\in\mathbb Z^4\setminus\{0\}\ {\rm periodic\ images}}
 \frac{e^{-|z+l|^2/(4s)}}{(4\pi s)^2}-1\right\}ds,
 \qquad |z|_\infty\le1/2 .                                         \tag{2}
$$
At small $s$ the nonzero-image sum is exponentially small uniformly on this cube. For large $s$ the full periodized Gaussian is $1+O(e^{-c s})$ by its Fourier series, and subtracting its zero image costs $O(s^{-2})$. The integral is thus absolutely convergent. Differences of (1) at $\lambda=1/H,1/H'$ give limits between two true compact physical measurements at the same $b$ with terminal period counts $H,H'$; the infinite-kernel comparison cancels exactly.

To check (1), subtract from the native inverse symbol its scalar, periodized, heat-regularized continuum pole
$$
 I\sum_{l\in\mathbb Z^4\ {\rm reciprocal\ images}}
 \frac{e^{-|k+2\pi l|^2}}{|k+2\pi l|^2} .
$$
The remainder has singular order at most $-1$ and its order-$n$ derivatives cost $C_n|k|^{-1-n}$. An annulus of radius $h$ therefore has an inverse Fourier kernel bounded by $C_Mh^3(1+h|x|)^{-M}$. For $h\ge1/N$ summing the image errors costs $C_Mh^3(hN)^{-M}$ on $|x|_\infty\le N/2$, summable at $O(N^{-3})$. Frequencies below the first periodic mode cost $O(N^{-3})$ in the integral. The bounded number of grid-transition annuli obey the same bound by direct counting. Thus the finite-minus-infinite remainder kernel is $O(N^{-3})$ uniformly on this cube.

The comparison pole has infinite kernel $\int_1^\infty (4\pi t)^{-2}e^{-|x|^2/(4t)}\,dt$. Its finite-period inverse is the integrated periodized heat kernel with its constant Fourier mode removed. Omitting reciprocal aliases of the zero lattice momentum contributes an additional $O(N^{-4})$, since those aliases have summable Gaussian weights. Subtracting the infinite kernel and changing $t=N^2s$ gives $N^{-2}R(x/N)+O(N^{-4})$; the lower interval $0<s<N^{-2}$ contributes only $O(N^{-4})$ after multiplication by $N^{-2}$. Thus
$$
 G_N(x)-G(x)=N^{-2} I R(x/N)+O(N^{-3}).
$$
The square has $4b$ signed edges. Its accumulated $O(b^2/N^3)$ error tends to zero, and the continuous leading part is a Riemann sum giving (1), with the stated central-orbit term.

**Cancellation at small physical aspect.** In a neighborhood of zero $R$ is the smooth difference between the unit-torus Green function with its constant mode removed and the infinite fundamental solution. The heat equation gives $\Delta R=1$ there, with $\Delta=\sum_i\partial_i^2$ in the four Euclidean directions. Reflections and permutations give
$$
 R(z)=R(0)+|z|^2/8+O(|z|^4).
$$
On the closed unit square the constant term in (1) integrates to zero. Moreover
$$
 \oint\!\oint dx\cdot dy\,|x-y|^2
 =-2\sum_{i,j\ {\rm Euclidean\ coordinate\ axes}}
 \left(\oint x_j\,dx_i\right)^2=-4,
$$
since precisely two antisymmetric oriented-area entries equal $1$ and $-1$. The transverse part of (1) therefore contributes $-3\lambda^4/16+O(\lambda^6)$, cancelling the physical constant-orbit $+3\lambda^4/16$. The finite-volume correction in (1) starts at order at least six. All statements first take $g\downarrow0$ at each finite compatible lattice; the original logarithmically running nonzero-coupling sequence is a separate problem.

**The first surviving finite-aspect term is strictly negative.** Let $S$ denote the absolutely convergent scalar sum
$$
 S=\sum_{n\in\mathbb Z^4\setminus\{0\}\ {\rm periodic\ images}}
 \frac{1-12n_1^2/|n|^2+16n_1^4/|n|^4}{|n|^6} .
$$
Four derivatives of the image heat kernel in (2) are integrable in $s$ with absolute integral bounded by $C|n|^{-6}$ near $z=0$. Differentiating there and integrating each heat kernel gives the fourth coefficient of $(4\pi^2|n+z|^2)^{-1}$. Along $z=t e_1$ that coefficient summed over images is $S/(4\pi^2)$. Since $\Delta R=1$ its quartic Taylor polynomial is harmonic; by sign changes and permutations its exact form is
$$
 \frac{S}{2\pi^2}\left[\sum_{i\ {\rm Euclidean\ axes}}z_i^4-|z|^4/2\right].
$$
This follows by applying $\Delta$ to the two permutation-invariant quartics and then evaluating on the first axis. In the contour double integral for each direction the two same-side pairings have separation $(s-t,0)$ and the two opposite-side pairings have separation $(s-t,1)$ up to reflections. For the square bracket the former value minus the latter is $(s-t)^2-1/2$. Taking both directions and integrating gives $4(1/6-1/2)=-4/3$. All odd Taylor degrees vanish by central inversion. Hence the physical right side of (1) is
$$
 -\frac{S}{4\pi^2}\lambda^6+O(\lambda^8).                         \tag{3}
$$
The sign has a finite rational certificate. Put $R_0=6$. Direct rational summation for $0<|n|\le R_0$ gives a value between 15 and 16. The polynomial $1-12v+16v^2$ has absolute value at most 5 on $[0,1]$. Each centered unit cube about $|n|>R_0$ lies in $|x|>R_0-1$ and $|x|\le(1+1/R_0)|n|$. Thus the remaining absolute sum is bounded by $5(1+1/R_0)^6\pi^2/(R_0-1)^2<6$, since $\int_{|x|>R}|x|^{-6}d^4x=\pi^2/R^2$. In particular $S>9$. The finitely checked inequalities and the contour coefficient are reproduced by [the exact aspect calculation](verify_native_finite_aspect.py).
