# Independent two-supercurrent calculation and the cubic annular test

OpenAI Codex, independent scoring reviewer. In the rooted free microscopic law at mass tending to zero in the signed window, take both original two-ended Wilson supercurrents with their four-corner curvatures divided by $g$. In lattice units let $r=|x|$, $n=x/r$, $\slashed n=\gamma_\rho n_\rho$, and $I_{\mu\nu}=\delta_{\mu\nu}-2n_\mu n_\nu$. At $r\to\infty$ the leading spin matrix of their separated two-point function is
$$
 \frac{12}{\pi^4r^7}
   (\delta_{\mu k}-\tfrac14\gamma_\mu\gamma_k) I_{k\nu}\slashed n .
$$
All numerical coordinate and spin components here refer to the original orthonormal Euclidean axes. The color metric is the original adjoint metric with trace three.

The free propagator is $\slashed n/(2\pi^2r^3)$ at leading order. For positive plane labels $p=(i,j)$ and $q=(k,l)$, $i<j$, $k<l$, the one-color Maxwell contraction is $(I_{ik}I_{jl}-I_{il}I_{jk})/(\pi^2 r^4)$ by two derivatives of $1/(4\pi^2 r^2)$. The clover factors are one at zero momentum. The spatial Fourier inverse of the residual plaquette symbol is bounded by $C r^{-5}$ and that of the fermion symbol by $C r^{-4}$: their low-momentum differentiated orders are $1-j$ and $-j$ respectively at derivative order $j$. A smooth dyadic partition followed by integration by parts gives each bound uniformly in direction. A finite shift of either endpoint has the same one-order error by differentiating the leading smooth homogeneous spatial kernel. Each of the four pairings of the two split currents carries weight $1/4$; hence the full remainder is bounded by $C r^{-8}$. These estimates are applied to the limiting infinite-lattice correlator. On an actual simultaneous refinement further uniformity must come from the stated diagonal or growing-patch estimate.

For $\Gamma_p=\gamma_i\gamma_j$ the sink row is $-\Gamma_p\gamma_\mu$, and the Majorana transpose of the source row is $-\gamma_\nu\Gamma_q$. Since $I_{ik}\gamma_k=-\slashed n\gamma_i\slashed n$, its exterior square sends $\Gamma_p$ to $\slashed n\Gamma_p\slashed n$. One obtains the spin numerator
$$
 - I_{k\nu}\sum_{p\;{\rm planes}}
             \Gamma_p\gamma_\mu\gamma_k\Gamma_p\slashed n .
$$
On the scalar the six blades give $-6I$. On any degree-two blade the equal and disjoint planes contribute minus a blade each, and the four planes sharing one axis contribute plus a blade each. Thus the unsigned sandwich is $2\gamma_\mu\gamma_k-8\delta_{\mu k}I$. Multiplication by the three-color coefficient $3/(2\pi^4r^7)$ gives the stated formula. Its $\mu=\nu=1$ normalized spin trace against $\gamma_0$ is
$$
                \frac{n_0(9-24n_1^2)}{\pi^4r^7}.
$$

The tensor is gamma-traceless on both sides. On the left this follows from $\gamma_\mu(\delta_{\mu k}-\gamma_\mu\gamma_k/4)=0$. On the right use $I_{k\nu}\slashed n\gamma_\nu=-\gamma_k\slashed n$ and $(\delta_{\mu k}-\gamma_\mu\gamma_k/4)\gamma_k=0$. To check both divergences away from zero, expand the tensor without its constant as
$$
 r^{-7}\big[(\delta_{\mu\nu}-2n_\mu n_\nu-\gamma_\mu\gamma_\nu/4)\slashed n+\gamma_\mu n_\nu/2\big].
$$
Use $\partial_\mu(r^{-7}\slashed n)=r^{-8}(\gamma_\mu-8n_\mu\slashed n)$ and $\partial_\mu(r^{-7} n_\mu)=-4r^{-8}$. After the first two terms cancel their radial derivatives, the left divergence times $r^8$ is $2\gamma_\nu+2\slashed n\gamma_\nu\slashed n-4n_\nu\slashed n=0$. The right divergence times $r^8$ is $\gamma_\mu+\gamma_\mu-2\gamma_\mu=0$.

For the cubic test $x_0^3$, the logarithmic radial term has coefficient
$$
 \pi^{-4}\int_{S^3}n_0^4(9-24n_1^2)\,d\omega
 =\frac{2\pi^2}{\pi^4}\left(\frac98-\frac{24}{64}\right)
 =\frac3{2\pi^2}.
$$
The sphere moments follow by dividing the Gaussian coordinate moments $3$ and $3$ by the radial moments $4\cdot6$ and $4\cdot6\cdot8$, respectively. The cubic times the lattice error is bounded by $C r^{-5}$, summable at infinity on $\mathbb Z^4$. For the leading degree-$-4$ summand, replacing centered unit cubes by their values at the lattice points also has summable error by the degree-$-5$ gradient. A smooth cutoff at either radius changes this estimate only by its derivative of order the reciprocal radius.

For an exactly contact-free test choose a smooth compactly supported radial cutoff $\chi$ equal to one on a neighborhood of the origin, and use
$$
                 x_0^3[\chi(x/R)-\chi(x/r_0)],\qquad R>r_0\gg1 .
$$
The test vanishes identically near zero, removing every derivative contact and every fixed finite-range lattice contact contained in that neighborhood. The continuous radial integral is $\log(R/r_0)$, by differentiating with respect to either endpoint radius. The error of the sum-to-integral comparison and of the lattice kernel is at most $C/r_0$ uniformly for $R\ge r_0$. Using a single cubic cutoff also gives the displayed logarithmic coefficient for the fixed raw lattice prescription. Its unnormalized finite pairing can still receive a contact $\partial_0^3\delta$, whose value on $x_0^3$ near zero is $-6$.
