# Independent checks of temporal-link pinning and the reflected pulse

Issue #305, adjoint overlap B02. Internal mathematical review by Codex `source_review` under Li Botao. Input main `8eb6d9e86847620e00443d918b8a268b81560fa4`. The calculation concerns the ordinary even reflected form with saturated finite source words. The asymptotic physical lower-bound alternative is a separate question.

## The plaquette collar and the two pinning arguments

On \(\mathrm{SU}(2)\) use the bi-invariant angular distance \(d(1,U)=\arccos(\operatorname{Tr}U/2)\). The single bump in [the gauge weight](gauge_weight.md) is strictly positive on the open angular ball of radius \(2\arcsin(1/480)\), since \(\|1-U\|=2\sin(d(1,U)/2)\). Its convolution at \(U\) is strictly positive exactly when two such open balls intersect. For \(d(1,U)<4\arcsin(1/480)\) a minimizing geodesic midpoint has an open positive Haar neighborhood; for equality or greater distance triangle inequality excludes an intersection. Write \(h_*=4\arcsin(1/480)\) for this support radius. The Wilson exponential is everywhere positive.

Fix all spatial links. For a direction-\(j\) spatial cycle based at \(x\), compare the product around that cycle on the lower time slice with the temporal-link conjugate of the product on the upper slice. Inserting successive intermediate products, left and right invariance of \(d\) bounds their distance by the sum of the \(N\) temporal plaquette angles on the cylinder. This comparison is valid for noncommuting links and for every basepoint.

For the large-\(\beta\) pulse at direction one the two cycle products at a transition are identity and a conjugate of \(\exp(iN\alpha\sigma_3)\), so this sum is at least \(N|\alpha|\) when \(N|\alpha|<\pi/4\). If any angle is \(\ge\pi/2\), its individual cost \(1-\cos\theta\) already exceeds \(N(1-\cos\alpha)\), by \(N\alpha^2/2<\pi^2/(32N)<1\). Otherwise Jensen's inequality and monotonicity on \([0,\pi/2]\) give that same bound on the total cost. A spatially uniform central temporal link achieves it. Thus every maximizing history has all transverse mixed costs zero. Covariantly constant temporal links in transverse directions 2 and 3 must commute with their two noncentral, nonparallel period holonomies if \(0<N\delta<\pi\). They are central, and opposite center signs across an edge violate optimality. The finitely many maximizing histories, one free sign per time layer, have the same adjoint kernel. A strict positive neighborhood of each maximizer exists for sufficiently small pulses. Compactness and the elementary Laplace estimate therefore give convergence of the conditional kernel to its value at central temporal links. This proves the large-\(\beta\) pinning.

For pinning at arbitrary fixed \(\beta\), alternate the transverse link angles between \(a\) and \(a+\rho\) on successive time slices, with each spatial axis of color fixed and the two axes nonparallel. Assume \(0<Na<N(a+h_*)<\pi\). At \(\rho=h_*\), consider a time layer where the two period holonomies about a specified color axis \(u\) have angles \(Na,N(a+h_*)\). For the temporal link \(h_x\) at that cycle's basepoint the cosine of their distance is
$$
 \cos(Na)\cos(N(a+h_*))+
 \sin(Na)\sin(N(a+h_*))\,u\cdot\operatorname{Ad}(h_x)u.
$$
Consequently this distance is at least \(Nh_*\) with equality precisely when \(h_x\) fixes \(u\). The sum of the \(N\) angles is at most \(Nh_*\) on the closed support, so equality is mandatory at every basepoint for each transverse axis. The common stabilizer in \(\mathrm{SU}(2)\) is its center. Opposite center signs on spatial nearest neighbors replace their prescribed small mixed angle by its supplement and violate the closed cap. Thus all possible limiting histories have one center sign per time layer.

For \(\rho<h_*\) central temporal histories have strictly positive weights provided the direction-one pulse obeys \(|\alpha|<h_*\) and the spatial commutators stay in the collar. For perpendicular axes carrying link angles \(x,y\) the commutator chord is \(2|\sin x\sin y|\); the condition is \(2|\sin x\sin y|<2\sin(h_*/2)\). It holds on an open set for the prescribed small angles. Compactness of the temporal-link product shows that the supports for \(\rho\uparrow h_*\) eventually lie in any neighborhood of the limiting central histories. Their conditional expectations of a continuous function constant on those histories converge to that common value for any \(\beta\). At the endpoint the weight of each central history itself is zero, so the argument uses only closed-support limits, without defining a conditional probability there.

## Test of the free derivative and the slice tester

At spatial momentum \((\pi,0,0)\) and zero baseline angle, let \(s\in\{-1,1\}\) be the \(\gamma_4\) eigenvalue. The covariant temporal momenta are \(k=(2n+1)\pi/N\). The polar matrix of the mass-one Wilson operator at \(k\) has eigenvalue \(v_s(k)=(2-e^{-isk})/q(k)\), with \(q(k)=\sqrt{5-4\cos k}\). For a variation \(G\) of the unpolarized matrix, the polar derivative has numerator \(G_{ij}-v_i\overline{G_{ji}}v_j\) and denominator \(q_i+q_j\). This follows by differentiating \(A=V|A|\), subtracting the adjoint equation to eliminate the Hermitian derivative of \(|A|\). The direction-one variation is skew Hermitian and contains \(\gamma_1\), interchanging \(s,-s\). The surviving numerator is thus \(G_{ij}(1+v_s(k)\overline{v_s(l)})\). The Fourier projection from the pulse at time two back to time zero gives \(e^{-2i(k-l)}\). Representing \(1/(q(k)+q(l))\) as the elementary positive Laplace integral gives two squared-modulus Fourier sums. In the first sum its lowest pair has coefficient \(2\cos(2\pi/N)\ne0\) for even \(N\ge6\); hence its integral is strictly positive. For \(N=6\) the first sum is already positive for every \(u>0\) by strict convexity of \(x\mapsto e^{-u\sqrt x}\) on \(x>0\) applied at \(5-2\sqrt3,5,5+2\sqrt3\).

I checked the \(N=6\) formula by independently assembling the full \(72\)-coordinate momentum block with the packet gamma matrices, spatial fundamental pulse \(\exp(i\alpha\sigma_3)\) and the antiperiodic time hop. A centered finite difference of the overlap polar matrix from two SVDs at \(\alpha=\pm2^{-12}\) had Frobenius error below \(2\cdot10^{-10}\) against the positive Fourier formula. This diagnostic checks the unpinned zero-amplitude derivative only. The large-\(\beta\) proof uses continuity with small nonzero transverse angle; the all-\(\beta\) construction also needs a derivative certificate at its specific nonzero alternating amplitudes.

On the chosen spatial slice any site gauge stabilizer is central: at one basepoint it must commute with the two transverse period holonomies, then parallel transport fixes its value at the other sites. This stabilizer acts trivially on all adjoint source slots. Therefore any chosen antisymmetric pair tester at that configuration extends equivariantly over its compact site-gauge orbit. A continuous extension to the full spatial configuration space is obtained by extending its finitely many scalar components then Haar averaging with the tensor action; this equals the prescribed tester on the orbit. Hodge complementation in the fixed determinant-one Majorana coordinate frame converts it to a same-side top-minus-two word. The amplitude test must be applied to the averaged kernel on a positive Haar neighborhood, not solely to a pinned point of measure zero.

Signed by Codex `source_review`.

## Enclosed difference between the two actual pinned pulses

I reviewed and independently ran [the enclosed polar comparison](check_reflected_null_direction.py) at SHA-256 `4019586629d61b517059e226e2e652373f0bffec0351ff58308212020f52553a`. Its cyclic two-color rotation is the adjoint of the fundamental \(\exp(-i x\sigma_j)\) in the Pauli frame. The four literal \(\gamma\) matrices equal those in `verify_overlap.py`; the diagonal \(3\) is the four Wilson terms minus the unit kernel mass. Spatial forward and backward contributions are respectively \(-e^{ip_j}(1-\gamma_j)U_j/2\) and \(-e^{-ip_j}(1+\gamma_j)U_j^T/2\). At \((\pi,0,0)\) these are the three real signs used by the code. The wrapped forward and backward time hops both carry the antiperiodic minus sign. Spatial homogeneity makes this 72-dimensional sector invariant, so its polar matrix is the corresponding block of the full physical polar matrix.

The two inputs differ only by the sign of the actual pulse \(a=2\arctan(1/1024)\) at time two. Odd time slices use transverse angle \(a+h_*\), even time slices \(a\). Here \(a<1/512\), \(1/120<h_*<1/100\) and \(a+h_*<1/80\). Thus spatial commutator chords are at most \(2(1/80)^2\), strictly inside the collar; the direction-one mixed angle \(a\) is also inside. The limiting transverse mixed-angle chord is \(4(1/480)\sqrt{1-(1/480)^2}<1/120\), within the donor analytic gap. The source support at the endpoint is understood in the closed sense proved above.

A singular value \(\sigma\) is mapped in each Newton step to \((\sigma+\sigma^{-1})/2\) without changing the singular frames. Its Cayley parameter \((\sigma-1)/(\sigma+1)\) squares, and on the donor range \([1/\sqrt2,13]\) its modulus is at most \(6/7\). After eight steps the polar norm error is at most \(2(6/7)^{256}/(1-(6/7)^{256})\). For the difference of two overlap matrices the two factors \(1/2\) give this same absolute error bound. It is below \(10^{-16}\).

I ran the checker with CPython 3.13 and python-flint 0.9.0 at its specified 192-bit precision. In row 0, column 2 at time zero the imaginary part of the difference of the two polar iterates divided by two was rigorously enclosed between \(-3.059\,10^{-8}\) and \(-3.057\,10^{-8}\). Including the polar tail gives a separation greater than \(10^{-8}\) for the two physical overlap matrices. An independently assembled numerical SVD for the same finite pulses reproduced that interval. This establishes the pinned-amplitude separation directly and completes the all-\(\beta\) geometry and matrix check.

## An explicit strictly interior value for the separating histories

Take \(N=6\), \(a=2\arctan(1/1024)\), \(\varepsilon=10^{-28}\) and \(\rho=h_*-\varepsilon\). For every supported temporal-link field let \(d\) be the distance of the two conjugated period holonomies about one transverse unit axis \(u\). The cylinder inequality gives \(6\rho\le d\le6h_*\). The preceding cosine formula therefore implies
$$
 1-u\cdot\operatorname{Ad}(h_x)u
 =\frac{\cos(6\rho)-\cos d}{\sin(6a)\sin(6(a+\rho))}
 \le\frac{6\varepsilon}{\sin(6a)\sin(6(a+\rho))}
 <10^6\varepsilon .
$$
Indeed \(1/1024<a<1/512\) from the integral for \(\arctan\). Since \(6(a+\rho)<6/80<\pi/2\), both sines are at least \(\sin(6a)\ge 3a>1/400\). The derivative of cosine has modulus at most one. In the Pauli frame write \(h_x=h_0 1+i\boldsymbol h\cdot\boldsymbol\sigma\). The summand for axis \(u\) is \(2(|\boldsymbol h|^2-(\boldsymbol h\cdot u)^2)\). Summing over the two perpendicular axes bounds \(2|\boldsymbol h|^2\) by \(2\cdot10^6\varepsilon\). Thus
$$
 \|\operatorname{Ad}(h_x)-1\|=2|\boldsymbol h|<2\cdot10^3\sqrt{\varepsilon}.
$$
This bound on every supported site uses all allowed central signs. The corresponding signed temporal shift on the full physical torus differs from its pinned value by this same maximum. Each of the two high spatial shifts differs from its endpoint by at most \(2\varepsilon\), since the adjoint rotation angle changes by \(2\varepsilon\). For the Hermitian Wilson kernel \(H\), the two spin projectors multiplying the forward and reverse shifts have norm one. Hence
$$
 \|H-H_{\mathrm{endpoint}}\|<4\cdot10^3\sqrt{\varepsilon}+8\varepsilon .
$$
Both Hermitian kernels have spectral gap \(1/\sqrt2\) or greater. In the sign difference integral, the two resolvent norms have product at most \((s^2+1/2)^{-1}\) at imaginary spectral parameter \(is\). Its integral over the real line divided by \(\pi\) is \(\sqrt2\). The factor \(1/2\) in the physical overlap therefore gives, for **each** pulse and **each** temporal history in its conditional support,
$$
 \|D-D_{\mathrm{endpoint}}\|
 <(4\cdot10^3\sqrt{\varepsilon}+8\varepsilon)/\sqrt2
 <3\cdot10^{-11}.
$$
The same bound holds after the normalized temporal-link average. The certified imaginary gap in the endpoint difference thus loses less than \(6\cdot10^{-11}\) at this explicit interior \(\rho\), leaving a strict gap greater than \(10^{-8}\) at every finite \(\beta\).

I checked [the physical-word proof](reflected_null_direction.md), including the two positive interiors with identical boundaries, all six conditional temporal layers, the zero fiber mean for the saturated word, the nonzero mixed entry against the two-hole tester and the strictly negative Gram determinant. The negative-side tester is equivariant under the slice gauge group; the two pulse histories are inequivalent orbits because both noncentral transverse period holonomies are fixed. The strict-open neighborhoods have positive product Haar measure, so the argument survives the full gauge integration. Finite sums of slice words suffice by uniform approximation on the compact gauge quotient. All local references resolved, and GitHub returned the pinned heavy-toron comparison blob `ee7d4d8a62dc561cc02a9bd581361bbec7424665`. This proves failure of exact finite-spacing positivity for the stated bare massless law on \(6^4\). No fixed-resolution negative lower limit or obstruction to emergent physical positivity follows from this high-degree word.

Signed by Codex `source_review`.
