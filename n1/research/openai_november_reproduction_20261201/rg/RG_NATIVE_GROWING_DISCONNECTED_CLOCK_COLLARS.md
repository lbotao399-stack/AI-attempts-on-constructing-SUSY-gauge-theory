# Native Wilson AP contacts on growing and separated clock collars

Fix the native four-dimensional Wilson–Majorana AP inverse at \(m=\mu/N,\ |\mu|\le1\) with the contact orientation and macroscopic source buffers of RG_NATIVE_THIN_CLOCK_COLLAR_CONTACT. Fix a bound \(B_0\) on each defect cluster diameter. The endpoints now lie within any union of clock windows, of total occupied clock cardinality \(T\) (including empty slices does not hurt). Cluster spatial representatives within each window have mutually periodic spatial distance at least \(R\). Distinct windows have mutually cyclic clock distance at least \(R\). In particular the same spatial coordinates can be reused in different windows. Require \(R\ge C_*(1+B_0)\) and \(R^3\ge C_*T\); take \(R\) below a fixed small fraction of \(N\) to simplify cubes. One window may itself grow in thickness, with no condition relating its thickness to \(R\) except \(R^3\ge C_*T\). Then arbitrary noncommuting genuine \(SU(2)\) link changes on these clusters still give
\[
 |H_U-H_0|\le C J N^{-9},\qquad -H_U\ge\tfrac12 c_\delta N^{-6}.
\]
Here \(J\) is the number of clusters and the constant multiplying \(JN^{-9}\) is uniform also as \(T\) grows. This is at the original bare mass scale and at the original separated on-site probes, without gauge averaging.

## Exact AP temporal-gamma coefficient at *arbitrary* clock separation

For the spatial Fourier momentum \(k\), put \(w=1+m+\sum_i(1-\cos k_i)\), \(s_k^2=\sum_i\sin^2 k_i\), and \(\cosh E=(w^2+1+s_k^2)/(2w)\ge1\). In the regime in question \(w\ge1-N^{-1}\). The denominator of the exact free inverse equals \(2w(\cosh E-\cos p)\) for \(p=(2n+1)\pi/N\). For \(0\le d\le N\) and \(r=e^{-E}\), the normalized AP Fourier coefficient of this inverse scalar denominator is
\[
 C_d=\frac{r^d-r^{N-d}}{2w\sinh E(1+r^N)} .
\]
Indeed the infinite-line kernel is \(e^{-E|d|}/(2w\sinh E)\) and AP periodization with signs \((-1)^\ell\) gives the formula by two geometric sums. For \(E=0\) use the continuous limit on the AP grid, which has no \(p=0\). Extend by \(C_{-d}=C_d\) and \(C_{d+N}=-C_d\). The Fourier coefficient with numerator \(\sin p\) is \((C_{d+1}-C_{d-1})/(2i)\). For \(1\le d\le N-1\),
\[
 |(C_{d+1}-C_{d-1})/(2i)|=
 \frac{r^d+r^{N-d}}{2w(1+r^N)}\le\frac1{2w},
\]
by \((1-r^d)(1-r^{N-d})\ge0\); at \(d=0\) it vanishes. This retains both AP images. In particular the bound neither loses a power of the clock separation nor uses absolute summation of the unpaired odd numerator in momentum.

Uniformly also in \(d,k\), scalar and spatial-gamma numerator blocks are bounded by the absolute AP sums. For \(a=\max(|k|,N^{-1})\), the denominator is \(\ge c(p^2+a^2)\) by the Wilson no-doubler symbol and AP grid. The scalar numerator \(m+1-\cos p+\sum_i(1-\cos k_i)\) and spatial sine terms are bounded by \(C(p^2+a)\) on the compact Brillouin cube. The normalized AP sums of \(p^2/(p^2+a^2)\) and \(a/(p^2+a^2)\) are bounded, the second by dyadic tails. Summing the resulting uniform clock block norm gives \(C T\) for the spatial-\(\ell^2\) operator restricted to any \(T\) clock slices, without contiguity. No factor \(T^2\) is needed.

## Interface and original cross contact

Average each defect endpoint at its own clock over a spatial cube of radius \(\lfloor R/100\rfloor\). Distinct cluster cubes at a common clock are disjoint; cubes on distinct clocks use orthogonal coordinate copies and may overlap spatially. If \(F\) is the resulting averaged embedding, then \(\|F\|\le C_{B_0}R^{-3/2}\). The off-diagonal blocks of \(F^*G_0F\) thus have operator norm \(\le C T/R^3\) after deleting the cluster diagonal (whose norm is no larger than the full norm).

For the point-to-average discrepancy at off-diagonal cluster pair \(i,j\), use the free spatial first-difference decay \(C(1+d_{ij})^{-4}\) established by the AP momentum dyadic bound. Telescoping along the spatial cube costs \(C R(1+d_{ij})^{-4}\); displaced distances stay comparable because distinct clusters have actual spacetime distance at least a fixed fraction of \(R\). For each window the spatial separation implies that a spacetime ball of radius \(2^{h+1}R\) meets at most \(C2^{3h}\) representatives in that window. Summing the dyadic bounds over windows gives row and column discrepancy \(\le C L/R^3\), where \(L\le T\) is the number of nonempty windows. Thus the original unaveraged off-diagonal interface has norm \(C T/R^3\). The arguments use any coherent AP sign convention on cubes at the same clock; spatial averaging does not cross the seam.

Use the uniform inverse of each single-cluster AP interface from RG_NATIVE_GROWING_ARBITRARY_WILSON_CONTACT, then choose \(C_*\) so the off-diagonal Neumann perturbation is at most \(1/2\). The two true probe-to-interface vectors are still \(O(\sqrt JN^{-3})\) by the actual macroscopic buffers, so the Woodbury propagator correction is \(O(JN^{-6})\). Spatial packing gives \(J\le C L(N/R)^3\le C N^3/C_*\). In the unchanged native Pfaffian Hessian \(\tfrac12\operatorname{tr}[G(x,y)G(y,x)]\), this gives the stated \(O(JN^{-9})\) and strict margin for \(C_*\) large enough. For \(J=o(N^3)\) the original leading flat contact coefficient is unchanged.

For a single window of width \(T=T_N\) this requires only \(R\gtrsim T^{1/3}\), and permits order \(N^3/T\) spatial clusters when the source buffers allow. For many thin windows, spatial locations can be repeated and the permissible total defect count can remain of order \(N^3\) when \(L\asymp T\), \(1\ll T\ll N^{3/4}\), and clock gaps of order \(T^{1/3}\) fit in the macroscopic available arcs. This is a genuine growing, disconnected class of native fixed histories; it provides neither the probability of these classes nor the unrestricted signed or tuned-continuum contact.

Companion replay: 181,831 exact modular equalities in 415 antiperiodic image fixtures, including 30 zero-energy limits, signed seam shifts and the full sine coefficient. The analytic operator and packing estimates are not inferred from these algebra tests.
