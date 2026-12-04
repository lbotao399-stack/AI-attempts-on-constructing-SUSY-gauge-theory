# Native preferred center sheet: monopole energy witness and wrapping-fiber bound

Continue RG_NATIVE_EXACT_CENTER_FIBER on the original four-dimensional periodic gauge lattice, \(N\ge36\). Fix a measurable SU(2) lift of each adjoint link and write \(\kappa_p=\operatorname{ReTr}U_p/2\), \(\theta_p=\arccos|\kappa_p|\in[0,\pi/2]\), \(b_p=\operatorname{sgn}\kappa_p\) (take a fixed tie rule). The projective Wilson excess on a patch is \(V=\sum_p(1-|\kappa_p|)\). A fundamental center flip adds an exact sign 2-cochain to b, so the closure and flat flux questions are invariant. Statements about conditional fiber probabilities require actual center-blindness of the selected likelihood and flags, as before.

## Local nonclosure needs a bounded high-action cluster

At any defective cube \(c\) with \((db)_c=-1\), the six positively signed based plaquette holonomies, with the proper inversions and conjugations, multiply to \(-I\). One construction compares the six ordered edge paths from the lower cube vertex to the upper diagonal vertex: the adjacent-swap hexagon in the permutation graph uses each face once, and the six path ratios telescope. Multiplying each lifted face by its central sign changes the telescope to \((db)_cI\). Bi-invariant SU(2) angular distance and the triangle inequality imply \(\sum_{p\subset\partial c}\theta_p\ge\pi\).

Dual defective cubes are edges of an even graph, since \(d^2b=0\). If nonempty it contains a simple cycle; there are no cycles of length less than four at these periods. Choose four consecutive distinct edges of a simple cycle. They occupy a bounded patch, and the associated four primal cubes meet 24 face incidences. Distinct elementary cubes share at most one plaquette, so for the face multiplicities \(m_p\),
\[
 \sum m_p^2=24+2\sum_{c<c'}|\partial c\cap\partial c'|\le36,\qquad
 \sum m_p\theta_p\ge4\pi.
\]
Thus \(\sum\theta_p^2\ge4\pi^2/9\). Concavity of sine on \([0,\pi/4]\) gives \(1-\cos\theta=2\sin^2(\theta/2)\ge4\theta^2/\pi^2\) on the full projective range. Hence at least one bounded patch with at most 24 faces has \(V\ge16/9\). This bound needs neither near-flat perturbation nor Haar independence. It exceeds the one-cube bound and comes from a true joint event.

A precise sufficient test is a common upper bound \(C_N\) on \(\mathbf E_\Lambda e^{\lambda\beta V}\) for each such patch, under each actual normalized positive tester law \(\Lambda\) needed for the two-tilt problem. Counting oriented four-edge paths bounds \(\Pr_\Lambda(db\ne1)\le 8^4N^4 C_N e^{-16\lambda\beta/9}\). At \(\beta=4\log N\) this vanishes if, e.g., \(C_N=N^{o(1)}\) and \(\lambda>9/16\). Pointwise \(V\) is also bounded by the true fundamental Wilson excess on that patch. This note does not prove the necessary exponential moment for the actual tilted adjoint law. The low-staple event is separate: a one-face excess bound \(1-c\) and the corresponding naive \(N^4\) union bound would require \(\lambda>1/(1-c)\) even with a subpolynomial prefactor, so such a bound at \(\lambda\le1\) does not certify absence of low staples.

## Closed nonexact preferred sheet and absolute fiber cost

Suppose \(db=1\), \(b\notin\operatorname{im}d\), and all \(|\kappa_p|\ge c>0\). Any defect sheet \(D=b+d\epsilon\) is a closed 2-cochain of the same nonzero class. Some dual edge-connected component must itself represent a nonzero class; for that component there is a pair of axes with nonzero pairing against the coordinate 2-cycle. Its closedness implies odd intersection on all \(N^2\) disjoint parallel planes of that orientation, hence its area is at least \(N^2\). This is a component bound, not an assumption that each component separately lies in the coboundary image.

Keep \(a_*=e^{-2\beta c}\), \(r=400a_*<1\), \(B=6N^4\,20^8 a_*^5/(1-r)\) from the prior exact center refresh. Divide the true center partition by the hypothetical projective-maximized weight \(e^{\beta\sum_p|\kappa_p|}\) times the common satisfying-coset fraction (with normalized fibers this fraction is \(|\ker d|/2^{4N^4}\)). The quotient on this sector is the sum of weights over \(b+\operatorname{im}d\). Counting one required large connected component and bounding all remaining ones by the unrestricted polymer product gives the deterministic bound
\[
 Z_{\rm rel}\ \le\ e^B\,\frac{6N^4}{400}\frac{r^{N^2}}{1-r}.
\]
For each fixed \(c>1/10\), this is \(\exp[-8c N^2\log N+O(N^2)]\) at the prescribed coupling. With frozen signs the same argument applies if the allowed defect coset still has nonzero ordinary 2-class; use the corresponding relative normalization. The result is a fiber suppression, not yet a normalized probability estimate. For a center-blind positive tester, the normalized bad probability is at most this uniform bound times the projective-maximized integral of the restricted sector divided by the true integral (with the same coset fraction convention). Therefore projective integrals whose ratio grows as \(\exp[o(N^2\log N)]\) would suffice, but no such comparison is supplied here.

Counterexample to replacing the flux test with a curvature cap: put lift \(\mathbf i\) on all direction-1 links crossing the direction-1 seam and \(\mathbf j\) on all direction-2 links crossing its seam; all other links are identity. The adjoint connection has every plaquette equal to the identity because \(\operatorname{Ad}\mathbf i,\operatorname{Ad}\mathbf j\) commute. The fundamental 12 plaquettes on the intersection sheet have commutator \(-I\) (exactly \(N^2\) plaquettes). Thus all \(|\kappa_p|=1\), \(V=0\), but the preferred sign sheet is closed nonexact. A projective curvature cap alone has no sensitivity to this obstruction.

The replay verifies the cubic incidence counting, exact seam-quaternion toron and plaquette parity, local threshold arithmetic and geometric polymer constants. No tester-weighted bad mass, sign, or score closure follows.
