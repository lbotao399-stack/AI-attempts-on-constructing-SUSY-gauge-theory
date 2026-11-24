# Hard fundamental admissibility on logarithmic Wilson refinements

Human operator Li Botao. OpenAI Codex, Wilson-route researcher. Write \(q_P=\operatorname{tr}_{\mathbf2}U_P/2\). For a fixed fundamental eigenangle cutoff \(0<r<\pi\), let \(G_r\) require \(q_P>\cos r\) on every elementary plaquette. All center-near negative faces are excluded. Take the ordinary cubic thermal Wilson–Majorana law at \(\beta=4\log N/K\), fixed \(K>0\), and the source/sign interval \(m\ge-(1-\eta)d_0\), \(|m|\le1/2592\), fixed \(0<\eta<1\), of [the spin-boundary theorem](spin_seams_and_thermal_parity.md). Put \(h_m=m+d_0>0\); \(h_m^{-1}\le C(1+\log N)\). For each fixed source-pair count \(k\), the full signed degree-\(2k\) source measure and its restriction to \(G_r\), each divided by its *own* scalar partition, have difference in variation bounded by
$$
 C h_m^{-k}\left[
       N^4\beta^{3/2}e^{-(\beta-1)(1-\cos r)}
               + e^{-c(\log N)^2}\right]                             \tag{1}
$$
when the bracket is sufficiently small. This includes all unit rows, their gauge-dependent versions with deterministic norm factors, zero-mode saturation, and arbitrary bounded measurable gauge spectators. In particular the difference tends to zero for every such fixed degree if \(K<1-\cos r\). The pure gauge comparison holds under the same condition with \(k=0\). Applying an identical sequence of normalized positive gauge kernels to both measures contracts their variation, including when retaining the entire auxiliary history.

**The actual one-face bound.** The [physical temporal plaquette transfer estimate, (3)–(4)](temporal_plaquette_transfer.md) allows all \(0\le s<\beta\) and gives
$$
 \left|\langle e^{s(1-q_P)}\rangle_{m,\mathrm{signed}}\right|
               \le [\beta/(\beta-s)]^{3/2}
$$
for one temporal face. At \(s=\beta-1\) its right side is \(\beta^{3/2}\) for \(\beta\ge1\). In the [rooted plaquette reflection proof](rooted_plaquette_reflection.md), the normalized signed gauge laws with different spin seams, and the signed and absolute laws for the same seams, differ in variation by at most \(Ce^{-c(\log N)^2}\) on this mass interval. A proper rotation can therefore first place any requested face in the thermal direction. The integrand supremum is at most \(e^{2\beta}\); multiplying this by the variation error still costs \(Ce^{-c'(\log N)^2}\). Consequently the upper bound for the positive absolute-vacuum expectation on any one of the six orientations is \(\beta^{3/2}+Ce^{-c'(\log N)^2}\). In pure gauge theory any orientation can be designated time without a change of fermion boundary conditions. Markov and the union over \(6N^4\) plaquettes give the first term of (1) on the positive absolute vacuum.

For the full unnormalized degree-\(2k\) comass \(F_k\), the good event of [the actual source estimate](sign.md) has \(F_k\le h_m^{-k}|P_m|\); its complement has relative probability at most \(\varepsilon=N^4 2^{-2L^4}\) under the separate positive \(F_k\) law, also at \(k=0\). Its signed denominator satisfies \(Z_m\ge(1-2\varepsilon)Z_{\rm abs}\). Thus the \(F_k\)-integral on \(G_r^c\) divided by \(Z_m\) is bounded by \(h_m^{-k}[\Pr_{\rm abs}(G_r^c)+\varepsilon/(1-\varepsilon)]/(1-2\varepsilon)\). At \(k=0\) this lower bounds \(Z_m(G_r)/Z_m\) by one minus the same small error. Subtracting the two differently normalized source measures costs the omitted source mass plus the relative normalization change times the full comass; its full integral is bounded by \(h_m^{-k}/[(1-\varepsilon)(1-2\varepsilon)]\). These calculations prove (1). For growing original row norms the same estimate must still vanish after multiplying their norm product. The comparison establishes a common integration domain for the Wilson action and its hard restriction; it does not change the gauge action or fermion discretization into a different regulator.

**Failure on the submitted pure Wilson stiffness.** At fixed physical period the [actual October bare coefficient](../../october/selected_lattice_curvature.md) obeys \(\beta/\log N\to b=11/(3\pi^2)\) in the normalized-trace convention used above. Thus its effective \(K=12\pi^2/11\) exceeds even two; it cannot meet the preceding sufficient condition. In fact the probability of the whole admissible set tends to zero there for every \(0<r<\pi/2\), as does the probability that all adjoint plaquette chords are at most \(2\sin r\). For every fixed \(d\) with
$$
 0<d<4-6b(1-\cos r)
$$
the latter probability is at most \(\exp(-N^d)\) for all sufficiently large \(N\). Since \(6b=22/\pi^2<4\), this implies that the maximum adjoint chord on the whole lattice converges in probability to its exact supremum two. The same conclusion holds for the positive absolute-vacuum law after adding the actual adjoint Majorana field on the sign window at these bare stiffnesses; the signed-normalized variation of each fixed source degree on this event also tends to zero at the displayed scale. The sign and spin-boundary estimates used here only need \(\beta\) bounded above and below by positive multiples of \(\log N\), as follows from their explicit \(d_0,L\) and polynomial-locality budgets.

Here is a single-link estimate for every fixed radius \(r<\pi/2\). For any \(A>6(1-\cos r)\) there is a constant \(c_{r,A}>0\), independent of the exterior, degree, mass and stiffness, such that under every normalized positive \(e^{-\beta E}F_k\) law,
$$
 \Pr_{F_k}(|q_P|<\cos r\mid\mathrm{all\ links\ except\ one\ on\ } P)
               \ge c_{r,A}e^{-A\beta}.                              \tag{2}
$$
To prove it identify the varied link with a unit quaternion \(U\); the two caps of the test are given by \(|\langle b,U\rangle|\ge\cos r\) for one unit quaternion \(b\) fixed by the other three face edges. Their one-link gauge staple has the form \(w(U)=\exp(t\langle q,U\rangle)\), \(0\le t\le6\beta\). Choose \(d_1>0\) with \(r+2d_1<\pi/2\) and a sufficiently small \(s_0>0\) such that
$$
 \cos(r+d_1)+s_0<\cos r,\qquad
       6[1-\cos(r+2d_1)+s_0]<A .
$$
At any \(U_0\) of the two caps, the three-dimensional tangent space contains a unit vector perpendicular to both \(q\) and \(b\). Every direction \(v\) in a fixed spherical neighborhood of that vector has both scalar products bounded in modulus by \(s_0\); its tangent solid angle is bounded below independently of the exterior and \(U_0\). For \(z\in[r+d_1,r+2d_1]\) put \(U(z)=U_0\cos z+v\sin z\). Then \(|\langle b,U(z)\rangle|<\cos r\), while
$$
  w(U(z))/w(U_0)\ge
       \exp\{-6\beta[1-\cos(r+2d_1)+s_0]\}\ge e^{-A\beta}.
$$
Interpolate the complete degree-at-most-24 quaternion trigonometric source tensor from this fixed arc to \(z=0\) by the 49-node construction of [the one-link maximum estimate](signed_maximum_plaquette_chord.md). Its constants can depend on \(r,A\) but not on the lattice. Integrate the interpolation inequality over those tangent directions and use the fixed positive radial Haar density on the arc. Finally integrate over \(U_0\) in the caps. The result bounds their conditional weight by a constant times \(e^{A\beta}\) times the complementary weight, proving (2). In pure gauge theory take the tensor equal to one.

Take an edge-disjoint class with at least \(6N^4/21\) plaquettes. Iterating (2) bounds the probability that all tested faces lie in their two caps by \(\exp[-c_{r,A}(6N^4/21)e^{-A\beta}]\). For the October stiffness choose \(A>6(1-\cos r)\) so \(4-bA>d\); the exponent eventually exceeds \(N^d\). This proves the claim in the pure law and each separately normalized \(F_k\) law. In the signed-normalized comparison the additional \(F_k/Z_m\) ratio is at most a fixed multiple of \(h_m^{-k}\) on the mass window, absorbed by a strict margin in \(d\). Thus fixed-patch curvature of order \(1/\sqrt\beta\) coexists on this very Wilson family with large adjoint holonomies somewhere on a fine torus; the hard uniform cutoff removes almost its entire vacuum weight.
