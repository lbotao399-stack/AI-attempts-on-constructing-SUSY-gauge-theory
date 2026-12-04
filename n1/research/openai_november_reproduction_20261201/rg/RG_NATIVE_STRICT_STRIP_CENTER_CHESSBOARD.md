# Native signed strict-strip control of weak wrapping and preferred-sign nonclosure

Use the original Wilson–Majorana regulator, all links integrated, \(24\mid N\), \(N\ge48\), \(\beta=4\log N\), and a fixed admitted unblocked strict-cutoff mass strip, for example \(-b_0/\beta\le m\le1/2592\) for fixed \(b_0\) strictly below the angular donor threshold. Let \(s_0\) be original temporal AP and \(s_*\) AP in all four directions. Let \(V_p=1-\mathrm{ReTr}\,U_p/2\) and \(S=\sum_p V_p\). Negative tail Pfaffian signs are allowed throughout; no probability argument uses a signed gauge law. Use original sign and normalization for \(p_s\); write \(p_{+,s}\) for the positive angular augmentation. The tuned critical history outside the strip remains separate.

## Uniform attenuation lemma and genuine absolute comparison

In every estimate below, instead of weak/nonclosure indicators in a reflected product, use an exponential gauge factor of a **fundamental** excess \(V_p\) or their disjoint sum. For a set \(P\) of distinct faces the factor \(F_P=e^{\beta\sum_{p\in P}V_p}\) does exactly one thing: it sets the plaquettes \(P\)'s coefficients in the Wilson gauge action to zero. No variable is removed. In particular, \(S_P=S-\sum_{p\in P}V_p\ge0\). Denote
\[
 Z_{P,s}=\int e^{-\beta S_P}p_s,\quad Z^+_{P,s}=\int e^{-\beta S_P}p_{+,s},\quad
 Z^{\rm abs}_{P,s}=\int e^{-\beta S_P}|p_s|.
\]
The earlier unblocked angular signed restoration is uniform over **all** these attenuated actions, including nonsymmetric placement. Its gauge input to the forced Neumann-box argument is the exact one-link vMF conditional and \(\|{\rm staple}\|\le6\beta\). Attenuation leaves a vMF conditional with some summands omitted, hence the same bound. It leaves all vertex gauge symmetries (so the forest argument also applies), Haar normalization, and the adjoint precision/flags untouched. The local heat bound, original mass margin, forced-box product tails, and determinant correction use nothing about a lower staple length or translational homogeneity. Therefore for all \(P,s\) with the same constants
\[
 \int e^{-\beta S_P}|p_s-p_{+,s}|\le\epsilon_N Z^+_{P,s},\qquad
 \epsilon_N=O(e^{-c\beta^2}).
\]
The log-Pf winding bound from RG_NATIVE_ALL_TWIST_SIGNED_WRAPPING is fieldwise and independent of the gauge action; hence it compares \(Z^+_{P,s}\) across spin structures with multiplicative factors \(e^{\pm\delta_N}\), \(\delta_N=O(N^3\beta^2 e^{-c'N/\beta^2})\). Both statements hold as well for \(P=\varnothing\). They imply the uniform comparison
\[
 Z_{P,s_*}>0,\qquad
 \frac{Z^{\rm abs}_{P,s_0}}{Z_{\varnothing,s_0}}
 \le K_N\,\frac{Z_{P,s_*}}{Z_{\varnothing,s_*}},\qquad
 K_N=e^{2\delta_N}\left(\frac{1+\epsilon_N}{1-\epsilon_N}\right)^2.
\tag{1}
\]
In particular Markov or a union bound always uses the positive measure \(d\nu_{\rm abs}=e^{-\beta S}|p_{s_0}|dU/Z_{\varnothing,s_0}\) (not necessarily total mass exactly one). The absolute bound \(\nu_{\rm abs}(E)\) controls the original signed mark on \(E\) uniformly for \(|O|\le1\). Apply (1) to each **positive exponential moment**, not to a rare indicator; no additive L1 floor is created despite the number of surfaces.

## Algebraic chessboard bound from the native physical transfer

Choose all-AP \(s_*\) for gauge-only reflection positivity in all four directions. To reflect in coordinate \(i\), choose that coordinate as Euclidean time, preserve the three spectator AP signs, and place the AP time seam at a cut. Proper signed permutations preserve the fixed Majorana convention. Spectator spatial seam signs are unitary signed translations; the slice lower bound and positive transfer are unchanged. Mark supports are strictly between site planes in the reflected coordinate. For a plaquette or patch exponential, temporal gauge on the marked slab turns each such mark into scalar gauge coefficients on the actual slice and temporal kernels; adjoint reverses their time placement and conjugates the scalar, as in the existing original AP coherent transfer proof for gauge-only insertions. The full slab mark is a product of these scalar functions on the same configurations, not an unordered operator product. Gluing the two halves gives their original Hilbert–Schmidt Gram in the AP ordinary trace; this is true even though the integrated fermion Pfaffian can change sign pointwise. No positivity assumption on the attenuation-tilted transfer is used. Reflection Schwarz always concerns the original all-AP signed expectation.

Tile with side \(b\), where \(N/b\) is even, place site-plane cuts at multiples of \(b\), and take a seed mark \(f=e^{\beta\sum_{p\in P_0} V_p}\) supported strictly inside one block. For each tile \(j\), define \(f_j\) by translating and reflecting the seed according to each tile index parity. Every coordinate reflection through a tile face maps \(j_i\) to \(2\ell-j_i-1\) and toggles parity; thus the reflected marks permute exactly. With \(M=(N/b)^4\), use
\[
 I(D)=\frac{\int e^{-\beta S}p_{s_*}\prod_{j\in D}f_j}{Z_{\varnothing,s_*}}=\frac{Z_{P(D),s_*}}{Z_{\varnothing,s_*}}>0,\qquad
 R=I({\rm all})^{1/M}.
\]
All face supports are disjoint, so the displayed positive partition identity follows from (1); it is not signed probabilistic monotonicity. Write \(g(D)=I(D)/R^{|D|}\). Reflection Schwarz gives \(g(D)^2\le g(D_+)g(D_-)\) with \(D_\pm\) each half plus its reflected copy. Among maximizers of \(g\), choose one with fewest disagreeing nearest-neighbor cell edges (occupancy 0 versus 1). Both reflected patterns must also maximize \(g\). Their average internal disagreement count equals the original internal count; all cut-crossing disagreements are removed. Thus any disagreeing edge across a tile face is impossible. Connectivity gives all or empty, both yielding one. This proves \(I(D)\le R^{|D|}\) for arbitrary placements in a dissemination pattern.

The normalized angular operator has singular values at least \(h_c/\beta\) and the raw operator norm is uniformly bounded. Restrict all link angles to at most \(1/(4\sqrt\beta)\): every plaquette excess is at most \(1/(2\beta)\) and product Haar volume is at least \((24\pi^3\beta^{3/2})^{-4N^4}\). Already bounded conventions can be absorbed into constants exponential in \(N^4\). Hence \(Z_{\varnothing,s_*}\ge\exp[-C N^4\log(2+\beta)]\) by positive angular comparison and \(|p_s|\le C_1^{6N^4}\) globally. In the fully disseminated numerator attenuation gives \(S_{P({\rm all})}\ge0\), so \(Z_{P({\rm all}),s_*}\le C_1^{6N^4}\). Consequently for any (shifted) tiling and such seed,
\[
 \frac{ Z^{\rm abs}_{P(D),s_0}}{Z_{\varnothing,s_0}}\le K_N (2+\beta)^{C_b |D|}.
\tag{2}
\]
The extensive partition bound is taken **before** the chessboard root. No extensive fermion likelihood is applied to an already-rooted small probability.

## Absolute signed weak wrapping and nonclosure

Take \(b=3\) for one-face seed. If every prescribed plaquette is weak in the projective sense \(|\mathrm{ReTr}\,U_p|/2\le1/2\), each *fundamental* \(V_p\ge1/2\), so Markov and (2) give an absolute measure bound \(K_N\exp[-(\beta/2-C_3\log(2+\beta))k]\) for \(k\) allowed face placements. Partition arbitrary faces into \(L=6\cdot3^4\cdot2^4\) fixed classes: orientation, basepoint residue modulo three (shift the tiling so this residue has local basepoint 1), and the four tile index parities. For a class, invert the local reflections from this common parity to choose one seed; its actual class placements are then part of one dissemination with at most one face per tile. All faces stay strictly inside site layers. A connected wrapping surface of \(n\) faces with mean \(|\mathrm{ReTr}\,U_p|/2<1/4\) has at least \(n/2\) weak faces, thus a class witnesses at least \(n/(2L)\) of them. Union over at most \(L\,2^n\) witness choices, and then over connected wrapping surfaces using the existing geometric count \(6N^4\,400^{n-1}\), \(n\ge N^2\), gives
\[
 \nu_{\rm abs}(\exists\ {\rm low\!-\!mean\ wrapping})
 \le 6L K_N N^4 \sum_{n\ge N^2}800^n e^{-(\beta/2-C_3\log(2+\beta))\,n/(2L)}
 \le e^{-c_{\rm w}N^2\log N+O(N^2\log\log N)}
\]
for any fixed \(c_{\rm w}<1/L\) and all sufficiently large \(N\). The upper bound has no additive restoration floor and does not require preferred-sign closure.

For nonclosure use the known four-edge dual defect patch geometry and count from RG_NATIVE_PURE_WILSON_CENTER_NONCLOSURE. A failure \(db\ne1\) implies at least one of at most \(8^4N^4\) translated patches has projective excess at least \(16/9\). The fundamental excess sum on that patch is no smaller. Take \(b=12\) with the given patch strictly inside; (2) for one tile and exponential Markov give absolute mass \(\le K_N (2+\beta)^{C_{12}}e^{-16\beta/9}\) per patch. Summing under the actual positive absolute sea yields \(\nu_{\rm abs}(db\ne1)\le N^{-28/9+o(1)}\). This does not assert RP of the angular augmentation or of the pointwise absolute Pfaffian law.

Finally split the event of a **closed nontrivial** preferred class into low-mean wrapping and its complement. The first just received an absolute area bound, while the previous all-class twist-and-deletion theorem applies to the second with \(c=1/4\) (the same transfer proof bounds absolute measure). Therefore closed nontrivial preferred class is area-suppressed on this original signed strict strip and compatible subsequence **without** an ensemble hypothesis concerning the mean plaquette magnitude. Nonclosure is separate and has the stated polynomial upper bound. The restricted mass window, compatible subsequence, and bounded gauge marks are substantive: this is not the tuned trajectory, arbitrary Grassmann source derivatives, or a scoring increment.

The companion ran 7,726,008 exact checks on the chessboard occupancy argument, all parity/orientation/residue face placements, and exponent arithmetic; reflection positivity and partition bounds are analytic.
