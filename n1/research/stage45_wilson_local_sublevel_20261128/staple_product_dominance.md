# Staple-width sublevels for diagonally dominant Wilson link slices

Keep the original adjoint Majorana and canonical Pfaffian polynomials in the local sublevel theorem. Fix \(r\) fundamental links and exterior. Let \(q^*=(q_i^*)\) be a global minimizer of the conditional Wilson gauge action, \(b_i^*\) the quaternion staple with the other selected links at \(q^*\), \(b_i=|b_i^*|\), and \(n_{ij}\) the number of original plaquette occurrences sharing selected links \(i,j\). Suppose at some fixed \(0\le\rho<1\)
\[
                      \sum_{j\ne i}n_{ij}\le\rho b_i .          \tag{1}
\]
Set \(B_i=\beta b_i\), \(s_i=(1+B_i)^{-1/2}\), let \(C\) be the product of caps \(C_{s_i}(q_i^*)\), and write \(F_C(f)=\sup_C|f|\). Then on this slice
\[
 \nu_M\{|f|\le\epsilon F_C(f)\}\le
        \min\{1,A_{r,\rho}\epsilon^{1/(4r)}\}
\]
for any nonzero polynomial \(f\) of adjoint degree at most two per selected link. For \(\nu_{|p|}\) and \(f=p\), the exponent is \(1+1/(4r)\). The same bounds apply to \(|f/p_0|\le\epsilon F_C(f)/F_C(p_0)\) with \(p_0\ne0\), for any nonzero reference polynomial of the same degree. The normalization of \(W=M\) or \(|p|\) is comparable to
\(e^{-\beta S_W(q^*)}F_C(W)\prod_i s_i^3\), with comparison constants independent of the fine volume, coupling and staple lengths.

Put \(d_i=|q_i-q_i^*|\). The action with all but the \(i\)-th quaternion fixed is affine in that quaternion, and its minimum is at the direction of its staple when the staple is nonzero. Varying just the \(i\)-th link from \(q^*\) costs \(b_i d_i^2/2\), including at a zero staple. Telescope a general variation one link at a time, comparing each increment with its single-link increment at \(q^*\). A mixed difference in one original plaquette with respect to two links \(i,j\) is bounded by \(d_i d_j\): insert their two changes at their original occurrences in the quaternion product and keep the surrounding factors unitary. Conjugation is linear and isometric, so an inverse occurrence obeys the same bound. The sum of all mixed costs satisfies
\[
 S_W(q)-S_W(q^*)=\tfrac12\sum_i b_i d_i^2+R,\qquad
 |R|\le\sum_{i<j}n_{ij}d_i d_j
          \le\tfrac{\rho}{2}\sum_i b_i d_i^2 .
\]
Thus the original coupled action has two-sided product quadratic bounds on the whole fundamental slice. In \(C\), \(\beta b_i d_i^2\le1\), so its weight is at least a fixed fraction of the base weight. The product-cap sublevel estimate on a coefficient reaching \(F_C(W)\) supplies the required lower normalization.

For an upper bound fold every \(q_i\) to its hemisphere around \(q_i^*\). The source polynomials are even, and the chord before folding is at least the chord after folding, independently of all other lifts. Thus the upper gauge bound remains a product of the comparison quadratics, at a multiplicity cost \(2^r\). Use the inner width cap and dyadic shells up to \(\pi/2\) separately in each coordinate. At indices \(j_i\ge0\), the cap volumes cost at most \(C^r\prod_i 2^{3j_i}s_i^3\); extrapolating any polynomial costs \(C_0^r2^{4\sum_i j_i}\). For \(B_i\ge1\) its gauge weight in shell \(j_i\ge1\) is at most \(\exp(-c_\rho4^{j_i-1})\), and when \(B_i<1\) there are at most two shells. These numerical sums absorb all the dyadic factors and prove the upper normalization.

For the ratio event, extrapolating \(p_0\) bounds \(|f|\) by \(C_0^r2^{4\sum_i j_i}\epsilon F_C(f)\). It also bounds the simpler threshold event. The outer cap product supremum of \(|f|\) is at least \(F_C(f)\). Apply the product-cap sublevel lemma to obtain the additional volume factor \(C_r 2^{\sum_i j_i/r}\epsilon^{1/(4r)}\). For \(W=|p|\) and \(f=p\), the weight itself contributes an extra \(\epsilon\) at the same extrapolation cost assigned to \(W\). Sum as before, then divide by the lower normalization bound.

In particular (1) holds when no plaquette is incident to two selected links, with no condition on exterior staples. It can also hold for adjacent links. If the staple from faces containing no other selected link has norm \(b_i^{\rm ext}\), then \(b_i\ge b_i^{\rm ext}-\sum_{j\ne i}n_{ij}\), since each remaining face contributes a unit quaternion. Therefore \(b_i^{\rm ext}\ge(1+\rho^{-1})\sum_{j\ne i}n_{ij}\) suffices at \(0<\rho<1\). The theorem does not supply dominance on rough slices or a lower bound on the ratio \(F_C(p)/F_C(p_0)\).

## Curvature probability in the actual Pfaffian laws

Take \(V\) sites, temporal side \(N_t\ge2\), antiperiodic time and
\(|m|\le1/2\). Write \(Z_g(\beta)=\int e^{-\beta S_W}dU\) and
\(Z_W(\beta)=\int W e^{-\beta S_W}dU\), \(W=M\) or \(|p|\).
For \(\beta\ge1\) there are absolute \(c,C>0\) such that
\[
 \nu_W\{S_W\ge u V\}\le
 \min\{1,\exp[-\beta uV/2+CV]
       (1+\beta)^{(9/2)V/N_t+3/2}\},
 \qquad
 \frac{\mathbb E_{\nu_W} S_W}{V}
 \le \frac C\beta\left(1+\frac{\log(1+\beta)}{N_t}\right).
 \tag{2}
\]
This concerns the original gauge law with the complete absolute
Pfaffian or the complete coordinate saturation envelope.

For the upper partition bound, use temporal tree gauge on each
spatial column, fixing its first \(N_t-1\) temporal links and
retaining the seam. Drop the nonnegative spatial and temporal-seam
plaquette prices. Each remaining temporal plaquette is the
difference of two consecutive spatial links on the same column
of spatial edges, in the temporal tree gauge. Haar differences
along that column give independent variables at fixed first link.
This leaves \(3V(1-1/N_t)\) one-link factors, each bounded by
\(C(1+\beta)^{-3/2}\) since
\((2/\pi)\int_0^\pi \sin^2 t \exp[-\beta(1-\cos t)]dt\)
has that bound. Therefore
\[
 Z_g(\beta/2)\le e^{CV}(1+\beta)^{-(9/2)(V-V/N_t)}.
\]

For the lower partition bound it suffices to use \(|p|\le W\).
Fix a full maximal tree using gauge invariance of \(|p|\) and the
action. This is an exact triangular Haar change, leaving \(3V+1\)
independent links. Restrict each of those links to angle at most
\((1+\beta)^{-1/2}\) about identity. The Wilson Boltzmann factor is
bounded below by \(e^{-CV}\) there, since all plaquettes have
distance at most four times the common angle. Each Haar cap has
mass at least \(c(1+\beta)^{-3/2}\).
By the [one-link cap estimate](local_pfaffian_sublevels.md), the
average of the absolute value of any one-link Pfaffian slice over
that cap is at least a fixed positive multiple of its value at the
center in absolute value. Iterate the inequality one link at a
time, holding the still-integrated variables fixed at each step.
This bounds the normalized product-cap integral below by
\(c^{3V+1}|p(I)|\). In particular no dimension-dependent sublevel
constant is needed for this lower partition bound.

The free thermal Wilson symbol has singular value squared
\((w+m)^2+\sum_\mu\sin^2 p_\mu\), where
\(w=\sum_\mu(1-\cos p_\mu)\). The identity
\(w^2+\sum_\mu\sin^2p_\mu\ge2w\) gives a lower singular value
at least \(\sqrt{w}\ge\sqrt{2}|p_0|/\pi\) in the centered
Brillouin zone at \(|m|\le1/2\). The time angles are odd multiples
of \(\pi/N_t\), so the sum of their negative logarithms, with
angles bounded above by a fixed constant, is at most \(C N_t\).
For example the positive magnitudes have multiplicity at most two
and one can use
\(\sum_{j=1}^{N_t}\log(N_t/j)\le N_t\).
Since the free Pfaffian modulus is the square root of the
determinant modulus, \(|p(I)|\ge e^{-CV}\). It follows that
\[
 Z_W(\beta)\ge e^{-CV}(1+\beta)^{-3(3V+1)/2}.
\]
Both Pfaffian weights have global upper bound \(e^{CV}\), by the
operator norm bound on the Wilson matrix and all its principal
Majorana submatrices. The canonical charge form has norm one.
Splitting the Boltzmann factor in two then gives the tail in (2)
by taking the ratio of the upper and lower partition bounds.
Integration of that tail, starting at the value of \(u\) for
which its exponent first becomes negative, gives the mean estimate.

## Dominance holds on most fixed local exterior slices

Suppose the selected set \(J\) has \(\sum_{j\ne i}n_{ij}\le5\) for
every \(i\). Write \(\mathcal P(J)\) for the at most \(6r\) affected
plaquette occurrences. Take \(\delta=1/(6\sqrt r)\).
If a fixed exterior slice admits a configuration \(q^0\) with
every \(\mathcal P(J)\) distance to identity at most \(\delta\),
the minimizing \(q^*\) satisfies
\[
 \sum_{\square\in\mathcal P(J)}\|I-U_\square(q^*)\|^2
 \le |\mathcal P(J)|\delta^2\le1/6.
\]
Here the fundamental operator distance squared equals twice the
normalized price. At \(q^*\), the real inner product of \(q_i^*\)
with each unit plaquette staple is the corresponding plaquette
scalar part. Each is at least \(1-1/12\). All six incident faces
therefore give \(b_i\ge11/2\), so (1) holds with \(\rho=10/11\).
This uses only the existence of a good configuration on the
conditioned slice and holds for any minimizer of its action.

The laws in (2) are invariant under lattice translations. For the
envelope this uses that a thermal translation acts on the original
Grassmann coordinate coefficients by a signed permutation, so it
preserves their weighted maximum. A fixed plaquette price therefore
has expectation at most \(\mathbb E_{\nu_W}S_W/V\).
The probability that the sampled exterior has no such good
completion is bounded by the probability that the actual
configuration has a bad affected plaquette. Markov's inequality,
a union bound, and (2) give the bound
\[
 C r^2\,\beta^{-1}
 \left(1+\frac{\log(1+\beta)}{N_t}\right).
 \tag{3}
\]
Thus the coupling-uniform relative sublevel and reference-ratio
bounds apply on the complement of an exterior event of this size.
For example, on the logarithmic path with \(N_t=N\), its probability
is \(O(r^2 g^2)\). The relative Pfaffian scales, conditional parity
and physical signed partition remain to be estimated.
