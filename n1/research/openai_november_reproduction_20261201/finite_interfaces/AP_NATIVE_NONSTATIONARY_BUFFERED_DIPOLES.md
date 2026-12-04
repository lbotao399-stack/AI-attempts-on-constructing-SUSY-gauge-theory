# Nonstationary buffered native AP dipoles across true Wilson clusters

Use even \(N\), physical bare mass \(m=\mu/N\) with \(|\mu|\le1\), the genuine periodic-spatial flat Wilson–Majorana transfer \(F_0\) with the original AP time seam, and the same admissible blocks as AP_NATIVE_BUFFERED_ODD_BLOCK_CLUSTERS. Each cluster modifies finitely many *actual* spatial links in a fixed number of consecutive whole slots. Arbitrary-strength link changes are allowed if each cluster is internally palindromic; otherwise the previous fixed small-total-angle criterion suffices. Temporal links and the source halves are untouched. Reflection copies may be included, but the estimate only uses the original ordered thermal trace and the actual cluster vacuum expectations and does not require global reflection symmetry. Let \(J\) count all distinct clusters. Two fixed ordinary linear Majorana/Nambu pins are covariant nearest-neighbor differences \(d_i=(T_{k_i}-I)e_{x_i,a_i}\) at distinct clocks with cyclic distance \(\ge\alpha N\); the link in each pin really is flat because clusters stay away from the pins. Source half factors, if used in that convention, are free and kept in their exact order. Let \(g\) be a lower bound on the cyclic distance between collapsed clusters and from either source to every cluster, with any bounded clock shifts included, and put \(h=1+g,\ \rho=C h^{-3}\). Let \(K_0,K_U\) be the native ordered contractions on the flat and modified histories, each divided by its own AP vacuum trace.

For \(J\rho\) smaller than a fixed constant,
\[
 |K_U-K_0|
 \le C_\alpha\left[J N^{-4}h^{-4}
              +N^{-3}h^{-2}(J\rho)^2\right]. \tag{*}
\]
For a fixed number of clusters with macroscopic buffer this is \(O(N^{-8})\). At spacing \(g\gtrsim N/J\), \(J=o(N^{3/5})\) makes the error \(o(N^{-5})\). This is a true nonstationary selected thermal entry, not static transfer spectral calculus on an averaged background.

## AP free contractions and derivatives on pins

The genuine flat free Fourier \(S_0(k)\) has uniformly bounded spectral projections and \(E(k)=|\log s_\pm(k)|\gtrsim|k|\) in the physical mass window. For a leg at cyclic distance \(d\le N/2\) the two exact AP thermal image branches have magnitudes bounded by \(e^{-c d |k|}\), with its original spin/color matrices and thermal denominator. Any bounded number of free half or whole factors only changes the constant. At a dipole endpoint the translation difference contributes \(e^{\pm i k_i}-1\), bounded by \(|k|\), with no inverse or lower-bound assumption. For \(q=0,1,2\) derivative endpoints its contraction is at most \(C(1+d)^{-3-q}\): apply
\[
 N^{-3}\sum_{k}|k|^q e^{-c d|k|}
 \le C_q(1+d)^{-3-q}
\]
on the actual periodic spatial grid. This follows by integer-shell counts, with zero momentum contributing only when \(q=0\) and then at most \(N^{-3}\). Small \(d\) uses the trivial finite grid bound. This is an estimate of native AP propagators, not of a substituted scalar kernel.

In particular \(K_0=O(N^{-5})\). For adjoint pins made from the same site, direction and unit doubled spin/color coordinate, in the positive coefficient ordering of AP_NATIVE_BUFFERED_DIPOLE_THERMAL the free entry also satisfies \(K_0\gtrsim N^{-5}\). At spatial momentum \(2\pi e_i/N\) the two Nambu energies satisfy \(N|\log s_\pm|\le C\) by the actual free dispersion and \(|\mu|\le1\); hence the eigenvalues of \(S_0^{-\ell}(I+S_0^{-N})^{-1}\) at this momentum have a uniform positive lower bound for the macroscopic allowed clock. The dipole Fourier norm squared at this momentum is \(N^{-3}|e^{2\pi i/N}-1|^2\gtrsim N^{-5}\). Other modes of this positive coefficient entry cannot cancel. Thus for these matched pins the above \(o(N^{-5})\) is a relative result as well. No positivity is claimed for arbitrary off-diagonal or unreflected modified entries.

## Exact ownership of vacuum and surviving contractions

By AP_NATIVE_BUFFERED_ODD_BLOCK_CLUSTERS, collapse each cluster to a single even relative Gaussian \(G_j\), with fixed maximum Clifford degree and bounded total ordered coordinate Majorana coefficient norm, in the precise original slice order. Its one-cluster free expectation \(\mu_j\) has modulus bounded below independently of \(j,N\). In a palindrome it is positive, and for a general sufficiently small cluster the bound follows from \(|\mu_j-1|\le1/2\). Divide each cluster by \(\mu_j\) in both the marked and unmarked traces, which changes neither their ratio nor any AP contraction. With original free expectation \(\langle\,\cdot\,\rangle_0\), write \(Z_*=\langle\prod_j G_j/\mu_j\rangle_0,\ Y_*=\langle d_2(\prod_j G_j/\mu_j)d_1\rangle_0\), with the symbols placed in their actual chronological order. The native marked contraction is \(K_U=Y_*/Z_*\).

In the exact Wick expansion call a cluster active if it has an edge to a different vertex. An inactive cluster sums exactly to one, including its actual equal-clock contractions. The Wick sign factorizes on it and on disconnected components because vertices of even parity can be transposed past other vertices with even total fermion sign; more generally each disconnected pairing factor uses the induced order of its own field slots. Every active cluster has positive even cross degree. The vacuum bound of AP_NATIVE_GROWING_BUFFERED_ODD_CLUSTERS gives \(|Z_*-1|\le C(J\rho)^2\), by grouping with exactly \(s\ge2\) active clusters, bounding cross leg choices by \(C^s\), matching count by \((D_*s)^e\) with \(e\) cross edges, and using \(\binom Js\le(e_{\rm Euler}J/s)^s\). Every vacuum term has \(e\ge s\). Thus the *rescaled* vacuum has \(|Z_*|\ge1/2\), with no approximation to its actual value in the ratio.

The two source vertices have degree one, so they belong to the same connected Wick component. If their sole edge joins them directly their contribution sums exactly to \(K_0Z_*\). Any other term has both dipole legs on distinct source-edge-to-cluster contractions, and \(s\ge1\) active clusters, with \(e\ge s+1\) cross edges in total (including disconnected vacuum components). For \(s=1\) both dipole legs go to the same cluster. At least one of the source distances is \(\ge \alpha N/2\), so the two edges cost \(C N^{-4}h^{-4}\). Additional edges/monomial sums cost only a fixed constant; sum over \(J\) choices.

For \(s\ge2\), extract \(h^{-2}\) from the two derivative endpoints, then find a simple path between the two sources. It has at most \(s+1\) edges, and at least one long edge by the cyclic triangle inequality. Its site-decay factor is \(C_\alpha N^{-3}(s+1)^3\); if it is also a dipole edge, its extra \(h^{-1}\) remains valid. All other site-decay factors are bounded by \(\rho\). Counting choices as in the vacuum bound, with \(e-1\ge s\), gives
\[
 |Y_*-K_0Z_*|_{s\ge2}
 \le C N^{-3}h^{-2}\sum_{s=2}^J \binom Js C_1^s (D_*s)^{s+1}
              (s+1)^3\rho^s
 \le C'N^{-3}h^{-2}(J\rho)^2.
\]
The last estimate is the sum of \(s^4 x^s\) on a sufficiently small fixed interval, and using the minimal \(e\) is valid once \(D_*J\rho<1\). Division by \(|Z_*|\ge1/2\) proves (*). At \(g\gtrsim N/J\) the relative error to the matched \(N^{-5}\) free scale is \(O(J^5/N^3+J^{10}/N^6)\). Multiplying each pin by \(N\) for physical divided derivatives just multiplies both the entry and its error by \(N^2\).

The exact replay checks active parity, direct-source cancellation classification, distinct dipole-leg weights, geometric long-edge reservation, and the integer scaling identity. It does not model the interacting typical probability of this class, moving pin links, coincident contacts, or the continuum graded OS gate.
