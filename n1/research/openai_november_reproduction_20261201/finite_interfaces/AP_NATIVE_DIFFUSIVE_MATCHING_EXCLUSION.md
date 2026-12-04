# Native strict-strip exclusion after gauge-covariant diffusive source transport

Keep the actual signed Wilson–Majorana AP vacuum, bare cap, and running law of the all-grade matching theorem at immutable commit 9a0c7e714976a50fa07b0708280fa49191000c90. Fix \(b<13/10\), \(m\ge-b/\beta\), and strict \(0<\gamma<13/10-b\). The donor gives constants \(C\) and \(\alpha_0\ge\log(1+\gamma/\beta)\) such that an original \(K\)-row coordinate cofactor (even \(K\)) costs at most \(C^{K/2}e^{-\alpha_0 L_*}\) in **absolute marked integral** divided by the original signed \(Z_m\). A gauge-dependent coefficient is admissible at its individual uniform supremum. No phase-quenched law or auxiliary vacuum is used below.

Take \(2r\) labels, with anchor time slabs pairwise separated on the periodic circle by at least \(D>0\). The original coherent polynomial is odd in each designated label and may include extra contacts with even degree; to use the statement either attach those contacts to existing labels with odd net degrees preserved or put them in separately designated slabs satisfying the same exit-distance bound for the odd slots. Apply a fine gauge-covariant lattice heat transport of duration \(s\ge0\) to each fine coordinate row, preserving the prescribed AP seam. The generator is the nearest-neighbor covariant adjacency minus \(2d\) on a four-dimensional torus (unit jump rate per oriented direction). One may compose covariant heat maps on different gauge histories, for any gauge-dependent histories in the same original sample, with total duration at most \(s\) per row. A row remains one Grassmann factor; coherent sources are substituted before evaluating the full undivided Pfaffian. This is a statement about these concrete source maps, not about replacing the dynamics by an arbitrary Wilsonian push-forward.

For fixed total degree \(K\), one has
\[
 \big|\text{original signed normalized transported reading}\big|
 \ \le\ L_K (2d_{\rm int}\sqrt C)^K
 \exp\{-\alpha rD+2sK(\cosh\alpha-1)\},\qquad 0\le\alpha\le\alpha_0 .
\]
Here \(d_{\rm int}\) is a safe upper bound on the onsite spin/color dimension and \(L_K\) is the sum of individual suprema of the starting degree-\(K\) blade coefficients; use any sharper admissible majorant. For degree zero the parity premise is impossible. This estimate also applies with different row durations by replacing \(sK\) by their sum.

**Geometric part.** In any perfect matching of the final coordinates, each odd label uses at least one edge leaving that label. At least \(r\) distinct edges therefore cross label boundaries. If the untransported anchor times of an edge are separated by at least \(D\), its original periodic maximum-coordinate length is at least \(D-\delta_i-\delta_j\), where \(\delta_i,\delta_j\) are the corresponding actual periodic temporal displacements after transport. Every vertex occurs at most once, so \(L_*\ge rD-\sum_i\delta_i\). This remains valid when transported supports overlap. If duplicate Grassmann coordinates occur, the original coefficient is identically zero, rather than requiring a division by a Pfaffian.

**Transport part.** Expand the bounded heat operator in random-walk paths. Every actual AP sign and product of unitary fine link matrices stays in the source; for an individual matrix entry its absolute supremum is dominated by the corresponding scalar nearest-neighbor heat kernel. This is an entrywise majorant, so it can be summed after taking the coefficient suprema, unlike a bare inequality for the supremum of a summed norm. Composed histories obey the same scalar convolution bound by the triangle inequality for unitary products. On the lifted temporal walk \(X_s\) the positive and negative jump clocks have independent Poisson means \(s,s\). Periodic displacement is no larger than \(|X_s|\), therefore
\[
 \sum_y P_s(x,y)e^{\alpha\delta(x,y)}
 \le \mathbf E e^{\alpha |X_s|}
 \le 2e^{2s(\cosh\alpha-1)}.
\]
This uses neither a heat estimate for an actual interacting state nor AP path positivity; positivity is only a scalar majorant of the coherent source coefficients.

With \(\alpha_*=\min(1,\log(1+\gamma/\beta),rD/(4sK))\) (omit the last term when \(s=0\)), \(2sK(\cosh\alpha_*-1)\le 2sK\alpha_*^2\le \alpha_*rD/2\). Since one may lower the donor exponent without altering \(C\), even a vanishing \(\alpha_*\) here creates no loss of strict-strip constants. Consequently the suppression is at least
\[
 \exp\{-\tfrac12 rD\min(1,\log(1+\gamma/\beta),rD/(4sK))\}.
\]
For fixed degree and \(D\ge\rho N-O(1)\), this is \(\exp[-c\min(N/\log N,N^2/s)]\), with \(\beta\asymp\log N\). So polynomially normalized fixed-degree originally separated odd native sources still vanish for any \(s=o(N^2/\log N)\), even though the smearing radius can be far larger than the strict strip's single-line screening length. If there is no polynomial normalization, \(s=o(N^2)\) suffices. Nonzero physical limit for sources with that transport locality implies the same necessary original \( \liminf(-\beta m)\ge13/10\); it does not locate the tuned mass or infer positivity outside the strip. At diffusive duration proportional to \(N^2\), no decay in this estimate is guaranteed.

An unbounded coherent expansion with factorizable degree majorants \(L_K\le T^K/K!\), \(T\) fixed, obeys a related result. For an external factor \(N^p\), split at \(K_*=\lceil (p+3)\log N/\log\log N\rceil\). Use \(\alpha=0\) and Stirling on higher degrees to beat \(N^p\). On the retained degrees use the above \(\alpha_*\) for \(K_*\) and sum the bounded entire series. This gives zero whenever \(s=o(N^2\log\log N/(\log N)^2)\). It is conditional on the stated coefficient norm controlling the **source after its actual contact convention**, not on formal Grassmann expression counts. Neither conclusion controls arbitrary source maps without a gauge-uniform scalar transport majorant, or arbitrary multiplicative exponentially large wave rescalings.
