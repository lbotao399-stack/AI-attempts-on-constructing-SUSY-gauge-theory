# Actual AP radial-blade long-clock screening on the all-period angular strip

Let \(\beta=4\log N\), temporal AP and real spatial seams as in the native transfer. For any fixed \(0<b<77/100\), use the all-period clipped normalization in [the native clipping estimate](../majorana_elimination/all_period_clipped_normalization.md), on \(-b/\beta\le m\le1/2592\) with the original cap. This argument needs only that estimate, the original finite-volume transfer with \(0<\kappa<1/6\), and uniformly bounded finite-degree canonical row products on each source slice. It does not use a spatial cutoff for their rows, their smoothness in the gauge variables, or a fixed support independent of \(N\).

In particular take the radial packet \(O=M P\) from the [spectral-overlap packet](ODD_NATIVE_RADIAL_SPECTRAL_OVERLAP_CLOCK.md): \(M=|B_L|\) is bounded, gauge invariant and continuous, and \(P=iP_1P_2P_3\) is the volume-independent norm-one real orthonormal axial Clifford blade at the same root. The two radii may grow as in that note. The conclusion is
\[
 0\le C_O(t)\le C_b\beta^3
       [e^{-c_b \min(t,N-t)/\beta}+e^{-c'_b\beta^2}],
 \qquad 1\le t\le N-1 .
\]
Constants can be reduced or enlarged without changing the range. Hence at \(N/3\), the exact AP clock of this packet vanishes faster than every \(N^{-k}\) even after polynomial renormalization, on **all** admitted \(3\mid N\). The conclusion also applies to the unit axial blade and to the linear (one-color) Clifford packet with uniformly bounded coefficient row norm. This is a long-clock upper bound, compatible with the documented short-clock lower bounds.

## Exact native insertion and its coefficient class

Use the original coherent source theorem at f368a97fba6afa57ba472e898fe71144a4a1aa5d, signal/sources/source_transfer_theorem.md equations (8), (9), (11)–(16), (21)–(23). With \(T=A^{1/2}K A^{1/2}\), \(A=vF\), the prescribed operator \(O\) in the original trace gives literal slice insertion
\[
 A^{1/2}O A^{1/2}=v\widetilde O F,\qquad
 \widetilde O=F^{1/2}O F^{-1/2}.
\]
Here \(F=F_\kappa(U)\) is the positive Fock operator of the same spatial slice. \(\widetilde O=M i\,\widetilde P_1\widetilde P_2\widetilde P_3\) as a product of bounded linear canonical rows after one-body half-conjugation; it is not the product of the Grassmann symbols of those rows. The one-body \(\operatorname{Ad}_F\) matrix \(S\) is uniformly positive bounded and uniformly invertible for this compact hopping range. Decompose any transformed row in the basis \((c,\eta)\), with \(\eta=F c^\dagger F^{-1}\). Indeed the creation block of the \(\eta\)-rows is the creation principal compression of \(S\), with inverse bounded by its lower spectral floor; solve the creation coefficients first, then solve the remaining annihilation coefficients by subtraction. All resulting Euclidean row norms are \(O(1)\), independent of spatial volume.

Now expand three factors in that basis, and reorder each with all annihilation rows on the left. The mixed CAR anticommutators are bounded scalars by the row bounds, and the \(\eta\)-rows anticommute among themselves by conjugation. Each generated term therefore has degree 3 or 1; these degree-1 contacts are retained. The sum has a bounded number of terms and \(\eta_1\cdots\eta_s F=F c_1^\dagger\cdots c_s^\dagger\), with linear row coefficients in the symbols on the right. Equation (8) gives the exact Grassmann word by multiplying each coefficient by the matching power \((2\kappa)^{d/2}\). Those powers and the row norms are uniformly bounded. Both parity and gauge invariance are preserved by the complete algebra: \(F\) is covariant, the CAR decomposition commutes with the gauge action, and the complete \(M P\) is invariant. Coefficients may depend on links everywhere in that spatial slice and may be nonpolynomial (including \(M\)); at fixed field each is simply a bounded scalar or a bounded norm linear row. No spatial decay of these coefficient rows is required because all their fermion coordinates are still **on the source slice**. Use ordinary trace and the same holonomy projection so the AP seam, original charge Pfaffian normalization and all signs are unchanged. At no point take a product of literal coincident Grassmann symbols instead of the already-completed source, or drop a contraction term.

## Signed estimate at original normalization, including Pfaffian zeros

The clipping result constructs an actual all-period good event \(v_{\rm bad}=0\), on which the physical oriented \(p>0\) and \(\operatorname{Re}D_m\succeq c_b/\beta\) (intersection with positive mass bounds only improves it). Physical \(\|(D_m)^{-1}\|\le C\beta\). Multiply by the diagonal exponential weight \(e^{\gamma d_{\rm time}(s,t_0)}\) with \(d_{\rm time}\) periodic temporal distance, constant over an entire spatial slice. The conjugation changes each temporal nearest-neighbor hop by \(O(\gamma)\), spatial hops not at all, and does not change or unweight the AP signs. With \(\gamma=c_b''/\beta\) sufficiently small, the inverse of the conjugated matrix is also bounded by \(C\beta\) by Neumann perturbation. Thus the full block inverse between distinct temporal slices has operator norm at most \(C\beta e^{-c_b''\min(t,N-t)/\beta}\), including all spatial positions. The charge matrix in the Wick contraction is on-site, so the same bound holds for Wick entries between arbitrary bounded-norm rows on the two slices.

Every surviving term has odd-degree rows on *each* marked slice, hence at least one crossing in any Wick pairing. Since the complete number of rows is at most six, good-field magnitude is bounded by \(C\beta^3 e^{-c_b''\min(t,N-t)/\beta}\,p\), pointwise. No cancellation or sign assumption is used in the ordering of the crossed edges. The good vacuum integral divided by actual \(Z\) is \(1+O(e^{-c\beta^2})\). On the complement never divide by \(p\). The original undivided degree-\(2j\) coefficient is bounded for arbitrary unit rows by \(a^{-j}H_a\) (extend by multilinearity/exterior volumes to the finitely many bounded-norm rows), \(j\le3\), \(a\asymp\beta^{-1}\) on the small-mass part and \(a\ge c/\beta\) generally. This uses exactly the paired singular value comass in all_period_clipped_normalization.md and so is fieldwise independent of gauge dependence of rows. Its bad integrated absolute value in original signed \(Z\) units is \(C\beta^3 e^{-c'\beta^2}\), using \(H_a\) bounded by the lifted partition density with the original exceptional bound. Trace positivity gives nonnegative \(C_O(t)\), not a positive unintegrated Pf assumption.

## Direct spectral low-gap obstruction and precise scope

On the narrower \(m\ge-.48/\beta,\ |m|\lesssim\beta^{-1}\) strip of the actual radial Fisher packet, its \(C_O(0)\ge c/(\beta L^4)\), \(L\le\beta^{1/5}\). Define the native probability \(\mu_O\) by the full folded positive \(t=0\) transition weights divided by \(C_O(0)\), with gap \(\lambda=|\log\lambda_i-\log\lambda_j|\) in lattice time units (allow \(\lambda=\infty\) for a null transfer eigenvalue if needed). Its exact weight factor at positive time is
\[
  C_O(t)/C_O(0)=\int
       \frac{e^{-t\lambda}+e^{-(N-t)\lambda}}{1+e^{-N\lambda}}
          \,d\mu_O(\lambda)
 \ \ge\ \tfrac12 e^{-t\Lambda}\mu_O([0,\Lambda]).
\]
Take \(t\asymp \epsilon\beta^3\le N/2\) with a small fixed \(\epsilon>0\), and \(\Lambda=c_b''/(2\beta)\). The original long-clock upper bound implies \(\mu_O([0,\Lambda])\le C\beta^{24/5}e^{-c'''\beta^2}\) after reducing constants, since both the crossing term and the absolute exceptional term still have strict negative exponents when multiplied by \(e^{t\Lambda}\). The \(O(1/N)\) gap band is strictly inside this blocked interval. So the short-clock transfer strategy does not merely lack a native low-band witness: on the strip where its input was proved, there is a quantitative original-law *exclusion* of one.

Earlier X3 strict-subpole vanishing uses a cofinal compatible cube tiling and is stated for fixed bounded fine support single-slot insertions. This argument uses the already established all-period angular clipping (typically a narrower mass theorem than the optimized subpole coefficient) and removes **all spatial row-support constraints for a fixed number of bounded-norm canonical rows on each marked slice**, including the actual growing radial and widely spread axial mark and their nonlocal-in-space \(F\) shears. It does not cover nonlocal-in-time operators, degree diverging without controlled comass, nonpolynomial growth of the external normalization, or the tuned trajectory outside the angular strip. For this operator class and polynomial normalization on all admitted periods, a nonzero separated continuum result therefore needs a mass sequence outside every fixed \(b<.77\) angular band eventually (\(\liminf(-\beta m_N)\ge.77\) if the intended nonzero limit is along all admitted cutoffs). On compatible cube subfamilies the stronger optimized \(b_{\rm pole}\) threshold remains the relevant existing benchmark for its previously formalized source class; because those estimates also hold for arbitrary bounded gauge spectators and fieldwise comass, the same finite-degree one-slice conversion can be separately imported there. Next admissible negative-mass investigation is at or beyond the appropriate pole/conditioning edge, not increasing spatial radius on the strict angular strip. No core gate closure or score credit.



## Compatible optimized threshold and a cap on the relative clock

On the [compatible-torus signed angular result](../continuum/x3_b08_full_tube_odd_source_vanishing.md) the exact same argument requires only the good inverse-norm bound \(C_b\beta\), not positive real part of \(D_m\), and the original normalized bad cofactor bound. It therefore applies to these spatially unrestricted bounded-row packets on that family for each strict \(b<b_{\rm pole}\). The all-period result above uses the separate \(77/100\) threshold. A fixed-degree expansion supported in two disjoint finite time slabs with odd total degree in each also forces one crossing: replace the clock by the minimum periodic distance between the slabs. This assumes the stated bounded-row expansion exists; it does not apply to a general time-delocalized mark.

For a unit blade, or any mark with a polynomial lower bound on \(C(0)\), the same spectral exclusion gives
\[
 \frac{C(t)}{C(0)}\le 2 e^{-c t/(2\beta)}
                    +C\beta^A e^{-c'\beta^2},
 \qquad 0\le t\le N/2,
\]
for some fixed \(A\), for example \(A=24/5\) for the normalized radial family above. This follows by splitting the actual folded measure at \(c/(2\beta)\). In particular a fixed fraction of the native zero-clock norm cannot persist at clocks growing faster than \(\beta\) on this mass strip. This is an exclusion for the marked family, not a global transfer spectral gap.
