# X3: odd-cutoff bare chessboard bound using transfer norms, with subextensive true normalization loss

This supplies the missing bad-plaquette density estimate for odd N, without a fake admitted extension or changing the physical AP regulator. The auxiliary even rectangle occurs only in a bare gauge estimate. The final massless gauge tilt, fermion field, AP seam, and normalized cubic remain those at the original odd N.

## One-axis genuine slab kernels

Divide each bare Wilson×collar plaquette factor by its maximum so it lies in [0,1]. The actual normalized factor w is central and positive type: Wilson has nonnegative coefficients from powers of the fundamental character, the specified collar is positive type, and the pointwise product preserves this. For a chosen axis, take the state space to consist of all transverse link variables on one slice. With S(U) the product of plaquette factors within that slice and K(U,V) the integral of the perpendicular plaquette factors over all connecting normal links, the unmarked transfer is T(U,V)=S(U)^(1/2) K(U,V) S(V)^(1/2). It is real nonnegative as a kernel; it is also a PSD operator. To see the latter, before averaging the slice gauge variables, K_target is convolution by the product of positive-type w on the transverse link group. Averaging normal links implements the orthogonal projection onto slice gauge-invariant functions; the convolution commutes with this projection by conjugation invariance of w, hence their product is PSD. Sandwiching by the half spatial factors retains positivity. T is compact trace-class by the positive continuous kernel on compact Haar state space, with Tr T≤1 from the diagonal bounded by one; its true bare period-L partition is Tr T^L.

For any specified plaquette pattern assign a plaquette perpendicular to this axis to its own connecting slab, and any within-slice plaquette to its outgoing slab. Then the constrained partition is Tr(T_1...T_N), with each T_i real, bounded Hilbert–Schmidt. Within-slice indicator simply multiplies T_i on the chosen side; crossing indicators are inserted inside the exact normal-link integral in K. There is no PSD claim for T_i. The adjoint kernel is the same slab reflected in the chosen axis, including all actual event locations, because swapping endpoints reverses normal links through Haar inversion; the plaquette chord is invariant under reversal. Thus products of T_i and T_i* have exact bare path-integral interpretations, even when the collar has hard zeros.

## Odd dissemination with reference comparison

For N odd, Schatten Hölder and monotonicity give
    Tr(T_1...T_N) ≤ Π_i ||T_i||_N ≤ Π_i ||T_i||_(N−1)
      = Π_i [Tr((T_i* T_i)^((N−1)/2))]^(1/(N−1)).
Each bracket is the genuine alternating slab dissemination on an auxiliary period-N−1 rectangle with all other dimensions unchanged. If a within-slice event occurs from two adjoining reflected slabs, it is duplicated at most twice in that direction; the indicator product and action interpretation remain exact. Apply the same inequality on each of the remaining original odd axes, independently to each previous bracket. A branch chooses one old anchor slice along each unprocessed axis. Earlier reflections do not change coordinates on unprocessed axes, so the terminal branches correspond to the original anchors. Use one fixed designated plaquette per cube for a specified event family; if a terminal anchor carries an event, its dissemination forces the same chord bound on c(N−1)^4 distinct actual plaquettes of the final even rectangle (multiplicity at most 2^4). Otherwise that terminal branch is unmarked. All branches appear to exponent (N−1)^(-4). Finite orientation/offset families cover arbitrary physical plaquette counts as before.

For any single-axis step compare its genuine bare partitions on the corresponding rectangular geometry. By log-convexity in p of Tr T^p on the fixed state space and Tr T≤1,
    [N/(N−1)] log Z_(N−1)−log Z_N ≤ −log Z_N/(N−1)^2.
Indeed interpolate at p=N−1 between 1 and N. The true bare Z_N≥exp(−C V log β) uniformly on all rectangles used here, simply by the product Haar ball of link radius c/√β around identity, on which all plaquettes are thermally small and the original collar is bounded below. This establishes a cost O(N² log β) in log for that axis, and at most a fixed multiple after four axes including exponent factors N/(N−1). No comparison of admitted fillings between lattices is invoked.

For a nonempty terminal branch, spend half Wilson damping on its c(N−1)^4 bad plaquettes and use the standard bare half-beta gauge ratio exp(C(N−1)^4) on that final rectangle. Dividing the product estimate by the original true unmarked Z_N now gives
    P_bare,N(M given anchor events) ≤ exp(C N² log β + C M − c β λ² M).
The baseline O(N² log β) term is subextensive and is absorbed into C V alpha in the original massless on-shell comparison, with alpha=β^-1/15(1+logβ)^2. The off-shell massless energy bound remains the independent original odd-N bound. Therefore the bad-plaquette moment in the preceding regular three-soft argument, kinetic exclusion, and regular three-soft bridge to β^-33/100 with o(R^-9) extend to all prescribed N. No individual event straddling a link plane was subjected to an RP assumption. Exact mixed raw terms, subsequent polynomial bands, and any score remain open.


## Uniform bare half-weight ratio on the auxiliary rectangles

Here each length is \(N\) or \(N-1\), and every factor is the normalized central Wilson weight times the actual collar. In a chosen time direction fix the time links on the open lines \(0,\ldots,L_4-2\) by Haar tree gauge, leaving one Polyakov link per spatial site and \(3V\) spatial links. Denote the number of spatial sites by \(V_s=V/L_4\). In the upper bound for \(Z(\beta/2)\), discard all plaquette factors except the time-space Wilson factors on the open lines. Along each row of spatial links the products of successive links are independent Haar coordinates, so the upper bound is \((C\beta^{-3/2})^{3V-3V_s}\), by the elementary \(SU(2)\) class integral. For the lower bound on \(Z(\beta)\) put every remaining link in the same \(c/\sqrt{\beta}\) Haar ball. All plaquettes are within the true collar and their weights contribute at least \(e^{-CV}\); there are \(3V+V_s\) remaining Haar coordinates. Thus
\[
 \frac{Z(\beta/2)}{Z(\beta)}
 \le e^{C V+C V_s \log\beta}
 \le e^{C' V}.
\]
This applies to all terminal auxiliary rectangles regardless of divisibility by three. Haar tree gauge only changes integration coordinates; it does not drop Polyakov links from the lower bound. The moment on the original odd lattice therefore uses the same normalization as on the even lattices.
