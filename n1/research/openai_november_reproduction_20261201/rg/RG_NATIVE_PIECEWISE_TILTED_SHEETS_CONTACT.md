# Native AP mass contacts on piecewise tilted affine clock supports

Retain the original four-dimensional Wilson–Majorana AP free comparison at \(m=\mu/N\), \(|\mu|\le1\), the existing admissible arbitrary-strength bounded-diameter clusters of actual changed links, and the original two separated on-site bare-mass probes at the same spatial site. Each probe is still macroscopically buffered from each changed link; no changed phase, gauge weighting, or mark. Suppose all cluster endpoints are contained in the union of at most \(K\) graph sheets
\[
 S_i=\{(t,x):t=a_i\cdot x+b_i\bmod N\},\qquad a_i\in\mathbb Z^3,
\]
where \(K\) and a bound on \(|a_i|\) are fixed, but the offsets \(b_i\) are arbitrary, even \(N\)-dependent. Any subset of those sheets is allowed, including clipped piecewise tilted graphs and crease intersections. Choose one endpoint as representative per cluster and require representatives to have **spacetime** cyclic distance at least \(R\), a sufficiently large fixed constant. This is weaker than spatial separation between different sheets. Stacked sheets may reuse spatial positions at different clocks.

Then, for \(J\) actual clusters, the original native inverse exists and the same Hessian orientation obeys
\[
 |H_U-H_0|\le C JN^{-9},\qquad -H_U\ge \tfrac12c_\delta N^{-6}.
\]
In particular \(J=\Theta(N^3)\) is permitted at constant spacing when the same source buffers leave room. This is a deterministic fixed-support result; it does not give interacting gauge probability or control the physical critical trajectory.

## Parallel sheets with arbitrary offsets

For common slope \(a\), use the original AP seam transport and shifted tangent momentum \(q=k+ap\) of RG_NATIVE_TILTED_CLOCK_SHEET_CONTACT. The cross-sheet multiplier is \(N^{-1}\sum_{p\ \mathrm{AP}}e^{ipd}D_0(p,q-ap)^{-1}\) for clock offset difference \(d\in\mathbb Z\). Its operator norm is bounded uniformly in \(d,N,q\). To see this, make the same small singular chart centered at \(p_*=(a\cdot q)/(1+|a|^2)\). The exact Wilson inverse differs from the linear Dirac inverse by uniformly bounded terms there, and the complement is bounded. The constant numerator on the singular line costs only the normalized absolute sum of \(s/(u^2+s^2)\), as in the one-slope theorem, with \(u=p-p_*, s^2=(m^2+|v_*|^2)/(1+|a|^2)\). At \(q\ne0\) the shifted grid implies \(s\ge c_a/N\); at \(q=0\) pure mass uses the AP gap; a zero numerator is harmless.

The odd numerator requires retaining, not approximating, the arbitrary phase \(e^{ipd}\). Let \(\Delta=2\pi/N\); pair magnitudes \((j+\theta)\Delta\) and \((j+1-\theta)\Delta\), \(0\le\theta<1\), in the symmetric singular cutoff, leaving at most one unmatched endpoint away from zero. At \(q\ne0\), the first pair is bounded in normalized size by \(1/(Ns)\); if \(q=0\), the grid is exact half-integer and the first magnitude is \(\Delta/2\), giving the same uniform conclusion without \(s>0\). For \(j\ge1\), replace the magnitudes in the **real amplitude** \(u/(u^2+s^2)\) by \(u_j=(j+1/2)\Delta\); the error is at most \(C/(j^2\Delta)\) per pair by the derivative bound. Preserve the two original phases. After factoring out a common phase of modulus one their difference is exactly \(2i\sin((j+1/2)\tau)\), \(\tau=d\Delta\bmod2\pi\). After normalization, the resulting series is bounded by the uniform estimates for
\[
 \sum_{j\le M} \frac{j+1/2}{(j+1/2)^2+(s/\Delta)^2}\sin((j+1/2)\tau).
\]
Indeed sum the coefficients with \(j+1/2\le s/\Delta\) absolutely (at most a constant); on the rest replacing by \(1/(j+1/2)\) costs \(\sum_{j+1/2>s/\Delta}(s/\Delta)^2/(j+1/2)^3\le C\). The half-integer sine sums weighted by \(1/(j+1/2)\) are uniformly bounded even on subintervals: replace \(\tau\) by \(2\pi-\tau\) when needed, use \(|\sin((j+1/2)\tau)|\le(j+1/2)\tau\) below \(1/\tau\), and use geometric-series partial sums bounded by \(1/|\sin(\tau/2)|\) and Abel summation above it. The wrap of the actual AP phases by \(N\) only gives an overall sign. This proves uniform boundedness for all relative parallel offsets, including coincident sheets.

## Distinct slopes: summable weighted cross-sheet absolute kernel

For sheets \(i,j\) with \(a_i\ne a_j\), let \(d(x,y)\) denote cyclic spacetime distance of the two sheet points, and put
\[
 h_i(x)=\operatorname{dist}_N((a_i-a_j)\cdot x+b_i-b_j,0),\qquad
 h_j(y)=\operatorname{dist}_N((a_i-a_j)\cdot y+b_i-b_j,0).
\]
Periodic triangle inequality gives \(h_i(x)\le C d(x,y)\) and \(h_j(y)\le C d(x,y)\) with constants uniform in offsets. Let \(j_*\) be a spatial coordinate where \(w=a_i-a_j\) is nonzero. Within a spatial torus ball of radius \(\ell\ge1\), the number of \(y\) with \(h_j(y)\le s\) is at most \(C(\ell+1)^2(s+1)\). To prove it, choose the other two coordinates in \(O((\ell+1)^2)\) ways and lift the \(j_*\)-interval to at most \(O(\ell+1)\) consecutive integers, splitting at a seam if needed. The affine image under nonzero fixed \(w_{j_*}\) crosses only \(O(1+|w_{j_*}|)\) period translates of any interval when \(\ell\le C N\); each permissible transverse interval contains \(O(1+s)\) integers. For \(s>N/2\) the same displayed bound is trivial.

Apply weighted Schur to \(\|G_0((t_i(x),x),(t_j(y),y))\|\le C(1+d(x,y))^{-3}\) with respective weights \((1+h_i(x))^{-1/2}\), \((1+h_j(y))^{-1/2}\). In a dyadic spacetime shell of outer radius \(\ell\), one has \(h_j(y)\le C\ell\), and the slab count, summed over dyadic \(h_j(y)\), gives total weight at most \(C(\ell+1)^{5/2}\). Multiplying by the kernel bound gives \(C(\ell+1)^{-1/2}\) per shell. The first possible shell has size at least \(c(1+h_i(x))\), so the full row sum with weight is at most \(C(1+h_i(x))^{-1/2}\); reversing \(i,j\) gives the column inequality. There is no cancellation hypothesis when slopes cross and no separate control of a crease is required. Together with the parallel result, the restriction to the direct sum of all \(K\) sheet labels has a uniform operator norm. Repeated physical points on multiple labels do not invalidate the finite-\(K\) bound.

## Same native interface and contact

Assign each endpoint to one eligible sheet, and average it in that layer over a spatial cube of radius \(cR\), with that layer's original AP transport. A tangential displacement of size \(cR\) moves the physical endpoint by at most \(C_a cR\). Make \(c\) small; for endpoints of different clusters the smoothed supports cannot overlap on any common layer since original spacetime separation is \(R\) up to the fixed diameters. Inside each cluster there is only a fixed overlap multiplicity. Thus the smoothing embedding into the direct sum has norm \(CR^{-3/2}\), and the compressed free inverse (including mixed slopes) has norm \(CR^{-3}\). Drop the cluster-diagonal blocks at cost at most a factor two.

The old first difference bound \(C(1+d)^{-4}\), telescoped along each actual tangent lift, bounds the off-diagonal smoothing discrepancy by \(CR(1+d_{ij})^{-4}\). In any spacetime ball of radius \(\ell\ge R\), each sheet contributes at most \(C(1+\ell/R)^3\) representatives: their spatial projections are \(c_aR\)-separated on that sheet because cyclic time distance is bounded above by \(C_a\) times spatial distance. Sum the discrepancy over dyadic spacetime shells to get both row and column sums \(CR^{-3}\). This is the actual off-diagonal free interface, with no bare normalization change.

Invert with the original single-cluster blocks and a Neumann bound as before, preserving the original signal and both macroscopic buffers. The two external free block vectors from the probes are \(O(\sqrt{J}N^{-3})\); Woodbury gives the same \(O(JN^{-6})\) error in each cross propagator. Pairing in the original AP Hessian gives \(O(JN^{-9}+J^2N^{-12})=O(JN^{-9})\), with \(J\le C K(N/R)^3\), and increasing the fixed separation constant makes the error less than half the original flat margin. No average over histories has been substituted.

For a growing sheet list the proof also gives the explicit sufficient condition \(R^3\ge C K\), with only the slope bound and cluster diameter fixed: each pairwise sheet block has a uniform norm, hence the direct-sum norm is at most \(CK\); the mixed-interface packing estimates likewise multiply by \(K\). The smoothing overlaps are still bounded within each assigned layer independently of the number of labels. The resulting true inverse changes the same contact by \(CJN^{-9}\) with \(C\) uniform, because \(J\le CK(N/R)^3\) and the interface is uniformly invertible once \(K/R^3\) is small. This is a sufficient geometrical trade-off rather than a claim for arbitrary growing-curvature graphs.

The companion replays 675 modular native Wilson AP Fourier reconstruction fixtures (including offsets larger than a period), 21,504 exact shifted phase pairs, and 3,365,100 exact integer spacetime/slab/weighted geometry checks, for 19,114,782 comparisons in total. The uniform norm bounds above are analytical, not inferred from finite fixture sizes.
