# Native center disintegration and exact low-activity fiber refresh

On the original periodic four-dimensional gauge torus, disintegrate each fundamental SU(2) link into its adjoint link and a central sign \(\epsilon_e\in\{\pm1\}\) using any measurable lift \(u_e\) of the adjoint link. Conditional normalized Haar uses independent fair signs on all unfixed links. One may restore original gauge coordinates before disintegrating (do not treat absent links of a tree gauge as extra independent signs). Set \(\kappa_p=\operatorname{ReTr}(u_{\partial p})/2\). The conditional Wilson density at fixed original adjoint exterior and primitive seeds is proportional to
\[
   H(\epsilon)\exp\!\left(\beta\sum_p\kappa_p\,(\mathrm d\epsilon)_p\right).
\]
For the original adjoint Wilson–Majorana matrix and physical mass insertions, center signs do not change precision, oriented Pfaffian, adjoint AP seam, or mass tilts. The same conclusion for a strict-strip donor **requires** that the remaining tag/noise likelihood, positivity/support flags, and local source definitions in the representation used are center-blind. On such a fiber \(H\) is constant. If any one dressing or flag sees fundamental lift choices, use the explicit \(H\) instead; the following sampler and bounds do not silently discard it.

## Frustration-free sector and uniform pointwise normalizer bound

Assume all \(|\kappa_p|\ge c>0\) and the preferred sign sheet \(b=\operatorname{sgn}\kappa\) is an actual multiplicative 2-coboundary. Find a satisfying sign cochain by linear algebra over \(\mathbb F_2\); this includes checking the six periodic flux obstructions, not just local closure. After dividing by one satisfying lift, the defect indicator is in \(\operatorname{im}\mathrm d:C^1\to C^2\). Every defect sheet \(D\) in that image has exactly \(|\ker\mathrm d|\) equally weighted lift preimages. Its relative weight is
\[
 w(D)=\prod_{p\in D}a_p,\qquad a_p=e^{-2\beta|\kappa_p|}\le a_*=e^{-2\beta c}.
\]
These quantities are invariant under changing the original lift section. The exact conditional partition relative to the entire satisfying coset is \(Z_{\rm rel}=\sum_{D\in\operatorname{im}\mathrm d}w(D)\).

On the dual complex each such sheet is a closed surface mod two. Split a dual sheet into components with plaquettes adjoining along a full edge. Every component is closed, since all incident plaquettes at a shared dual edge are in one component. Each plaquette has four distinct edges and another plaquette can share at most one of them when \(N\ge4\), so a nonempty closed component has at least five plaquettes. The plaquette adjacency degree is at most 20: each of its four edges belongs to six dual plaquettes. With a deterministic root and spanning-tree DFS traversal, the number of connected size-\(k\) sets is at most \(6N^4\,20^{2k-2}\), by encoding each as a walk of length \(2k-2\). Thus
\[
 B:=\frac{6N^4\,20^8 a_*^5}{1-400a_*}
 \quad (400a_*<1),
 \qquad 1\le Z_{\rm rel}\le
 \prod_C(1+w(C))\le e^B .
\]
The product ranges over closed connected supports; ignoring overlaps and the aggregate coboundary constraint only increases the partition. The exact conditional probability of a nonpreferred lift pattern is at most \(1-e^{-B}\). At \(\beta=4\log N\), any fixed \(c>1/10\) gives \(B=o(1)\) as \(N\to\infty\); at \(N=36,c=1/2\) the exact rational check yields \(B<10^{-13}\). Large local plaquette magnitude alone does **not** imply the sign-sheet hypothesis: local closure can have nonzero torus flux.

## Exact whole-center update without enumerating all sheets

Generate a homogeneous Poisson envelope over all rooted degree-20 encoded DFS walks with \(k\ge5\), intensity \(a_*^k\) per code. Its total intensity is \(B\). Draw a Poisson number of codes of mean \(B\); for each draw size with geometric ratio \(400a_*\) starting at 5, root uniformly from \(6N^4\) plaquettes, and each next edge index uniformly among 20, padding missing neighbors. Retain only the unique canonical walk of a connected closed visited support \(C\) with exactly \(k\) plaquettes: compute its deterministic root and tree walk and compare. Independently thin that walk by \(w(C)/a_*^k\) (zero if invalid). Now each \(C\) occurs as an independent Poisson count of rate \(w(C)\). Reject the entire envelope trial if any retained count exceeds one, any two retained supports meet or share a dual edge, or if their total is not an actual coboundary; otherwise use its defect sheet. This samples every allowed sheet with weight \(e^{-\sum_Cw(C)}w(D)\) before normalizing because connected decomposition is unique. Empty envelope always passes, giving rejection acceptance at least \(e^{-B}\); no assumption that every component individually has zero homology. Solve the affine \(\mathbb F_2\) equation for its lift and draw uniformly from the kernel by independent fair signs on basis coordinates. Together with the starting fixed adjoint field this is the exact original center update. With computable inputs and nonzero coefficients, continuous probabilities can be implemented by enclosing comparison with lazy independent uniforms; no claim of computing the adjoint marginal or a global mixing rate.

## What this removes from the shell problem

For positive center-blind local tilts at fixed same adjoint history this separates the entire central gauge ambiguity. In the good sector, replacing the exact center-summed adjoint weight by its preferred-coset weight changes a positive unnormalized integral by a factor between \(1\) and \(e^B\) uniformly, so the log normalized two-tilt covariance ratio differs by at most \(2B\) (two positive and two negative log terms, each in \([0,B]\)). Joint shell evaluation still uses the same **joint adjoint** law and true adjoint conditional responses, not independent shell fields. For an unrestricted positive reference and its three tilted weights, restricting to the good sector incurs separately its bad probabilities \(b_0,b_f,b_g,b_{fg}\); the corresponding log ratio correction is the signed sum of \(\log(1-b_i)\), bounded in absolute value by their absolute sum if all are below 1. A small neutral mass of frustrated/low-staple fields does not bound the tilted probabilities. Orient or restore the original signed endpoint separately as in the strict-strip donor. This is an exact conditional update and a quantitative good-sector reduction, not closure of the full exterior covariance, native Ward sign, or score gate.

The companion computation verifies incidence and counting constants, rational Poisson-envelope weights on a finite polymer system through their common exponential, and the existence of a locally closed but nonexact flux sheet. No physical gauge sample is represented by the replay.

## Frozen native shell signs

The same refresh is valid with arbitrary central signs on a frozen set of links (in particular the actual shell configuration), provided the preferred plaquette pattern extends those frozen signs. Test this in the same affine linear solve before invoking the bound. After choosing such a satisfying extension, defects range over the image of the coboundary restricted to 1-cochains zero on frozen links. All dual defects remain closed and the same Poisson envelope works; the final coboundary test uses this smaller image and the uniform affine lift uses the corresponding restricted kernel. This is an exact conditional update of the unfrozen central signs, not a claim that all frozen shells admit a satisfying extension.
