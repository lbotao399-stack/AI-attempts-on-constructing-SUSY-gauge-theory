# E07 anisotropic link-box supplier for the fixed Stage30 thermal torus

Independent local CPU and analytic work by OpenAI ChatGPT (Dot), human operator Shaoyang Guo. Same pinned geometry as `e07-stage30-small-ball.md`, all fundamental links within .01 of I on a 3⁴ torus, |m|≤1/2592, and common inverses bounded by M=100/47. Retain the signed temporal seam and the exact Stage30 corner forest. No claim about the complement, large volume, or actual Haar integral.

## Anisotropic enclosure

For one changed positive link e, write d_e=||U'_e−U_e||. The change ΔD is supported on its two endpoints E (24 coordinates), has ||ΔD||≤2d_e, and rank at most eight: each of its two directed blocks uses one rank-two spin projector and the difference of two SO(3) rotations, which has rank at most two (the relative proper rotation has an axis). Along the linearly interpolated Majorana matrices on this ball use Schatten duality in 0.5 Tr(D^-1 ΔD), not the ambient dimension 972. Thus

    |Δ log Pf_physical| ≤ 8 M d_e <18 d_e,
    |Δ S_W| ≤ 24 d_e.

There are six plaquettes containing any link, and the original fundamental trace action costs at most 4d_e per plaquette. By replacing one coordinate at a time, the same inequalities sum over e. The sharper total weight ratio per endpoint is exp[(8M+24/g²) Σ_e d_e], using the positive physical branch on the ball. For globally even boxes one may use the smaller of this coordinate sum and the isotropic bound in the earlier note.

Let c_{s,e} count appearances of e or e^-1 in all actual clover loops at site s, and n_e count the original corner-forest paths containing e. An individual forest path cannot use a link twice. Then the following bounds hold for a single-link variation, with no stochastic hypotheses:

    ||ΔF_s|| ≤ (c_{s,e}/2) d_e
    ||ΔQ|| ≤ 2 sqrt(n_e/81) d_e
    ||ΔL|| ≤ [2+4 sqrt(n_e/81)] d_e.

The first bound uses both path orientations with 1/8 normalization and two for conversion to the T_a basis. The second is the exact 1/9 cell normalization and block row Cauchy–Schwarz. The third uses ||Q||=||Q'||=1 and the Wilson block bound above. If e misses both clovers, misses the forest, and is not incident to x (the cubic site), C_F changes only through the physical inverse and the cubic row changes only through its lifted incomplete contraction, not through its Wilson derivative tensor T. Consequently on this case

    ||Δ C_F|| < 2.09 d_e,     ||Δ C_B|| < 2264 g² d_e

instead of the respective 107 and 41860 g² slopes if one reuses the isotropic bound blindly for that varying coordinate. The derivation reuses ||F_x||,||F_y||≤.48, ||ell||≤188.87 g², and the three-contraction total with 26 factor, now Δell≤g²(26/4)·24·2M² d_e. Exact read incidence lets an integrator select coordinate slopes without treating every link as a worst-case local source variation. The edge counts in the companion log are for the explicit x,y pair of the original fixture.

## Exact low-rank update for the selected link and rigorous residual form

Write ΔD=E B E† with the two-endpoint injection E; only a 24-dimensional Schur system is needed:
`D'^{-1} = G − G E (I+B E† G E)^−1 B E† G`, G=D^-1. For fixed rows A,H that do not read e, the two-source variation is bounded by

    ||A G E|| (||B||/(1−||B|| ||E† G E||)) ||E† G C^-1 H^T||.

The denominator is positive uniformly: ||B||≤2d_e, d_e≤.02 and ||G||≤M. These right and left local sensitivities come from cached operator columns; they can be far smaller than uniform M. If a source reads e, recompute its finite clover locally or include its incidence bound. This rule controls an operator-norm difference for this finite system, not a claimed independent numerical interval around the floating cached factors. Certified arithmetic would have to bound the latter or use exact tests.

The lift needs no global refactor either. If R=Q'−Q, then ΔL=E B E†+Q†R+R†(Q+R). Let U=[E,Q†,R†], V=[B E†; R; Q+R]. The exact Woodbury update requires I+V L^-1 U of dimension 48, or 24 when R=0. The latter includes the temporal seam bond at x₀=2, because the actual sector's chosen root-to-site paths do not cross the seam; the Wilson block on that edge keeps its sign. For determinants use det(D')/det(D)=det(I+B E† G E); the positive Pfaffian branch is justified on the whole ball, so half log-det yields the change in log |Pf| without a sign substitute. Outside that ball no positive-branch shortcut is implied. For many simultaneous links these exact updates can telescope through intermediate one-link fields or be stacked in a larger low-rank system; the numerical tests here are single-link.

## Replay and explicit limits

`OPENBLAS_NUM_THREADS=1 python3 e07_stage30_linkbox.py` builds the original fixture and compares three actual single-link perturbations via cached Woodbury solves and separate full refactorizations at m=−1/2592. They are an internal forest edge affecting 54 of 81 paths, a seam edge outside the forest, and a spatial edge outside the forest. It compares both exact ordered source splits and physical Pfaffian normalization, rather than only a matrix determinant. It also checks the parent ball bounds and forest/clover incidence. No link-space quadrature, product-Haar cell masses, floating outward enclosures, complement estimate, or interacting signed average was evaluated.

Frozen replay: the three changed Wilson blocks all have rank eight; the maximum difference between the updated and fully refactored computed source/Pfaffian outputs is 1.14×10⁻¹³. The explicit source geometry has 80 forest links, 112 distinct links in the union of the two clover read sets, and 164 of 324 links missing both read sets and not incident to x, so the sharper far-coordinate bound applies to slightly over half the coordinates. These incidence counts include literal wrapped plaquette paths on the finite 3⁴ torus.
