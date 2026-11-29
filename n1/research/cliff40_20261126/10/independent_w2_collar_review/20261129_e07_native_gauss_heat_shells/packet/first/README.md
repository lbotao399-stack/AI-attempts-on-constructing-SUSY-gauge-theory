# E07: native Gauss-constrained cutoff tail before coarse averaging

Exact source pins (files identified by content digest):
- `e07_AP_G1_augmented_positive_trace/README.md` SHA256 `71c7dffa4c8326929006319b903813582b1b62ee883ddf5e23c7b50cbf44326d`: original AP N6 beta8 m0 native trace Z=Tr(HK)=Tr X^6 with H=RR† and all physical Fock updates kept.
- `e07_AP_G1_true_singlet_band/README.md` SHA256 `b7c314b2a2a3b413b69e2be1b70fffd38acbda85f287b88b397fed101bad0d55`: true six Fock modes per spatial site, two spin copies of SU(2) adjoint, and independent local Gauss restriction.
- `e07_AP_G1_full_Gauss_static_and_graph/README.md` SHA256 `1a3216a5227def765b43f16810d75dcc4bdfee2c5667a1ebbd6fdf5ab47510cf`: actual product normalized Wilson heat; q_n=I_(n+1)(β)/I_1(β), n=2j, q_0=1.

At each of the 216 spatial sites, the exterior powers of one spin copy of the real adjoint carry spin 0 (occupation 0 or 3) or spin 1 (occupation 1 or 2). Their two-copy Fock tensor product therefore has only spin ≤2, integer highest-weight cap 4. This is a bound on all local Fock states, not only the zero-angular singlet subspace.

Fix a physical joint link-label sector n=(n_e), and edge e joining x and y. Every link endpoint contributes its representation or its dual, the same highest spin for SU(2). An invariant at x must couple the irrep n_e to the other five incident irreps and the local Fock representation. Highest weights of their tensor product add to at most 4+Σ_{f∈star(x)\e} n_f. Thus Σ_{f∈star(x)\e}n_f ≥ n_e−4 and similarly at y. The two sets of five other links are disjoint on the actual side-six periodic spatial graph. Multiple-valued projections, orientation, antiparticle or Fock multiplicity do not change this necessary inequality.

Let P_L retain n_e≤L everywhere, and let B_5(M)=max_{a_i≥0,Σa_i=M} ∏_{i=1}^5 q_{a_i}. On each physical omitted sector some n_e≥L+1, both other stars sum to ≥M=(L+1−4)_+, and the product of their heat factors is ≤B_5(M)^2 because q_n is decreasing. The outer heat on the omitted physical subspace is therefore bounded by
  Q_Gauss(L)=q_{L+1} B_5((L+1−4)_+)².
One can obtain an analytic weakened version with a convex exemption exponent, but the finite β8 replay makes **no** log-concavity assumption on the exact q harmonic sequence; dynamic programming maximizes the product over integer compositions, using outward one-link q intervals. The β8 result is strictly less than q_{L+1} for L+1>4. It is volume-safe in the sense of independent constants for this local degree-six graph, not thermodynamic control of normalized heat expectation.

For the true Z=Tr(HK), positivity and commuting joint irrep projectors give 0≤Z−Z_L≤Q_Gauss(L) Tr[(I−P_L)H], with no extra factor of 648 and no substitution of H or its normalization. Other physical positive insertions can get their own analogous tail bound provided they preserve Gauss and the same denominator is kept. For certified U≥Tr[(I−P_L)H], z≤Z_L, target omission ε is met if Q_Gauss(L) U≤ε z/(1−ε). The replay's assumed U/z values are illustrative, not measured native normalized traces. The constraint does not prove fixed-output signed positivity or original G2, and fixed L will still not be a uniform cold criterion, since finitely many q_n→1 as β→∞. Necessity may be strengthened by true intertwiner/parity constraints; none is assumed.

Replay: `python3 -I -B verify.py`, stdlib directed rational Bessel coefficients (45 positive series terms plus a geometric remainder) and exact dynamic program.

