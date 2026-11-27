# Original finite-ε fixed-field Ward numerator at both native N6 split roots

The gauge field and original #53 Wilson AP stencil, ε=2^-40 and both simple vacuum zeros are from the prior exact split-root certificate, not newly solved. Magnetic B point source0; same native rows c=χ, τ=∂₀T, s=∂₀S and projectors (C,Cγ0). True separated native sink t2; original central odd time t1/t3 phases +/− make it minus the odd-slice row. Each projected original atom takes its direct unnormalized two-leg Pf cofactor value at the root. κ denotes the oriented nonzero factor from Pf[CΓ5(H+sI)]/s, not physical ∂mPf. Roots are of the fixed-field vacuum Pf, not fitted or signed Ward mass zeros.

Export exact 4×4 Gaussian-rational K and exact residual error from the previously paid, pinned four N2 transverse binary64 columns. export_K.py verifies candidate dependencies and forces read-only replay; it does not run lu. Orthogonally project K to Γ5-Hermitian, Kramers-equivariant form, a contraction leaving exact K intact. In chiral basis nominal diagonals a,d scalar and ||B||² from exact quaternionic offdiag. The actual scaled F differs from nominal K−uI by ≤ε_K+8000ε, with ε_K≈1.3266e−13. Use this to bound α,h,||B|| and exact sqrt(h²−||B||²), then u=α_base±sqrtΔ enclosure for each already-certified unique root. Square-root intervals use integer square root and rational bounds. Code computes both no-floating-spectrum branch intervals; output prints bare masses −ε²u.

At lower-u root, d>0 dominates and w_−=d^-1 B† w_+; at upper-u root, a<0 dominates and w_+=−a^-1 B w_−. Each graph map T differs from its rational midpoint nominal T₀ by a verified inverse-denominator bound. Projection distance ||Π_graph(T)−Π_graph(T₀)||≤||T−T₀|| (use each graph's distance to the other). Nominal rank-two projector is W(W†W)^-1W†; quaternionic T₀†T₀ scalar yields an exact rational formula. For full orthonormal kernel vectors, their restriction to P differs in trace weight from Π_graph by ≤2(100ε)²; true Q/source/row contamination uses previous original finite-ε per-mode bound 1.682e−7. All six exact Cartan row matrices are native Clifford/leaf products in the prior same-field cofactor proof, with AP/space factor −1/48. Each final atom is enclosed by rational trace of nominal projector plus operator error and actual finite row bounds.

Denominator D_cf=c1τ2−c2τ1 and numerator B_cf=s2τ1−s1τ2 follow native compact_ward_root/PR75 prescription. Multiply/divide only directed rational boxes. τ2/κ excludes zero. Both κ-normalized cross residues (s2/τ2)τ1−s1 are strictly negative and both B_cf/κ² are strictly negative; D_cf/κ² signs differ, so their fixed-field ratios have opposite signs. For nearby nonzero Pf at each same field, the raw normalizer cancels in homogeneous ratios; therefore these boxes also enclose the *pointwise pole ratio limits* B/D. This neither implies a zero between roots (ratio may be ill-defined at intervening D=0) nor a sign of the determinant formed from signed ensemble channel means. No ensemble, new field, separate low spectrum or GPU/Git.

Reproduce:
    python -B export_K.py --candidate-dir PATH/pinned_near_zero_candidate --native-dir PATH/pinned_original_53_sources > exact_K.replay.json
    python -B -W error check.py --field PATH/field.json --certificate PATH/certificate.json --epsilon PATH/epsilon.json \
      --native-dir PATH/pinned_original_53_sources --exact-K exact_K.json


Replays can use the committed sibling `../witness/` directory. Independent
review verified the exact cached K and the result byte-for-byte, including the
AP t1 and t3 signs and the direction of both graph constraints. Since the
projected D_cf polynomial is continuous and has opposite signs at the two
roots (κ²>0 wherever read), there is at least one D_cf zero between them.
There is no certified B_cf crossing, no proof that B_cf remains nonzero at
any intervening D_cf zero, and no conclusion that a pole actually occurs.
The official Ward object is a determinant of signed ensemble means, not the
mean of these fixed-field products.
