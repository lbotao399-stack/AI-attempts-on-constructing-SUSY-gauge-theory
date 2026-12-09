# R104 addendum: sharp six-plaquette local lift certificate, actual exp(−6β) rate

Original Wilson–Majorana Issue #300 / PR #303, base 921f48a9baf19fdf102794e6c7f56e07a4db581c. Native Astra decoder_review104 proposed this geometric strengthening; root independently derived the full-stiffness fixed-cluster moment and integrated it. Requires a distinct review beyond the author/reviewer of the four-face packet. Same strict subpole and fixed radius as local_center_decoder_candidate.md; no separate reference Gibbs law.

## 1. Six faces, not four, always available in that guard

Use the relative link-center cochain z extended arbitrarily to the whole periodic lattice (same as R84 §3). The changed face set b=d z is closed on every cube. Its components under sharing a cube are closed: the marked faces of each cube all lie in one component and their count is even. If the component of the target p has at least six faces, a connected six including p can be found within fixed cube-adjacency distance 5. If a component had at most five, R84's small-component plane-parity argument gives a distinct marked parallel p' in the very same coordinate plane, because such a small closed component misses some parallel coordinate plane. The four distinct 3-cubes adjacent to p each contain another changed face. Their other faces are disjoint and none is p' (their parallel opposite faces have a different transverse coordinate). This gives p,p' and four others, six, a contradiction. Thus there are ALWAYS six actual changed faces in a fixed guard. The six need not share an axis. A single changed stored link has exactly six incident changed faces, so this deterministic cardinality cannot generally be increased.

For any two same-adjoint lifts which differ on the target p, select the resulting six-face set A; the sum of the twelve normalized defects is exactly 12, since each opposite half trace adds to zero. Accordingly, requiring for EACH six-face subset of the guard a defect sum strictly below 6 separates target curvature signs. This is a finite consistency certificate, independent of any law or uniform weak-field condition.

## 2. Full-stiffness arbitrary-orientation fixed-cluster moment

R84 §1's actual arbitrary-orientation fixed cluster moment was stated at a fixed fraction s<1. For the present use we may take s=1 at the cost of a polynomial in β, without supposing any uniform constant as s approaches 1.

For A any fixed finite set of plaquettes in a fixed internal site box, use the same all-AP signed chessboard/dissemination source at PR53 548321c0d44bf166c895ad11d69bf25978425a54 critical_mass_all_ap_reflection.md blob be98d82487246de323997d672db2f502a037ea08 (arbitrary-period dissemination) and native lower signed pressure from full_absolute_curvature_law.md blob 612162750d7539ff8252e99c5d1d1d2e3c617729 together with the final all-AP seam comparison of critical_mass_subpole_signed_chessboard.md blob f2f17d338387bba7ef075c905fcffe116fae9151. The fully disseminated real nonnegative spectator f_A=exp(β Σ_A I_p) is at most exp(β E_W), since copies occupy disjoint internal plaquettes; there are M≥V/(16 C_A) copies with fixed box constant C_A, as in R84 §1. At finite N the reflected norm inequality applies to this bounded observable without a uniform-in-N sup assumption. Its signed normalized expectation in absolute value after dissemination is bounded by exp(CV)/Z_g(β): the Boltzmann Wilson density cancels at worst, the Pfaffian absolute value is ≤exp(CV) by bounded one-body norm, and the native signed Z≥exp(−CV) Z_g(β). Reflection makes the fully disseminated quantity nonnegative. Here Z_g=∫exp(−βE_W) dHaar.

An elementary pressure estimate at full β suffices: restrict all 4V stored quaternion links to balls of radius c/√β about identity. Their normalized product Haar volume is ≥(c' β^−3/2)^(4V). The plaquette products each have chord distance O(β^-1/2) by the group triangle inequality, so E_W≤C V/β on this event, without any gauge chart or seam condition; the Wilson gauge torus is periodic, antiperiodicity is only in fermion hops. Thus

    Z_g(β) ≥ exp[−6 V logβ−CV].

Taking the Mth root in the original chessboard estimate gives

    |ω(exp(β Σ_A I_p))| ≤ C_A' β^{C_A''}.

Finally the R78 TV restoration tests this fixed cluster with sup exp(2β |A|), a fixed power of N on the logarithmic calendar, and therefore gives

    E_μ exp(β Σ_A I_p) ≤ poly_A(β)+sp.                  (10)

This is an actual positive-law moment via the original signed reflection comparison. It is *not* a weak-field or reflection-positivity premise on μ, and no growing cluster or uniform-in-box polynomial exponent is claimed. For all translates of the same fixed-radius guard the constants are uniform. This direct full-cancellation argument neither requires a pure gauge half-stiffness iteration nor assumes its constant stays bounded near stiffness one.

## 3. Local smooth decoder and all fixed jets at the stronger exact rate

Apply (3) of the parent construction with the family T_p now **all unordered six-face subsets** in the same guard, and the smooth cutoff equal one below 6−2/β and zero above 6−1/β. On the actual open good set where ALL these sums are <6−3/β, the identical admissible-lift uniqueness proof, smooth weighted normalization and derivative equality hold. The probability of its complement by (10), Markov and a fixed union bound is ≤poly(β)e^(−6β)+sp. Each decoder is smooth, center blind and local, with polynomial fixed derivative bounds, including the transition region. Thus every estimate (6), (7), (8), (9) of the parent holds with e^-6β instead of e^-4β. In particular the actual full local force and fixed-order adjoint quotient log-jets have their four-face estimates strengthened to six, including the induced Hessian row O(V polyβ e^-6β)+sp.

The complete physical compact H3 scalar force/exterior-current carrier replacement now costs a^-6 poly(β)e^(-6β), tending to zero at fixed P for K<4 and jointly N^-1=36a² for K<8. All original matter, source signs and contracted same-edge quartic are unchanged; the neutral fine adjoint covariance remains.

## 4. Global lift concentration as a useful ancillary check

On the actual event of good decoder conditions at every target p, whose failure is ≤V poly(β)e^-6β+sp, the entire fundamental plaquette lift assignment (sign relative to arbitrary local representatives) is determined by the adjoint links. More intrinsically, conditional on all adjoints, choose two independent histories. If the relative plaquette signs differ somewhere, for some p there are six changed faces in its fixed guard. On the pair the sum of defects on these faces is 12; apply Cauchy–Schwarz to exp[(β/2) Σ_A(I(U)+I(U'))] with honest identical marginals and (10), then union over p and its finite set of six-face witnesses. Mismatch probability ≤ V poly(β)e^-6β+sp. Given adjoints the center-sign plaquette configuration has a finite conditional distribution; if p_max is its maximum atom, 1−p_max ≤1−Σ_atom p_atom² (because Σ p²≤p_max). Thus conditional MAP curvature disagrees with a sample with expected probability ≤V polyβ e^-6β+sp. Equal curvature determines the relative link signs modulo a site center gauge and a global flat center twist, by H^1(T^4;Z2); both leave the complete actual adjoint mass law invariant. For global concentration the bound tends to zero only when K<6 (in particular K=1); joint 6≤K<8 retains the local H3 payment, not global concentration. This shows approximate concentration on one center curvature class on that stricter range, not an assertion of any global smooth gauge, pointwise forcing of all plaquettes positive, or a TV comparison with exp(L_dec). It eliminates no further neutral adjoint modes.

No score/route/G change. Actual physical scalar o(a²) middle band or signed angular cancellation still open; tuned/graded/D10 hierarchy unchanged.
