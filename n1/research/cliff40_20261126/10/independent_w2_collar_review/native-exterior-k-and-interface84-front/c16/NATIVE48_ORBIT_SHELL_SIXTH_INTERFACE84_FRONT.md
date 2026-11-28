# C16 active83 → 84 exact native obstruction and shared-contact elimination

This is a concrete prepared next release, not a signed 84-odd result. Parent's 83 calculation was not replayed or changed.

## Native geometry and first actual transfer

From the actual 83 roster all seven remaining right-interface odds meet at least two existing free odds. Thus none admits the independent-leaf integration used at 81/82. Among them, q=(1,6,5,3) has particularly useful topology: one real contact is x=(1,7,4,3), **the same x as original q0 hinge (2,7,4,4)**; the other is detached stem z=(1,7,6,3). Its original h6 sites are (1,6,4,3) and (1,6,6,3), with original signs +1 and zero phase; four private sites each have actual h7,+ bundle. Its genuine source-free radial factor is exp(2ku)F7⁴. It is disjoint in changed C1s from the earlier q0 hinge and the 26-odd distal shell. No source mark is introduced or removed.

The actual new two-contact conditional Fourier/Legendre kernel is G_l(x,z)=∫F6_l(x,q)F6_l(q,z)exp(2ku_q)F7(u_q)^4 dq. Positive-Bernstein continuous finite representation and independent 125/131 raw fixed-radii replay retain all 38 directed windows, including physical h6/primitive calibrations. The new q radial degree at most 192 is below both exact rules. At u_x=u_z=3/5 and opposite/same axes the relative rank-one lower w=(G_plus−G_minus)/(G_plus+G_minus) is [0.00093158770900,0.00093158770913]; d_k log rectangle odds [0.00586530674568,0.00586530686127]. Hence arbitrary replacement of both endpoint weights by independent radial factors does not yield exact conditional release. Even a very optimistic value-only generic Kss penalty 5000×110×w is above 512, versus the previous strict sign margin about 9; this only refutes that proof method, not a physical sign.

## Why old endpoint banks don't close the new base

Remove from the retained near x one additional pinned F7. In the detached branch remove the original corresponding pinned F7 at z (retaining the true current q0 det-contact F7 removal at y=(3,7,4,5)). Both hinges link the same external x. After all detached spins and both actual hinges are integrated there is again *one unary field at x*, not an extra live near terminal; covariance guarantees only ell=0,1,2 for its exterior source jet. But the old isolated y bank integrated z and cannot recover its joint moments.

At fixed radial tuple, the correct scalar base contraction, after the internally detached y,z angular marginal D(n_y dot n_z), is sum_l (2l+1) K_old,l G_l D_l. The first two factors correspond to both true hinges with the same x. Both are strictly positive spectral coefficients. The normalized angular marginal D_l/D_0 is nonnegative for the relevant fixed-radial branch: positive dot-power expansions and spherical Wick integrate every internal variable, giving a positive series in n_y dot n_z. It is strictly positive along the native path y→(3,8,5,5)→(3,8,6,5)→(3,7,6,5)→(2,7,6,4)→z, with 3 h6 and 2 primitive bonds. In that path all coefficients remain positive for interior radii. This explains why outer source rank 2 does not cap **internal** l at 2 even in Z itself. Positivity is not inferred from a fitted tensor.

Exact same-radii control u=3/5 on all spins of the actual winding path, leaving every off-cycle angular sector monopolar, gives relative to that all-monopole sector:
- l=1 in [1.5190381814815,1.5190381816887]e-13;
- l=2 in [1.0868023211050,1.0868035179303]e-28;
- l=3 in [1.903587312,1.939900368]e-45.

These are genuine positive mode diagrams using original kernels, not the fully integrated effect, and l=3 is an explicit falsifier for exact internal l≤2. The two true hinge h6 pairs give value tail relative to scalar monopole <=sum_(l>=5)(2l+1)b_l^4 <2.140e-31 (the remaining normalized D_l/D_0<=1). This certifies a cheap finite BASE truncation option, not a source/mixed derivative tail across the uncomputed detached two-contact system.

## Concrete next elimination

1. In detached_theta open y on the actual marked path and c=(3,7,6,5) on the two-primitive short companion arc. Open z through actual two-h6 c→(2,7,6,4)→z, leaving the other native stem leaf (2,7,6,2) integrated into the z weight. Retain the marked original y-path insertions A,Q,T at (3,6,5,5). This demands a two-boundary D_{l,m}^{(a)} block for s orders a=0,1,2, not its old 97 single-boundary array. Both hinge modes meet the *same* x; use Wigner recoupling for the projected exterior ell=0,1,2 and physical k on all three factors. Start with retained l=0–4 base and prove separate bounded higher-mode source/k tail using the positive native envelopes; don't auto-reuse the base bound.
2. Construct a single unary at x with radial polynomial degree at most 48 in finite positive expansion: each of two couplers contributes ≤24, and the radial parity factors are explicitly retained. Build projected near data through degree48−ell after removing both original fixed hinge F7 factors at x. Since these replaced factors each had degree24, overall max radial degree (including the x polynomial) stays within prior 125/131 aperture. Old near 24−ell bank is not sufficient.
3. The source-free original 26-distal normalized physical-k transport remains valid pointwise at x and B3, independent of this new unary. After the genuine cap is closed, use the same directed derivative propagation and verify strict negativity. Until then no 84 score/sign.

Replay:
    python3 make_interface84_front.py
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_interface84_front.cpp -o /tmp/c16-if84-front
    /tmp/c16-if84-front if84-front-125.txt > if84-front125.csv
    /tmp/c16-if84-front if84-front-131.txt > if84-front131.csv
    python3 native48_orbit_shell_sixth_interface84_front_exact.py
