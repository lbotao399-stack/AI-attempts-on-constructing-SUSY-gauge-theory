# E07 G1: replace the native character expansion by four moment types
Same original N6 AP closing cut as the parent collective-pattern gate, with selector Git blob 13f510dbad2822920d01ddd710a3c5169dcf57c1 and receipt 3232912ec753dd51ef0d25eff77bec50351eaad4; neither a conditioned single-holonomy experiment nor a different gauge projection.

Let x_e=2 chi_1(g_e), z_e=3 chi_2(g_e) where g_e is the actual relative group element on a cut edge using the actual holonomy closure; SU(2) fusion gives x_e^2=4+(4/3)z_e. For every plaquette p let X_p be the product of x_e along p (class functions are inversion invariant). For distinct plaquettes p~q sharing one edge c let Y_pq be the x-product on their symmetric difference. Then the actual angular leakage factor is exactly

PB-1 = 1/2*(sum_p X_p)^2
     + sum_p [ product_e_in_p(1+z_e) - 1 - (3/4)*sum_e_in_p z_e
                -128*product_e_in_p(1+z_e/3) ]
     - sum_p~q Y_pq*(3+z_c/3).

Derivation: the spin-1-only selector is the expansion of product(1+z_e) over plaquettes except the constant and triple-counted single edges, since a single edge has four plaquettes. Products of distinct plaquettes expand the quadratic square. Delete the diagonal by subtracting 1/2 * X_p^2. A shared-edge pair contributes Y_pq*(1+z_c) in the native selector, whereas the quadratic expansion initially used Y_pq*x_c^2; their difference is -Y_pq*(3+z_c/3). An edge-disjoint pair passes unchanged. The formula keeps all original signed local contributions.

Define F(t) as the raw normalizer integrating P*exp(t sum X_p), with P the exact same original scalar Pf integration measure and exterior factors as the b numerator. This is a cut-source probe, not a new normalized evaluator. F''(0) supplies the broad quadratic term. Let Q1 be the average raw plaquette bracket moment; Qcop and Qperp are the average raw shared overlaps Y(3+z_c/3) in coplanar and perpendicular classes. Then exactly b=F''(0)/2+648 Q1-1296 Qcop-2592 Qperp. One representative suffices per class only if the actual unmarked common law and insertion preserve the relevant transitive spatial symmetries; otherwise use the class average. No need to enumerate 221292 nontrivial modes in the receiver.

To certify the original two inequalities from a common numerator tape, use a_lo>=10^(-183) d_hi, plus directed upper b <= F''_hi/2+648 Q1_hi-1296 Qcop_lo-2592 Qperp_lo <= a_lo/13824, with actual positive d and any extra sign conditions from the caller. Do not divide each term by a different normalizer. No physical F'' or local moment integral was computed, and this algebra does not close G1.
