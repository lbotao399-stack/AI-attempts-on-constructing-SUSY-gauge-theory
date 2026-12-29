# Exact Cartan split of the N10 formal marked Massey coefficient: +4−1/4

This is a focused exact reproducible diagnostic of the earlier complete formal 15/4 proof, not a physical coefficient. Pin the exact original primary marked checker check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py SHA256 5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8 and the independently implemented first-homotopy-only route check_twist_comparison_N10_formal_Massey_first_homotopy_reduction_dec29.py SHA256 a699bbad01c420fcb09ead1e21937cab2f3b4f0b7c85f7954040d814598a39eb. The original full basis exact checks δW=0 and W1−(15/4)X0=δV remain essential; Cartan restriction alone is not a proof of nonzero cohomology. This split only isolates which missing actual source coefficient matters.

Use prior orientation W=S⋆U−Z⋆Y−H_assoc, t=g/(32π²) in its primary f=−ε convention, Y0=BS, U0=BZ, exact corrected U=U0+tU1new+t²U2. Let U1new=U1+adj, with adj δ-closed and necessary for the full second-order U equation. X_axis is the prior signed Cartan restriction of X0, not the unsigned coefficient of a lexicographically reordered odd monomial. Exact checker replays the full earlier rational constructions and for each term verifies its entire Cartan restriction is the following multiple of X_axis:

* S U1 before the necessary δ-cycle adjustment: −7/2.
* S adj: +13/4.
* −Z Y1: 0.
* m1(S,U0): 0.
* −m1(Z,Y0): 0.
* −H_assoc contribution from the two h(S,Y0;*) terms, i.e. 2 h1 in prior checker: +4.
* −H_assoc contribution from h(Y0,S²;1), i.e. h2: 0.

Thus corrected S U1new gives exactly −1/4, and W1 Cartan is +4−1/4=15/4. The unadjusted S U1 would yield a different result and incomplete primitive; do not discard the adjustment just because the directly measured free triangle term is dominant or direct m1 Cartan terms vanish.

The separate first-homotopy route provides an exact finer decomposition without requiring a literal m2 evaluation to construct its candidate. There K=K0+tK1 with K0=P, δP=SC, and V=S⋆K−Z⋆C−H(S,S,C) is closed. Its corrected primitive is Vprim; U1h=m1(Z,B)+H1(S,S,B)+2 Vprim0. Exact checker verifies the entire Cartan restriction of S m1(Z,B) and S H1(S,S,B) vanishes, while 2 S Vprim0 gives precisely −1/4 X_axis. Also the two direct marked terms m1(S,K0),m1(Z,C) in V1 have zero Cartan; its Cartan contribution comes only from S K1−H1(S,S,C). The equality of their Cartan restriction with Q1bar Vprim0 is exact, since the corrected second primitive equation holds and δ images vanish on Cartan. This isolates the remaining smaller contribution to the actual normalized corrected U target into the K1 primitive, odd-C associator term and its first-obstruction adjustment.

The known actual free signed triangle geometry and fixed-profile boundary SUM result supply a prospective source for the +4 part with its exact convention. They do not prove actual full local H_assoc convergence, nor the actual corrected U contribution −1/4. The vanishing Cartan components stated here are checked for the primary formal product, not automatically for actual moving physical marked product coefficients. Actual weak bilinear/primitive control and comparison of all corrected terms are still binding. In particular replacing unknown actual U1 by the formal polynomial, or ignoring its solvability/cycle adjustment, is invalid. No actual higher-loop coefficient, NP prefactor, ξ proof or score.
