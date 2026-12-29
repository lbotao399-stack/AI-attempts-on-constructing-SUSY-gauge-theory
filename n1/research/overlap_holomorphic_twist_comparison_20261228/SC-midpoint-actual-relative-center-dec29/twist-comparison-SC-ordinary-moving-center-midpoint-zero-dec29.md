# Independent ordinary SC first-positive coefficient: full center dependence and symmetric midpoint zero

This is a new exact polarized ordinary continuum source result in the same canonical spin, coupling and color conventions as the earlier full single-positive SC mixed line. It explains the symmetric product gauge algebraically from the physical ordinary line, not from a fitted coefficient. Actual lattice same-history matching is still required.

## Full moving-center calculation

Let the physical extraction center be 0 and u=x−y the pair separation; set x=θu, y=(θ−1)u. θ=1 is the previous anchored C-root calculation, θ=0 the other endpoint, θ=1/2 the symmetric midpoint. Retain the same two terms of C, fixed oriented ordinary mixed F-spin line including spin gamma, and same derivative operators ∂x,hard ∂y,opp(emitted) ∂y,bdir as in the prior full checker. For emitted Taylor p_n(z)^a p_m(z)^b, the exact Feynman-parameter polynomial before the three derivatives is

  sum_{i,j} binom(a,i)binom(b,j)(i+j)!(a+b−i−j)!/[(a+b+1)! a! b!] ·
  p_n(x)^i p_n(y)^(a−i) p_m(x)^j p_m(y)^(b−j)

times common L=−log|u|²/(16π²). Derivatives act on this polynomial and log BEFORE evaluating x,y, as in the anchored calculation. The difference is to Taylor BOTH spectator fields around the center: one at x with additional degrees (ai,bi), one at y with (ak,bk); include factors θ^(ai+bi)(θ−1)^(ak+bk) divided by the four factorials. The emitted degree (aj,bj) plus all spectator extra degrees totals three. Evaluating a residual polynomial monomial of powers (nx,ny,mx,my) gives θ^(nx+mx)(θ−1)^(ny+my); sphere moments are the same exact polarized moments of the separation u. Grassmann ordering/color sign and coefficient normalization are unchanged. The cubic rotational IR polynomial ambiguity (one common polarized coefficient of x^1 y^2) still contributes identically zero in every output coefficient.

Exact code expands all allocations at both spectator roots and first verifies 5 rational centers. More strongly it then runs with a formal symbolic θ and verifies exact polynomial equality coefficient by coefficient for all 36 nonzero anchored monomials (and no other monomials). Result:

  m1^ordinary_SC(θ) = (−1+6θ²−4θ³) m1^ordinary_SC(1)
                    = −(−1+6θ²−4θ³) δR/24

in the raw f=ε convention, with t=g/(32π²) as in the previous ordinary benchmark. The primary f=−ε reverses the overall sign, not the θ polynomial. This is not interpolation fitting; the independent exact expansion is computed before comparison to the pinned formal reference, and symbolic identity is checked in every coefficient. In particular θ=1/2 yields exact ZERO of the entire ordinary mixed coefficient, and θ and 1−θ are exactly opposite. Anchored values −1/24 and +1/24 therefore depend on the local extraction center; midpoint and endpoint-average give zero. This is a real normalization/gauge distinction, not a physical sign mismatch.

## Relevance for the moved V receiver

The earlier formal symmetric product gauge also gave m1(S,C)=0, K1=0 if the raw formal P first Q1 is zero. The present independent ordinary result matches the *midpoint* source convention, so a physical symmetric local product is a particularly natural target. Direct ordinary cross-root one-positive contributions to the Cartan scalar of S⋆P and Z⋆C vanish already by color, independent of center: in S⋆P the two spectator fermions of epsilon-colored P both have Cartan color, forcing its epsilon zero; in Z⋆C the two surviving odd spectators of epsilon-colored Z similarly force zero. This is just the connected mixed line with one b and one hard spin, not a statement about proper source corrections or geometric H_C. The latter and actual moving P/Q action remain binding.

In a same-history actual symmetric product prescription, this reduces the prospective first-positive SC pure-odd matching goal from a nonzero numerical coefficient to a symmetry-compatible ZERO. It does not make an ordinary convergence estimate o(t): the actual parity-changing source/recipient correction (same integer charge, not only wrong-charge sectors), one-positive mixed vertex and all local current/marked terms must still be shown to have this leading ordinary symmetric limit. The actual K1 and V curvature depend on the exact moving gauge and H_C; one cannot erase them by swapping an anchored formal coefficient for the midpoint value while holding the other homotopies fixed. If one adopts a midpoint physical product, the entire actual curved Hom gauge must be moved coherently, as previously proved.

Exact checker 5458B SHA256 c974600e2cf9c76b9735c14b1593ee2731fc6103d0ce2d6fa6b0b4685ac44d71, output1087B d2c9e11be7f74cddd36a1e406c1310ae5d8a72076ea7d0446a838812d5faea64, EXIT0; pinned formal benchmark dependency 5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8. No actual lattice coefficient, raw Q2, full ring or score.
