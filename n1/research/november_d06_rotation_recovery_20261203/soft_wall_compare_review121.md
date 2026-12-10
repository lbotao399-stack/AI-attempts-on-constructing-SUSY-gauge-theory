# R121 independent cross-audit of the two-wall comparison refinement

D06 Issue #300 / PR #303, original Wilson–Majorana, native Dot root auditing the independently originated corollary in soft_review121, not a new source/measure. Input 07dd3c7a5f78a164b0e4d498e0819affc06e94b1, frozen D06 496b64b7c802cf87e13431a8b22630ea45a352a2. Same finite true scalar clock and b|N, 4bW≤π/2, b≫ polyβ, actual selected/centered before average. **PASS for comparison, not smallness.**

Let K_f(h) be R120 strict-gap three-frequency Stieltjes multiplier and K_b(h) the box-coarse multiplier from soft121 (4), same genuine normalized positive two-real transfer spectral measure, after both exact symmetrized clock-contact deletions. In particular all ties absent and common return factor 1−exp(−Nh) is identical. Write s=4sinh²(h/2), s_b=4sinh²(bh/2), x_j=2−2cos(2^jW), y_j=2−2cos(2^j bW), F_b=s_b/(b s).

For 0<h≤1/b, s_b/s and sinh(bh)/sinh(h) are respectively comparable to b² and b by uniform sinh/x bounds on [0,1]. Each y_j/x_j and each ratio of consecutive or endpoint differences is comparable to b² by sine/x bounds and the exact difference x(v)−x(u)=4sin((v+u)/2)sin((v−u)/2); all arguments for the coarse nodes are ≤π/2. Three denominators comparable by b² each, F_b comparable to b. Hence K_b/K_f∈[c,C], since b·b·b⁴/b⁶=1. This holds down to all strict gaps h>0, with no extra floor, and needs no comparison of fictitious static weights.

For h≥1/b, W≤π/(8b) implies x_j≤C s. Using only upper coarse difference factor ≤C b⁴ times the fine differences and lower coarse denominators ≥s_b, write R_h=s_b/s. Then
```
K_b/K_f ≤ C b³ (sinh(bh)/sinh h)/R_h²
         = C b³ coth(bh/2) tanh(h/2)/R_h .
```
The identity follows by double-angle sinh, no approximation. Here coth(bh/2) uniformly bounded. If h≤1, with x=h/2, tanh x≤x and sinh x≤C x, upper bound C(bx)^3/sinh²(bx) is uniformly bounded on bx≥1/2. If h≥1, use sinh(x)/sinh(bx)≤C exp(−(b−1)x) for b≥2, so upper bound C b³ exp(−(b−1)h) is uniformly bounded. This verifies the entire high-gap upper comparison without requiring an equal-time separate F_b moment. The genuine R120 DC bound pays the omitted fine high-gap contribution O(B_m(bW)^4). The exact signed restoration errors in soft121 and the positive strict-gap comparison then give
```
0≤ L_f H ≤ C L_c S_J + C B_m(bW)^4 + sp,
L_c S_J ≤ C L_f H + sp.
```
A possible signed sp means the coarse wall expression is positive up to sp, not declared a new transfer. For the prescribed mesoscopic compatible b~W^-1/2 β^(-1/12−η), the explicit error is o(W²). Thus the two-wall rectangular slab score is enough as a *sufficient and comparable* fine curvature test at this mesoscopic thinning. This does not buy the full fine curvature from only physical-spacing b~κ/W, or prove any wall correlation small. The triangle mark still supplies its exact **unit coefficient** equality, distinct from inequalities here. No source Ward, H3, D10, tuned trajectory, credit or route change.

Root cross-audit checked the above analytic inequalities independently of the original soft reviewer, including the full inverse high-gap ratio and small-gap factor cancellation. Replayed original Soft121.lean and exact author/reviewer finite script; the new shape tests are in verify_soft_review121.py, not a claim of full Lean transfer mechanization.
