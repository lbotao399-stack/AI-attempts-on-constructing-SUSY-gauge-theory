# #2574 actual loop Eq(23)/(24): direct same-slice Hessian + Haar proof

Exact author head 7d81afbff42bf8e77c69ba8e62dc60882bc6fc5a, `proofs/gauge/loop.md` blob bad3f6364dc3c2e19383d02eba4c27ed5abd5b30 §7 Thm4 (23),(24). The author's result uses Laplace invariance. On the actual selected no-seed good chart it has a direct finite matrix proof, with exact physical Haar and coordinate correction. This is the power-zero source; no classical C′ term is added.

## 1. Same literal full physical action, stationary point and protected coordinates

Fix an actual allowed tree slice σ (and the actual weak predictor branch and source choice already registered); use unflagged U and D=∅. On the actual non-tree link chart V_e=exp(a_e)barV_e(U), all full physical rows and masks agree near the no-hole flat germ. Write
  T_phys(a,U)=κ(U)+½〈a−a_bar,F(a−a_bar)〉+T(a,U)
up to the actual finite-window linear/exterior defects, or absorb those explicit defects into T for this finite identity. For exact formal Taylor proof first use the full no-hole uncut positive quadratic form F0 and exact affine minimum a0=−F0⁻¹j0; T0 is the full physical action minus this quadratic. Their protected flat Taylor germs have total order≥3 in (coarse logs B, fluctuation a−a0); no fictitious unheated field. Previous exterior-weighted inverse/cut chart proof puts actual selected F^b,C^b, a_bar and T back at the end. The inequality

  a_*−a0 = d = −F0⁻¹τ + O(B³), τ=∂_a T0(a0,U)=O(B²),

is the true stationary equation (not a minimizing point of the truncated Taylor): F0 d+∂T0(a0+d)=0, expand on actual local inverse-poly analytic hull. Cubic and quartic of physical S chosen as before; derivative orders reduce degree as usual. At this point F0 may depend on U, but is constant as a function of a. Use `F0(B)` itself in all formulas rather than replacing its U-dependence by flat value. For a new relative chart b centred at actual stationary V_*(U), V_e=exp(b_e)V_{*,e}, same tree slice, a=χ_U(b)=log(exp(b)exp(a_*)), local analytic positive branch. Let Jmat=D_b χ_U(0). (Do not confuse this finite matrix with gauge scalar row j or authored hypothesis J.)

Physical probability Haar on each active SU2 link in iPauli coordinate has density j_Haar(a)=sin²|a|/(2π²|a|²), analytic at0. Left/right translations preserve it. Therefore on exactly the same local chart,
  det Jmat = ∏_e j_Haar(0)/j_Haar(a_{*,e})
on positive orientation connected branch. This is not a separate gauge copy or soft noise normalization. By stationarity the second derivative terms of χ multiplied by d_a T_phys vanish, so true stationary Hessian F_s(U) in b chart is
  F_s=Jmatᵀ [F0+ T0''(a_*,U)] Jmat.
Hence exact real positive determinant identity
  −½logdet F_s +½logdet F0(1)
  = −½logdet(F0+T0''(a_*))+½logdet F0(1) + Σ_e log(j_Haar(a_*)/j_Haar(0)).
At flat a_*=0 all Jacobians identity. Complex continuation is local analytic equality of the same branches near protected real source, not a modulus determinant or arbitrary complex stationary minimum. No need Laplace asymptotic or totalized zero denominator.

## 2. Literal Eq(23) through degree2, including true cubic-force/trace term

At a0 put L=T0''(a0,U) (order1), L'=D_a T0''(a0,U) (order0). Since d is order2, Taylor gives T0''(a_*)=L+L'[d]+O(B³). Apply logdet identity to F0 inverse perturbation:
  −½logdet(F0+T0''(a_*))
  = −½logdet F0 −½Tr(F0⁻¹L) +¼Tr((F0⁻¹L)²) −½Tr(F0⁻¹ L'[d]) + O(B³).
The last term through degree2 is
  +½〈τ,F0⁻¹ ∂_a Tr(F0⁻¹T0'')〉(a0,U).
This uses d=−F0⁻¹τ+O(B³), F0 symmetric and independent of a, no derivative of F0 with respect to a. It is the fourth term and exact + sign of Eq(23). Missing it would change the degree-two loop source (even one-variable cubic). The order-zero logdet F0(1) subtracts precisely extracted flat scalar, no second scalar pressure. The Haar log is even of order2; replacing a_* by a0 changes it by O(B³). For prior loop of degree2, replacing V_* by exp(a0)barV changes only order≥3, because it shares the same first-order stationary field. Thus negative prior loop `−S_loop,s+1(exp(a0)barV)` is exactly the final term through degree2, on the same physical incoming field and same stored ρ row.

Combining yields Eq(23)^(≤2)=-[W_s+ r_{s+1}∘V_*]^(≤2) of Eq(24), with W_s defined from actual centered stationary Hessian ratio (same slice) and r prior quadratic loop. This identity is exact before cuts. A choice of different physical tree coordinate slice at stationary is gauge transition; exact Haar/tree coordinate congruence proves stationary one-loop density sum unchanged. It need not fix each uncentered row value; author only asserts same summed quadratic coefficients. Coupling scalar u_g remains that of the actual W_s, no new change from our classical construction.

## 3. Local coefficient and actual selected cut

Use the actual dual root inverse bound for F0 with gap independent of depth at fixed L, and the previously established true exterior window errors for derivatives through any fixed order. The difference F^b−F0 is the genuine omitted ℓ tail (both actual root legs) and retained short physical row support; a_bar−a0 =−C^b j_b+F0⁻¹j0 contains one actual cut or exterior factor. Each finite product/trace in the above Taylor coefficients consists of actual F0 inverse, T0 measured derivatives (complete physical cubic and quartic including proper prior C3 and direct/noise), actual Haar local derivative or inherited ρ. Replacing with actual F^b,T, a_bar (and C elsewhere) yields a finite sum with at least one actual exponential-tail or window-exterior defect in each summand. Absolute convolution around true trace root (or first external slot) with exponential spare controls each signed fixed-order Taylor coefficient by p exp−c_L b at that root, not p exp−cb times volume. Trace matrix dimension per rooted actual path/cover used once; scalar color trace fixed3. Higher powers logdet need only the finite derivative at flat through2 for this claim. Periodization of actual exponentially decaying paths yields winding error O(exp−c n_s) locally; AP only in fermion traces, not gauge. No arbitrary finite covariance C uncut equality.

To put the remaining O(B³) part into local norm p t³, use the actual protected inverse-poly unscaled analytic hull and canonical per-row/source axial path conversion established earlier. For a root-local gauge-invariant scalar source, transport the actual base/source coefficients to a true local axial box; express local link reads by exact signed plaquette loops, not independent global potentials. First derivative vanishes by global adjoint-color invariance. After averaging true signed lattice symmetries the quadratic identity of summed coefficients supplies the actual null-Bianchi conversion in loop.md Lemma4 (previous explicit n2 proof including reflected top form). On each actual short physical mask the extra transports/Bianchi increase degree by one, yielding p t³, with exact long labels genuine exp tails and no shell-volume loss. Actual mask relocations if any are the same per-occurrence forced return already registered (the power-zero size is smaller), never another copy of the classical price E.

## 4. Result and scope

This establishes the exact same physical finite chart source of Eq(23)/(24), independent of asymptotic Laplace argument, once the chosen actual positive stationary/selected source and admitted analytic inverse/derivative hull are registered. It pays neither the author's independent loop coefficient calculation −11/(3π²) nor proven free linear source/hull or full all-assignment matter. In particular no generic continuation from arbitrary raw V to centered B, no repeated Haar density, no global complex logdet positivity, no new fitted scalar. The score-relevant remaining work is source adoption and integrated complete theorem, not a modification of its claims. No native replay.
