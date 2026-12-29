# Explicit odd N10 scalar source and full formal completion; simpler actual separated product representative (Dec29)

This gives the concrete source of the newly permitted nonperturbative N10,r5→N6,r2 arrow. It establishes an exact nonzero formal cocycle and a simple actual associated moving source construction. It does not evaluate the actual lower-filtration extension. Original N10 scalar rank source and pinned LLC shifted one-loop formula, as implemented in the independently replayed exact N6 checker.

## Compact ordinary relative jet expression

Write x=c1,y=c2,u=c11,z=c12,v=c22, ordinary differentiated b_i. Let Pi_0 project to dotted scalar; on these weight-zero terms with total derivative number8, the exact polynomial prod_{s=1..4}(1-FE/[s(s+1)]) does it. Ordered color dots have Grassmann signs; no permutation of odd factors is implicit. The following four projected product terms define
 X0 = Pi_0[
   (2/3)(y·b_2)(y·x)(y·c111)
   +4(x·b_22)(y·x)(x·z)
   +(v·b)(y·x)(z·u)
   +3(y·b_2)(y·x)(z·u)
 ].
The checker expands this into 231 exact color/Grassmann monomials. It is δ-closed, spin scalar, h1,r5,N10, and restriction to a unit commuting color line is exactly b_H x_H y_H u_H z_H v_H in that declared order. The alternating sign from lexicographic odd storage is retained. Every relative δ-boundary vanishes on the Cartan line, so X0 is nonboundary; the earlier exact exhaustive N10 rank proves it spans the unique Hδ at h1,r5. This is an explicit nonzero Cartan-visible formal class, not a fortuitous Cartan-invisible class.

## Exact entire perturbative correction

Let q1mix denote the original LLC shifted Q1 mixed b,c kernel in g_can²/(32π²) units (the pinned N6 helper), ordinary dot convention and exact simplex moments. There is exactly one b slot in X0, so the mixed kernel is all of Q1 and no n>=2 positive Q_n can act on X0. The checker obtains a 741-monomial q1mix(X0), δ-closed, and solves δ X1=q1mix(X0) in the exact pure-odd N10,r5 scalar space (h0,j10). Its dimension is 22, δ rank13. The deterministic exact Gaussian pivot solve gives X1 with 981 monomials, specified without any fitting as a combination of the original ordered invariant basis returned by invbasis(0,5,10) of the pinned N6 checker, zero-based indices:
 0:-53/1080, 1:161/540, 2:2/15, 3:19/120, 4:-34/45,
 5:-5/9, 6:427/3240, 7:251/1080, 8:-41/27, 9:1/2,
 10:-1081/3240, 11:-2009/3240, 12:19/180.
The checker verifies δ X1=q1mix(X0), q1mix(X1)=0 (no b), and exact δ-boundary augmentation rank. Hence in the LLC Q0=-g_can δ convention the full explicit perturbative cocycle is
  X = X0 + hbar (g_can/(32π²)) X1 .
No higher terms exist by antifield-count termination. The previous N10 rank already established this is the surviving odd class and no spectral higher differential can map to/from its r grade; this computation now supplies its explicit all-order representative rather than relying on dimensions alone.

## Much simpler equivalent relative product source for actual physical extraction

Define
  X0'=(1/2) Pi_0[(p1 J1) S (p2² S)] .
It is the same relative class: exact checker verifies δ closure, opposite spin scalar, identical Cartan restriction, and X0-X0' in the full δ boundary span (rank16 unchanged on adding the difference to δ of the complete h1,r4,N10 scalar domain). The physical moving source can therefore be made from the original exact low J1,S normalized fields and their actual commuting translations, with the fixed product of three separated smooth profiles and coherent scalar projection. This is much simpler than raw high dot insertion X0 with covariant derivative stencils. The actual associated diagonal T10 on this declared moving X_l' has its normalized leading variation
  T10,l X_l'/alpha_l → (1/2) Pi_0[(p1² S) S (p2² S)]
by original exact low charge columns and separated coefficient Ward. Its free δ class vanishes since the pure-odd scalar h0,r6,N10 H_delta is zero. More importantly, both actual adjacent N10 physical ranks equal classical ranks in this r5 chamber, so the same original finite matrix inverse projects this moving source to an exact associated cycle converging to X0'. Thus this is a concrete same-selected-physical source construction for the kappa_l extension assay, not a numerically fitted raw NP operator.

One cannot compute the lower BS component just from the displayed leading product action: the outgoing product coefficient, exact diagonal correction and true strict-lowering field/Gram section all enter the lower-filtration extension. The original separated error negligible for g powers is not small enough for a dimension-six term. The supplied formal X cocycle is a different declared fixed representative than the moving associated physical X_l'; equivalence on H_delta is not a first-positive chain-map or full nonperturbative matching. The finite exact extension test in the companion N10→N6 note retains the necessary true lower source. No nonzero NP coefficient or score.

Exact checker check_twist_comparison_N10_odd_source_and_formal_correction_dec29.py 2830B SHA256 b1a2fa6518e6470e9781d00a943f933ff33cc0dc3a8ab1c5ba99be5de70b6343, local EXIT0. Dependency same original N6 checker, exact 8692B SHA d799cd86b42b5d1e0b7e306523af91402a9802e8a21200579e150721e57e695d. All identities above checked over rational numbers, no numerical integration or physical nonperturbative read. Peer pending.
