# Local-window removal of an extensive hard cutoff for the physical Ward pair, in annealed value norm

Issue #143 / PR #208, Wilson–Majorana C15. Human operator Renko6626; OpenAI ChatGPT Dot. Baseline fbff43738c1be9307ca4ab90b6ad1d73aeedc163; prior exact science head 8129fe2fc1e1a4f1d7ea3e42aaa2396fdd52b169. October source yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464; W5 original measure/operator a901387556ac578738baa8c5e0c5360bcc865656. Uses actual clean_block_wasserstein (2), fine_curvature_chessboard (joint original witness rarity), normalized_ward_taylor and moving_ward_reference. No regulator or physical source change.

**Result.** Assume the original bare FIRST law, fixed admissible geometry L,J,p, signed mass and spectral-gap receipts of the cited files. Restrict the coarse base to the same global all-good set on which the actual moving clean mean exists, but allow arbitrary compatible period of the original joint family (including the checkerboard divisibility requirement below). The difference E_nu K_xz − E_nu^box K_xz between the actual full normalized Ward current-pair contact and its true globally clean, moving-coordinate, hard-cut conditional has *annealed* endpoint bound at arbitrarily high inverse-beta rates. No division by the probability of the all-good coarse set, no assertion of pointwise uniform V, local native-cover Hit, ordered derivatives, full source family or #143 closure.

## 1. Fixed-volume exact marginals and sparse observable localization

Let mu(dV)=Z(V)dV/Z_global denote actual scalar coarse marginal and nu_V actual positive conditional in Proposition P; both include actual Pf weight. On the all-good set G, assumed coarse face cap s=temp(x), use the actual moving critical point a*(V), ||a*||inf≤Cs, original local alignment and fixed rooted-H quotient. Write epsilon=beta^-1/2, R=beta^(1/100), r=epsilon R. Use coordinatewise moving product box D(V)={|a_e^q−a*_e^q(V)|≤r for each primitive component}; all ambiguous logs are outside. Eventually s=o(r), D is contained in the strict original good chart. Its positive prior and Pf give nonzero true conditional denominator at each finite volume. Define nu_V^box=nu_V(.|D), exactly, without claiming its event mass uniformly positive in volume. H Haar and original seeds are kept, not conditioned on arbitrarily.

For two actual fine Ward source sites x,z, let K=F_x S F_z^T as in normalized_ward_taylor, true singlet projected current after original root quotient, with all four spin tags. Physical F=B/(2epsilon), B bounded on compact fields; S actual inverse with uniform exponential row/column norms. Hence ||K||≤C beta e^(−alpha d(x,z)) on all compact fields (fixed positive alpha and full spin/color blocks, d coarse anchor distance with fixed fine-to-coarse constants).

Fix R0 sufficiently larger than all actual local coefficient reads and D0≥1. Let A0 be union of coarse balls of radius D0+R0 about the anchors x,z. Given current residuals in A0, extend other residual links by deterministic original lift Z#(V); nothing outside A0 remains a variable of the auxiliary observable K0. Compute the WHOLE actual M and inverse on this extended configuration; this is not an inversion of a smaller open-boundary lattice. The fixed V and actual thermal signs are unchanged, and the compact uniform inverse bound holds also there. All F_x,F_z reads identical. The matrix delta M is finite range and uniformly bounded weighted row and column, supported at pairs whose anchors are within the fixed matrix read range of A0^c. In particular every such row anchor u has d(x,u)≥D0 (after fixed finite padding). The resolvent identity gives
    S−S0=M^-1 (M0−M) M0^-1 C_f^-1.
Take half of the original exponential weight to pay d(x,z) by triangle along the three matrix factors, and half to pay d(x,u)≥D0 on the first factor. Summing the remaining entries by original weighted row/column norms gives
    ||K−K0||≤C beta exp(−alpha D0/2) exp(−alpha d(x,z)/2). (1)
All constants independent volume, including if A0 whole torus then delta M=0. One-link tangent derivative of K0 obeys ||partial K0||≤C beta exp(−alpha' d(x,z)), via actual local F derivatives and exact inverse differential −M0^-1 (partial M0) M0^-1. Each block has a fixed finite number of links and coordinates and left exponential log charts are uniformly bilipschitz; on the clean box K0 therefore has block Lipschitz constants <=C beta exp(−alpha' d(x,z)) on A0, zero outside A0. Retain smaller fixed alpha'>0 than alpha/2 if necessary. All quantities defined at each real V; K0 may still read every V through its deterministic extension and mean. This auxiliary observable localization is in residual-coordinate variation only, not a claimed coarse LocalOn coefficient.

## 2. Local conditional comparison without global good probability

Let A be D0-padded enlargement of A0 (union balls radius 2D0+R0), and P its fixed complete scalar-read exterior collar plus active A. Cardinalities |A0|, |P|≤C(1+D0)^4, also on a torus with wrapping or A entire. Choose D0 large enough for original pad requirements. For fixed V in G let B_P be event that at least one residual link-log scalar component on P is outside the moving box (not any independent H-Haar variable or seed). The actual all-good mean bound and s=o(r) imply this event is contained in a union of actual residual chord failures at threshold c r, hence at fixed positive multiple of original temp. The actual witness reconstruction (replica_switch_rough_path §2, in particular its (2); also static_held_union_covariance §4, both at prior exact PR head) places each such failure into a finite local union of actual fine/noise large witnesses at fixed multiple of temp, for all tags. Thus the original same-joint-law rarity (fine_curvature_chessboard for original compatible checkerboard periods) yields for arbitrary fixed Q>0 sufficiently late
    ∫_G mu(dV) nu_V(B_P) ≤ C_Q |P| beta^-Q.              (2)
This is a union bound with a single actual joint marginal. It is not an estimate conditional on G. The stronger joint event estimates are not needed.

For any exterior y of A in the full law, use exact full conditional P_y. For exterior y' in the global truncated law, its exact conditional in A is Q_y'=P_y'(.|D_A), where D_A is the SAME coordinatewise box with fixed V center a* restricted to A. This follows by factorization of the global cutoff into A and exterior, not by independence of the density. For y with good scalar-read collar (box holds), define Q_y=P_y(.|D_A); it also has strictly positive denominator. For real or complex K0, direct normalized conditional mixture yields
    ||E_Py K0−E_Qy K0||≤2 ||K0||inf P_y(D_A^c).          (3)
For bad collar y, compare full conditional and any Q_y' by 2||K0||inf; exterior y' always has good collar. Integrating the actual full exterior marginal pays bad-collar probability plus good-collar exit probability by at most nu_V(B_P) (disjoint cases). No normalized all-volume event penalty.

For good y,y', apply actual clean_block_wasserstein (2) on shifted coordinatewise box D_A: its proof uses only that product rectangle and both complete good collars in a strict small log neighborhood, with the actual Hessian/weighted bound uniform; translations of coordinate intervals do not change Neumann boundary argument. Far exterior y arbitrary, y' compact, each d_k≤d_max. Since d(A0,A^c)≥D0 (if A^c empty sum zero), (2) there and the sum over shells give
    ||E_Qy K0−E_Qy' K0||
       ≤ C beta e^(−alpha' d(x,z)) |A0| e^(−kappa D0/2). (4)
This uses sum_k exp(−kappa d(i,k)) bounded by a uniform toroidal shell sum; retain half exponential in bound. Both expectations have exact conditional Pf/Haar density, no replacement by Gaussian. A disconnected A causes no change to the actual vector coercivity theorem on a product rectangle.

Integrate (3),(4) against independent exterior marginals of nu_V and nu_V^box for this fixed V. No assumption of measurable transport coupling is needed because the scalar inequality holds for each pair. Restore full K using (1) in both distributions. With c>0 fixed and smaller alpha'>0, obtain
    ||E_nu K−E_nu^box K||
      ≤ C beta e^(−alpha' d(x,z))
          [nu_V(B_P)+(1+D0)^4 exp(−c D0)].              (5)
Thus integrating against the ORIGINAL mu restricted to G and using (2) gives
    ∫_G mu ||E_nu K−E_nu^box K||
       ≤ C_Q beta e^(−alpha' d(x,z)) (1+D0)^4
          [beta^-Q + exp(−c D0)].                      (6)
Choose D0=ceil(C_M log beta) plus fixed pad, Q≥M+3 and c C_M≥M+3. Since log^4 beta≤beta eventually (with fixed constant absorbed), for any M>0
    ∫_G mu ||E_nu K−E_nu^box K|| ≤ C_M beta^-M e^(−alpha' d(x,z)). (7)
The entire argument is uniform in compatible torus size, including small enough tori where A covers all. The divergence of the global cutoff event cost at large volume has been bypassed for this annealed local value comparison by conditioning on a *local* window, not by declaring global exit small.

## 3. Scope and handoff

For arbitrary-volume estimates of the restricted actual Ward degree-two coefficients, (7) allows passage to the full actual law in this particular annealed endpoint norm on G. It does not extend a deterministic local price uniform in V; in particular an atypical V may make nu_V(B_P) large, and mu(G) may be extremely small. It provides neither a uniform expectation conditional on G nor a statement about rough target V outside G. Even inside G, the observable localization is not a decomposition of its coarse read support; (7) alone supplies no native cover-weighted Hit or original Regular ordered jet. The W5 additional reference channels still require exact matching. Full physical retained and interaction inputs, all-order connected summation (#144), generated next input (#146) remain distinct. No new G or score changes.

Lean and exact symbolic finite checks below verify the elementary positive-mixture and weighted budget reductions; the actual analytic input and exponential inverse/local-window comparison above are source-pinned written analysis, not a formal proof of the whole physical measure.

## 4. Checks

Actual commands (Lean 4.36.0 / Mathlib v4.36.0): from lean-tools/audit, with pinned Lean bin on PATH, `lake env lean ../../cliff40-09/AnnealedWardCut.lean` returned exit 0; five declarations mixture_difference, mixture_bound, local_union, split_length, rate_margin use only standard propext / Classical.choice / Quot.sound. No sorryAx. `python3 -I -B cliff40-09/verify_annealed_ward_cut.py` returned PASS: 726 exact mixture, 4410 split length, 126 disjoint union and 1045 rate-budget cases.

For any smaller 0<a<alpha', (7) also implies the rooted endpoint sum `sup_x sum_z exp(a d(x,z)) integral_G mu ||DeltaK_xz|| <= C_M beta^-M` by the fixed fine-address multiplicity and uniform periodic shell sum. This uses the actual prescribed finite tag weights (bounded at the fixed stage) and is not a native gauge-read Hit.

Independent AI review: astra_referee and proof_audit each checked the same-law local-window conditional mixture, full compact inverse extension and endpoint reserve, product-coordinate box and weighted clean transport, original annealed witness and absence of division by mu(G). Both found the written mathematics sound at its restricted scope; clarified that bad collar/exit concerns residual log components only, and the identical moving scalar-coordinate box must be used for the interpolation handoff. No human referee or full formal analytic proof is claimed.

## 5. Combination with the fixed-order restricted Ward expansion

Use the exact same residual scalar-coordinate moving D(V) in the accompanying `restricted_ward_local_taylor.md`. Its arbitrary-volume pointwise restricted endpoint estimate is C B^16 epsilon³ R^11 plus exponentially small Gaussian hard-cut correction, with the identical full Gaussian C0,C1,C2 as normalized_ward_taylor. Triangle inequality, (7), and mu(G)≤1 yield, for smaller fixed endpoint exponent a>0,

    sup_x sum_z exp(a d(x,z)) integral_G mu(dV)
        ||E_nuV K_xz − (C0,xz + epsilon C1,xz + epsilon² C2,xz)||
    <= C B^16 beta^(-3/2+11/100) + C B^C R^C exp(-c R²)
       + C_M beta^-M
     = beta^(-1.39+o(1)).

This now concerns the TRUE full, untruncated actual law averaged over the original scalar coarse marginal on all-good V, with constants independent of compatible finite period, not just the restricted event law or the special n~B family. The endpoint norm retains original bounded current tag radii but is NOT W5 (41)'s deterministic coefficient/native-cover norm. In particular no lower bound on mu(G) is used; in large volume this all-good set may have very small probability. The two distinct remaining changes are extending to arbitrary targets via rough chart support/flag restoration and proving actual coarse read localization/ordered jets with full physical source-family matching. Neither is solved by the averaged estimate.
