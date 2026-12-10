# R131 — local center-defect cost gives a physical-precision ungated adjoint channel on actual active strips

Original Wilson–Majorana D06, Issue #300 / evidence PR #303, operator Renko6626, native Dot root mathematics, distinct AI review requested, no Codex. Input 6dff529512e8dc663745c74a5ca84b32e251d65b, unchanged frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Same equal-even all-AP strict inner subpole, beta=4 log N, W>=c/N (for the cumulative physical sufficient criterion use the R127 physical fixed/joint calendars W~a, in particular log(1/W)≫log beta), per-mass centering and original signed normalization (R127 physical comparison plus R130 ungated removal). No score, G, tuned trajectory, D10 or D06 completion.

**Result.** Without imposing any hard gate, the actual propagated four-run mass score may be computed on the two active strips modulo the **raw adjoint links + just three relative winding bits**, with squared loss O(poly(beta) N^-3.8653125) per single thin strip pair. This is a same-ungated-law source compression, with one extra power of N compared with charging the global gate. It pays both cumulative and individual normalized innovations in the actual adjacent reduced channel, without assuming that the reduced raw fields have exact Markov factorization. In particular the full-chain physical low-band sufficient loss criterion from R127 can be attacked on ungated adjoint strips (the three winding bits may still modulate the continuous channel). The actual missing positive lower response has not been proved.

## 1. Actual sources and exact center orbits on a single thin pair — no global gate

Inputs: R78 compressed_gibbs_heatbath.md 69cec95f49d52927e6a12e564e7cd27e2de68d43 (complete finite-read normalized compact action, scalar mass source); R84 center_quotient_covariant_transport.md cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9 §2 (local original one-face hard-tail); R122 soft122.md 724ee64f637347fbb7223d05c8003d87faa4b7e5; R126 soft_center126.md 9c1f42ff94315a723d67aa61c525a71352a70ed0 (gated flat-cochain classification of time slabs); R127 soft127.md 8befc7180a636b7208879086355386cc75bf18de; R130 soft_response130.md 166c4df2f8e82e7e1467b40d68e73bdcf364ef2f (actual B_j,C_j thin source-facing/outer-facing decomposition), soft_gate130.md aae4e7d0b04257f692db6771832032c8b73293f4, independent review 313e15abae8a95c99af033ca1dbb79e9de4120f7.

Use the original ungated strictly positive compact probability mu_r (not the signed measure as a probability). The R130 comparison pays the exact physical V_p([cW,CW])/W <= C e_last + o(W²) with the true ungated conditional e. F is the complete antisymmetric four-run scalar packet, sigma:t->1−N/2−t exchanges the two arms and F∘sigma=−F, all translation invariant mass centering retained. It is invariant under every *global flat* central cochain on the original four-torus: each Wilson plaquette is unchanged under flat multiplication and every adjoint Wilson determinant/source coefficient is unchanged under all central link sign changes. Thus mu_r is invariant under global flat cochains, not under all independent link signs.

List the actual ordered separator pairs Y_0=B_0, Y_1=C_0, Y_2=B_1, ..., Y_{2L}=B_L from R130, or just the B_j sequence. These are raw fundamental link rosters, with two disjoint vertex components per pair; D doubled midpoint labels per component, D<=H, H=O(beta² log beta), separation >=1 retained full slice outside each component; L~1/(WH). In each component, consecutive stored midpoint labels have horizontal layers at even labels and vertical edges at odd labels. D>=2 gives at least one full spatial slice. The retained cubical complex of complete elementary faces retracts to T³ with its spatial cell structure: it is T³ times a finite interval of complete slices, possibly with a dangling temporal whisker at each end of *each* spatial column, the tip has no other retained edge, so these whiskers add no cycles. This holds for either parity of either endpoint and cyclic re-storage; cut coordinates lie on a proper non-wrapping interval after a lift. Vertex rosters of the two components are disjoint for late N. Consequently a Z2 edge cochain flat on all complete faces is determined up to vertex coboundary by three spatial cycle products. Global flat cochains on the whole torus restrict to the same three spatial periods on the two components. Conversely any pair of component flat cochains with the same spatial periods extends to a global flat one: subtract fixed global period representatives, extend the two independent vertex sign functions (including whisker tips) to all vertices, and add the coboundary. This elementary argument does not assume both component cuts have the same parity.

For each pair Y pick fixed spatial root loops on its left component. On its right use the sigma-reflected loops and raw re-storage map. Pick a deterministic Borel reference SU2 lift R(X_l) from left raw adjoints X_l as follows: a Borel lift of each SU2 double cover, followed by a lexicographic search through its finitely many sign changes for a lift with every complete face strictly positive; if none exists, use the initial independent lifts. On right define the rule by reflecting the left rule, applied to right adjoints alone. This is defined on **all** raw adjoint histories, including negative or unsatisfiable face signs, without a density-dependent or score-dependent choice. Let z_e=U_e/R_e in the central sign group on each edge. Even when z is not flat, the product on any specified generator loop is well-defined. The **relative loop signs** w(Y) are the componentwise products of the two three-loop evaluations of z, hence 3 bits. They are sigma-even on the entire ungated field, and invariant under global flat center action. The raw pair of adjoints X(Y), w(Y), and physical complete-face signs s(Y), together determine exactly the global-flat orbit of the observed raw pair, almost surely. For two lifts with same adjoints and same physical signs their difference z'/z is flat on all complete faces; equal w means equal spatial periods of that flat difference across the two components, so the extension argument above applies. Conversely every global flat action preserves X,w,s. At a zero fundamental trace the physical sign alone need not determine the coboundary; the actual ungated product-Haar-equivalent law has zero measure there (cofinal N>=4, fresh edge Haar); use the exact sign coboundary of z instead there to make a measurable convention. This does not affect any norm. On ordinary positive face event every s is +1.

By invariance of mu_r and F, conditional projection onto raw Y is a global-flat invariant function on Y. Finite group orbits plus the Borel selection argument give

    f_r(Y)=E_mu[F|Y,m]=E_mu[F|X(Y),w(Y),s(Y),m].               (1)

No statement of conditional independence of X,w or s, or of a new Gibbs measure on adjoints. In particular w(Y) defined above is sigma-even even without gate; for **any collection of such actual pair bits** (including *all* layers' bits, and observed mass), sigma-invariance implies E_mu[F| all those w,m]=0 exactly. Even any reflected-symmetric function of the center syndrome pair may be added to that observation without transmitting F. This is stronger than relying on a hard good-event classification of the entire original history. It does not make w irrelevant as a modulator once raw adjoints are retained.

## 2. Drop just the local complete-face syndrome on the same ungated law

Let Z(Y)=(X(Y),w(Y),m) (adjoints plus one relative triple, not raw fundamental state), and ftilde=E_mu[F|Z]. Let G_Y be the event that every complete internal face of the two strips has strictly positive fundamental half-trace, and no condition on any other face. It is raw-Y measurable and is exactly (s(Y)=all +) off the null zero-trace convention. For every complete face R84 (2) at beta=4logN gives mu_r(Tr_f P/2<=1/16)<=C exp(−kappa beta), kappa=109845/64000. There are at most C D N³ complete faces in the two pair strips, so

    p_Y=mu_r(G_Y^c) <= p_D=C D N³ exp(−kappa beta)=C D N^(−61845/16000)
                     = C D N^(−3.8653125).                      (2)

Use actual uniform one-face estimate, not independence or an event probability over the entire field; D polylog. On G_Y, f_r(Y)=E_mu[F|Z,G_Y] by (1). For positive local gate fiber this is exactly same field conditional expectation; zero fibers irrelevant. Let q=ceil(beta)+8, as R130, ||F||_q²<=C q B'_m from the actual R87 direct constrained profile MGF, where B'_m at selection or its mass average is poly(beta). On G_Y R130 conditional-gate inequality (2) of soft_gate130 applies to Z and F, giving integrated squared difference between ftilde and f_r <=4 ||F||_q² p_Y^(1−2/q). On G_Y^c use |f_r−ftilde|²<=2(|f_r|²+|ftilde|²), Holder and conditional Jensen giving <=4 ||F||_q² p_Y^(1−2/q). Thus on the **original same ungated law**:

    E_r := ||f_r−ftilde_r||² = e_r−etilde_r
         <=8 ||F||_q² p_Y^(1−2/q)
         <= C q B'_m D N^(−3.8653125).                        (3)

No inverse g or rare conditional denominator is bounded; use monotone p_Y<=p_D and p_D^(1−2/q)<=C p_D at late N, since q>=beta and upper p_D is explicit. If zero defect probability, equality. Keep mass prior observed, integrate per-mass E_r bounds linearly, then divide actual averaged e_r when needed. The local error is o(W²) at W>=c/N; unlike the earlier global gate E_N=O(polyβ N^-2.865), it also permits cumulative two-strip channel comparison below even at the basic W rate.

## 3. True adjacent reduced channel, full cumulative physical loss without positing Markov property

On the raw active chain (R130 factorization, holds separately ungated), F and earlier Y's are conditionally separated from later Y's by each current strip. For every adjacent Y_r,Y_{r+1},

    E_mu[f_r|Y_{r+1},m]=f_{r+1}.

Since Z_{r+1} is a function of raw Y_{r+1} (mass observed), the tower property gives E_mu[f_r|Z_{r+1}]=ftilde_{r+1}. We do not assert either E[ftilde_r|Z_{r+1}]=ftilde_{r+1} or that Z-chain is Markov. Define the honest actual unstratified reduced adjacent-channel residual

    L_r = || f_r−E[f_r|Y_{r+1}] ||² = e_r−e_{r+1},
    Ltilde_r = || ftilde_r−E[ftilde_r|Z_{r+1}] ||²
             = etilde_r−||E[ftilde_r|Z_{r+1}]||².

Projection residual contraction and triangle in the same ungated L² give the sharp square-root comparison

    |sqrt(Ltilde_r)−sqrt(L_r)| <= sqrt(E_r)+sqrt(E_{r+1}).    (4)

Indeed replace ftilde_r with f_r under I−P_{Z_{r+1}}, then compare f_r−ftilde_{r+1} with f_r−f_{r+1}; the latter difference is precisely f_{r+1}−ftilde_{r+1}. All norms legitimate with per-mass joint Hilbert space as above. On a surviving subsequence e_last>=c0 W², raw energy e_r nonincreasing and ≤poly(beta); etilde=e−E then ≥(c0/2)W² uniformly, with normalized δ_r=L_r/e_r, δtilde_r=Ltilde_r/etilde_r. The reviewer supplied a sharper normalization identity: because ftilde=P_Z f, the squared distance of the two normalized source vectors is 2(1−sqrt(etilde/e)) <=2E/e. Apply residual contraction I−P_{Z_{r+1}} to those unit vectors and then the same replacement of f_{r+1} by ftilde_{r+1} with norm sqrt(E_{r+1}/e_r). Hence

    |sqrt(δtilde_r)−sqrt(δ_r)| <= (C_c0/W)(sqrt(E_r)+sqrt(E_{r+1})). (5)

This compares actual physical **relative** response to the literal reduced-channel source, not maximal correlation across arbitrary eigenfunctions. Since the number of layers is O(1/(WH)), D<=H,

    Σ_r (E_r+E_{r+1}) <= C poly(beta) (1/W) N³ exp(−kappa beta).
    Σ_r |sqrt(δtilde_r)−sqrt(δ_r)|²
      <= C poly(beta) W^-3 N^(−3.8653125)
      <= O(poly(beta) N^(-.8653125)) = o(1).                 (6)

Thus the norm of the vector of normalized innovations differs by o(N^(-c)) for some c>0, uniformly on the surviving subsequence. Since Σ δ_r <= log(e_0/e_last)<=2 log(1/W)+O(log beta), the squared sums differ by o(1), not L times the global gated error:

    Σ_r δtilde_r = Σ_r δ_r + o(1) <= 2 log(1/W)+O(log beta). (7)

Therefore a lower cumulative loss Σ δtilde_r >=(2+η) log(1/W) on the original actual reduced ungated chain for fixed η>0 on those physical calendars would contradict physical survival and pay the original V_p/W=o(W²). If the terminal raw f already has o(W²) energy no survival premise is needed. The corresponding terminal reduced score can also be used directly by (3): V_p/W<=C etilde_last+o(W²). Individual reduced normalized losses of order W^(1−η), even η=0, are robust in (5) because E_r/W^(3−η) <=polyβ N^(−.8653125−η) (at W>=c/N; D polylog). This is materially stronger than charging the global gate and also applies to the intervening C_r strips. The three relative winding labels do not transmit F by themselves, yet may disclose physical signal with adjoints; no step lower bound or channel contraction has been proved. One can retain all later reduced observations as a nested future filtration (its conditional energy lies between etilde_r and e_r), but (4)–(7) avoid that expensive observation. No orbit code of law-specific support, no gate-dependent fitted observable or inverse-channel stability.

Next: search for a genuine source-specific loss in this actual ungated **adjoint + 3-bit** adjacent channel, particularly conditional phase on active B and C after correct raw registration. The raw strictly positive measure and center quotient are used together, without pretending that gauge-only Haar variables are independent or that the hard global gate is still imposed. This is a rigorous new physical-precision reduction, not completion of the central H3 or D06.

Finite strict Lean checks energy/square-root norm accounting, local exponent and accumulated budget arithmetic; exact scripts check actual doubled midpoint torus and flat/nonflat cochains with both whiskers, cycle signs, physical signs, local conditional source projection and cumulative residual comparisons. Analytic normalized-projection and asymptotic statements use the cited original measure suppliers, not an end-to-end Lean theorem.
