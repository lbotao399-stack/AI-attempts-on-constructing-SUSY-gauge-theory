# R136 — actual orbit-information bound across the growing intermediate window by axial box cuts

D06 Issue #300 / evidence PR #303, original Wilson–Majorana only, human operator Renko6626; native Dot author lane r136_sparse_middle. Input `9e9a68c09017466df830cd429c9c6beaa46c35ad`, frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. We retain the actual admitted strict inner subpole, equal even all-AP, periodic gauge torus, beta=4 log N/K for fixed K, V=N^4, a=P/N. No Codex, route or score/G change.

**Actual advance:** for every deterministic observed stored-link set S of size s and every t>0, the native noisy gauge-orbit experiment admits

    I_m(O;J_S(t)) <= C s min{ b(t), (t/beta)^(1/3) b(t)^(2/3) },
    b(t)=log(1+t/4).                                                (1)

The constants are uniform on the original admitted mass strip and cofinal calendar. In particular the information **per observed link** tends to zero throughout t<=beta^(1−delta) for any fixed delta in (0,1), even with growing s and without assuming spatial prior mixing. Up to the fixed-multiple C_p beta terminal, (1) improves the raw per-link Gaussian capacity from O(log beta) to O((log beta)^(2/3)). Keep the sharper R134/R135 bounds at tiny/fixed-small t. The actual entropy trace implications on the sparse collars are in §4; these do not pay the full physical angular price.

## 1. Exact native ingredients; no prior comparison to a flat Gibbs measure

- R84 `center_quotient_covariant_transport.md` cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9 §1: genuine fixed fundamental plaquette bound E[(1−Tr U_p/2)^2]<=C beta^-2.
- R134 `collective134.md` 97ad7d945335f44be0571344c4142ff9559f9e96 §§2–3, `clip_entropy134.md` 910b34a068585baa255d1135b4571d86ac7204f4 §§1–3: true positive gap-matched compact law mu_c,m, bounded original scalar spectator/mark comparison and all-profile pressure cap. R78 `compressed_gibbs_heatbath.md` 69cec95f49d52927e6a12e564e7cd27e2de68d43 actual positive compressed mu_r,m with native restored signed normalization; both compare superpoly in bounded fixed observables.
- R134 `observation134.md` 85075931978ed840c8ded1a6905d6971b9dc17e0 §1, R135 `orbit_middle135.md` b2e3a222845b2395fc0fb33ac53245cdecd5db94 §§1–3: literal Gaussian quaternion observation J_e=t g_x U_e g_y^-1+sqrt(t)G_e with iid standard G_e in real R^4, after independent Haar site gauges g. This experiment has the same joint law of the hidden gauge orbit O and output as the original unaveraged experiment, by actual gauge invariance. It is not the same joint raw-frame experiment. O may have any correlations.
- R135 `capped_source_trace135.md` 754a39db6bee776b6476764634c341c3329efa33 §§1–3 (6),(7), R87 `actual_scalar_source_entropy.md` ef917c7b875f30f4472b435d31505faea48424c1 §§6–7, R135 `sparse_terminal135.md` 9839b6a8d1469d64927c4678125933349a8eb0ac: direct actual posterior mass-centered scalar trace and sparse collar geometry, signed bounded-conditional-projection comparison, physical Fourier trace price. R135 revision has four independent review notes; no inference herein needs an unproved stronger transfer.

The fundamental angle alpha_p=arccos(Tr_2 U_p/2) belongs to [0,pi]. On this compact interval alpha_p²<=C(1−cos alpha_p). Hence actual prior E alpha_p²<=C beta^-1 (Cauchy–Schwarz on R84 fixed spectator). Transfer this **bounded** angle observable to mu_c from mu_r as allowed in R134, preserving uniform constants. No boundedness of a growing plaquette product is assumed and no extensive exponential moment transferred.

## 2. Balanced cyclic box partition and width-one nonabelian strip

For integer 1<=L<=N, let k=ceil(N/L). Partition each cyclic axis of length N into k consecutive intervals of balanced integer lengths floor(N/k) or ceil(N/k), each at most L. A bond between end and start of adjacent intervals is cut, including the identified last-to-first bond even when k=1. Choose one shift uniformly from the N cyclic shifts per axis. Each fixed positive oriented bond in coordinate j has probability k/N<=1/L+1/N<=2/L of crossing a cut; no dependence on the hidden gauge field. Summing over the arbitrary deterministic S gives E |S_cut|<=2s/L. Choose any deterministic minimizing shift (or a lexicographically first shift at or below the average). Thus B=S_cut and I=S minus B satisfy |B|<=2s/L, and every e in I lies in a box without wrap in its lifted coordinates. For L=1 all edges are cut. For arbitrary S this argument does not require the cut set to intersect the collar in a regular geometry.

In each full box, not merely its observed graph, choose the rooted axial spanning tree: coordinates v_j counted from its lower end, root o=(0,0,0,0), path to x formed by v_1 steps of axis 1, then v_2 axis 2, then v_3 axis 3, then v_4 axis 4. Its path holonomy P_x is the product of the literal stored links along this path. It is a valid gauge transform T_x=P_x at every box vertex (does not require these tree edges to be observed). Let A_e=P_x U_e P_y^-1 for e=x→y=x+e_j in I.

Compare the path to x followed by the extra j step to the path to y. Move that **single** extra j step left past the suffix of later-axis steps. The number of adjacent swaps is exactly v_{j+1}+...+v_4<=3(L−1), not O(L²). At each swap all path vertices remain in the same box, because coordinates are monotone and the final point y is interior. Paths differing only by this adjacent interchange traverse the two alternative positively oriented sides of one elementary plaquette. If their holonomies are PUVS and PXY S (shared prefix P and suffix S, U,V and X,Y the alternate paths ending at the same point), the quotient is

    (PUVS)(PXY S)^-1 = P(UV (XY)^-1)P^-1,

one conjugated plaquette, not a commutative approximation. Multiplying the successive quotients telescopes to A_e. Bi-invariant geodesic distance d_SU2 on unit quaternions is conjugation invariant and subadditive under products. Therefore d(A_e,1)<=sum_{p in strip} alpha_p. Cauchy–Schwarz with m<=3(L−1) elementary plaquettes gives

    E ||A_e−1||_R4² <= E d(A_e,1)²
                     <= m sum_p E alpha_p² <= C L²/beta.         (2)

For m=0 the holonomy is exactly 1. The proof allows repeated faces, all oriented periodic boxes and arbitrary actual U; (2) only invokes the true uniform single-plaquette moment after the exact comparison. This width-one strip geometry is the crucial improvement over full L-by-L fillings. No gauge-fixed prior distribution or simultaneous sup-small plaquette event is asserted.

## 3. Chain-rule information with exact conditional cut capacity

For fixed U the actual interior likelihood is the site-Haar mixture of independent Gaussians with means t g_x U_e g_y^-1 and covariance t I_4 per edge. Under the measurable change h_x=g_x P_x^-1, h is still independent site-Haar conditional on U (also independent of U under the joint law). The true means on I become t h_x A_e h_y^-1. Compare this likelihood to the single flat interior **output reference** Q_I with means t h_x 1 h_y^-1 and the same Haar mixing law. It is independent of U and of O, though edges sharing a vertex need not be independent under Q_I. Left and right unit quaternion multiplication are orthogonal transformations of R^4. Conditional on h, the genuine equal-covariance Gaussian relative entropy is exactly

    D(N(t h_x A_e h_y^-1,t I_4) || N(t h_x h_y^-1,t I_4))
          = (t/2) ||A_e−1||_R4².

Add over e in I conditional on h and then discard h by the KL contraction of marginalizing a joint probability with common h marginal. Integrating now in actual U, the KL chain identity relative to the fixed reference output law gives

    I(O;J_I) <= I(U;J_I) <= E_U D(P(J_I|U)||Q_I)
              <= C |I| t L²/beta.                              (3)

The U-to-orbit channel uses averaging as stated; this proof does not bound information of the original unaveraged raw frame. The flat reference is solely a comparison **channel**, never a replacement of the interacting prior.

Use chain rule with the cut output J_B; it suffices to bound I(U,g;J_B|J_I), since O is a function of U. The cut Gaussian noises remain independent conditional on U,g,J_I by the original iid noise construction on disjoint edge sets. For each e in B take the single reference centered Gaussian Q_t=N(0,sigma² I_4) with sigma²=t+t²/4. For any unit vector u (including the actual mean direction g_x U_e g_y^-1), the exact Gaussian KL equals

    (1/2)[4(t/sigma²−1+log(sigma²/t)) + t²/sigma²]
        = 2 log(1+t/4).                                      (4)

Indeed (4t+t²)/sigma²=4, independently of u. For the reference Q_B=product Q_t the conditional KL identity given J_I yields

    I(U,g;J_B|J_I)
       <= E_{U,g,J_I} D(P(J_B|U,g,J_I)||Q_B)
       = 2 |B| b(t).                                          (5)

This is not an assumption of conditional independence of the latent U or of the observed cut directions given J_I: the Gaussian noises alone are independent after fixing the latent (U,g), and the omitted mixture-to-reference term is nonnegative. Taking all edges in this same cut-capacity calculation also gives I(O;J_S)<=2s b(t).

Combining (3),(5) with |B|<=2s/L, for each integer L,

    I(O;J_S) <= C s [(t/beta)L²+b(t)/L].                       (6)

Set A=t/beta, B0=b(t), x=(B0/A)^(1/3). Since log(1+t/4)<=t/4, x<=(beta/4)^(1/3) and ceil(x)<=N cofinally. If x>=1 use L=ceil(x)<=2x (also L>=x), so AL²+B0/L<=5 A^(1/3) B0^(2/3). Otherwise B0<A and the all-edge bound is already <=2s A^(1/3) B0^(2/3). Taking the smaller of this and 2s B0 proves (1). The `1/3` power uses only the actual single-plaquette second moment; a diffusive fundamental strip bound, if independently proved, would sharpen it and is NOT assumed here.

Uniform consequences for 0<delta<1:
- If t<=beta^(1−delta), I/s<=C beta^-delta/3 (log(1+beta))^(2/3), irrespective of how many links are observed. This extends the weak-information window to growing polynomial times, compared to prior R135 fixed t0.
- If t<=C_p beta, I/s<=C_p (log(1+beta))^(2/3), versus O(log beta) by the raw Gaussian capacity alone. This still diverges; no small information assertion at t~beta.
- For tiny t and fixed t<=t0 retain the R134 t^4/beta² with rare-radius floor and R135 t²/beta² (without floor) instead whenever smaller. These rates do not follow from (1).

## 4. Direct true scalar trace cost, selected and separately averaged mass; H3 price remains

On mu_c,m let T_m=Σ_x Var_m(E[q_c,x|J_S(t)]), centered separately at each mass exactly as R135. Put alpha=s/V and

    j = min{ b(t), A^(1/3)b(t)^(2/3) },    i = C alpha j+epsilon_N/V,

where epsilon_N is the direct entropy intercept (superpoly, not necessarily relative to a very tiny t). The R135 actual high-moment entropy bound (6) applies with same actual orbit info, no prior law replacement. Its pressure cap coefficient is B_m=C[1+A_m+(1+log beta)²], with true selected A_m=O(beta^(1/3)); let 2<p<3 fixed, theta=(p−2)/(p−1), b_p=2p/5+3/10. On selected masses,

    T_m/V <= C_p min{ beta^-11/10, beta i,
                   beta^(1/3)i + (beta i)^theta beta^(-b_p/(p−1)) }. (7)

For separate admitted mass average use R135 weak-tail truncation at M>=C beta^(1/3) before averaging the direct cap on each posterior, not a mass-adaptive MGF interchange. For the genuine per-mass centered average bar T,

    bar T/V <= C_p min{ beta^-11/10, beta^(4/3)i,
               i[(1+log beta)²+beta^(1/3)(1+log(1+M/beta^(1/3)))]
                + (beta i)^theta beta^(-b_p/(p−1))
                + beta^-11/10 min(1,C beta^(1/3)/M) }.           (8)

For the actual sparse S, alpha~w/ell tends to zero polynomially in a times poly(beta), so retain the linear selected or mass-average branch whenever stronger than nonlinear/truncated branches. Equations (7),(8) improve the information-dependent sparse trace input relative to raw per-link capacity throughout the stated growing intermediate interval; they do not give a variance fraction or a bound on the sign of the angular test. Original bounded projection moments under mu_r compare to mu_c via the R134 variational identity (same observation kernel, bounded common test class and true good-event marks), with superpoly absolute errors, not a transfer of posterior densities or unbounded entropy. This also transfers every finite translation/proper-hypercube grid average.

For a middle increment [t1,t2] the actual covariance of the posterior-mean martingale increments is PSD and no larger than its covariance at t2: this is just the filtration martingale with R85 Gaussian Brownian observations. Thus the above bounds also control its total trace. However the original physical angular cost from R87 §7 remains C_F a^-2 P^-4 times the **total** trace T, not T/V; even the new (7) at intermediate t does not pay this price. The near sector and R135 sparse terminal at t>=C_p beta have existing paid estimates; we have not bounded the genuine far anisotropic response inside the remaining window. No D06 acceptance or score/G change, no tuned hierarchy or volume claim.

## Native verification receipt (author)

Actual strict Lean command `cd lean-tools/audit; PATH=../lean-4.36.0-linux/bin:$PATH lake env lean -t0 -DwarningAsError=true ../../r136_research/AxialBox136.lean` exited zero after replacing an unavailable Mathlib.Data.Real.Basic import with the installed Mathlib.Analysis.Real.Sqrt and correcting the reserved identifier prefix. Seven finite/general algebra declarations verify finite cyclic-shift cardinality, noncommutative one-plaquette quotient, successive telescope, Cauchy–Schwarz strip price, exact Gaussian quadratic cancellation, and both balancing branches. Each prints standard axioms or fewer (propext, Classical.choice, Quot.sound); no sorryAx.

`python -I -B r136_research/verify_axial_box_information136.py` exited zero: 9 authentic file pins, 12,499 finite cut-shift counts, 551 arbitrary sparse-shift fixtures, 320 interior axial edges and 784 exact noncommutative rational quaternion plaquette swaps, 484 Gaussian quadratic cancellations, and 850 rounded balance fixtures. The exact rational unit quaternion paths use stereographic parametrization, not commutative links. These verify finite path geometry/algebra and exponent bookkeeping, not the actual interacting prior or analytic Gaussian KL identity. Independent mathematical/source review requested; author self-check is not deemed independent.
