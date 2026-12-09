# D06 R96: held-exterior cancellation for a shrinking, interacting high spectral filter of the actual mass mark

**Scope and provenance.** Issue #300, PR #303, original all-AP Wilson–Majorana. Human operator Renko6626; native Dot Astra research, no Codex. Freeze input PR head 1f02ecbbed2306fee0cb969367dcc5fd732badad, original D06 criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Native R78 positive representative and undivided signed conversions (69cec95f49d52927e6a12e564e7cd27e2de68d43), R92 rooted Green (55194eedbca562472f73a3b4018121023c26d23e), R93 actual resolvent and rooted free column (97e38095f5fa689a67004e551421ca3c2316e42f), R94 reflected strip (cf11ba11c3c2b4897555913fa5e36de0b4096aee), R95 actual_quantitative_maxwell.md (501831e0ab5fa1987532bb0e93731e3199a712a7, (8)) and actual_q_candidate.md (d2d8f7ce29ac3bdb404f8f8afe682192ce0c7d5e, (1)–(4)). This is a new, smooth spectral split of the same source (a growing portion of its inverse spectrum, no claim of spectral projection or of a fixed fraction of its fluctuation). Uniform on the compatible strict negative subpole interval, not at a prescribed tuned mass. Write E=E_x for the 12-component site injection, O=gamma5 at x, H=gamma5 D in the R92 tree gauge rooted at x, H0 flat same m and AP signs. At every field and tau>0 define
```
  Z=(H-i tau)^-1, G=(H0-i tau)^-1,
  q_tau(x) = (1/2) Re Tr(E* Z E O),   s_tau=(1/2) Re Tr(E* G E O).
```
These are bounded by C/tau, q_tau is gauge invariant and independent of the tree and spin trivialization respecting the source. By hermiticity the trace of E* (H²+tau²)^-1 E against O is real. Thus q_tau uses exactly H/(H²+tau²), i.e. the inverse weighted by lambda²/(lambda²+tau²), with zero value at a zero eigenvalue. This is **not** the q_r mark of a different measure; all tests below are evaluated on the R78 positive representative of the same original law.

## 1. Two localization radii; uniform signed AP and all histories

Fix gamma=1/512 and tau=beta^-gamma, L=floor(beta^1/4), R=ceil(tau^-1 log²(2+beta)). Treat large beta so 1<<R=o(L), and both R and the physical-price radius below are o(N). In the tree frame make H_R by taking the actual ORIGINAL rooted stored edges with min endpoint distance to x at most R and making the other color links identity. Both orientations of each selected edge are kept together, mass, AP signs, and spin factors unchanged. H_R is selfadjoint and agrees with H on its nearest-neighbor stencil up to radius R-1. All retained rooted edges (hence their closed fans) are read inside C(R+1), by the coordinate-tree construction. The frozen-flat continuation is covariant under a common global rotation of the root frame, so the traced q_(tau,R) of H_R is an actual gauge-invariant local function, not a conditioned vacuum.

For X any of these nearest-neighbor Hermitian Wilson matrices, arbitrary links with the same AP signs, let M=exp(theta d(x,.)), theta=c tau (tau<=1). The row/column Schur bounds give ||MXM^-1-X||<=C theta: each edge has a factor differing from 1 by O(theta), even at a seam, and bounded degree/hopping. The inverse bound 1/tau at either imaginary sign and a Neumann series give ||M(X±i tau)^-1 E||_HS<=C/tau. The torus weight is everywhere finite, so this argument introduces no inverse on a bad set. In the identity Z-Z_R=Z(H_R-H)Z_R the difference is bounded in operator norm by C, with both endpoint supports at distance >=R-O(1). Using a weighted adjoint column on the left gives uniformly
```
  |q_tau-q_(tau,R)| <= C tau^-2 exp(-c tau R).
                                                          (1)
```
For this R the error at every fixed polynomial price in beta is smaller than every inverse power of beta, not N. Separately with R_phys=ceil(tau^-1 beta log(2+beta)), (1) beats every fixed inverse power of N since beta=4 log N/K. The physical-price localization is therefore true of the *nonlinear interacting* smooth high mark, even on bad fields. At the microscopic R we may Taylor expand, whereas no expansion throughout R_phys is claimed.

## 2. Actual quadratic curvature model of the whole high mark

Put D_R=H_R-H0, D_R(z,w)=b_zw tensor (Ad U'_zw-I) on the retained directed hops, zero elsewhere; b includes gamma5 and AP sign. Write s varying over fixed finite moment orders in the following, with constants depending on that order. For retained positive edge e, A_e=sqrt(beta) u(U'_e), U=cI+T(u), T=-i sigma.u/2. Reverse orientations change the sign of A. The genuine R95 coordinate-tree 2-chain S_e (at most three signed strips, no unproved abelian holonomy replacement) has area <=C R and all faces in C R. Write f_e=F(S_e) in the common root frame, with opposite sign for the reverse. R95's elementary plaquette telescope and discrete linear Stokes give pointwise-in-index moment bounds
```
  || ||U'_e-I|| ||_s <= C_s R/sqrt(beta),     ||A_e||_s+||f_e||_s<=C_s R,
  ||A_e-f_e||_s <= C_s R³/sqrt(beta).
                                                          (2)
```
Supremums here are outside expectation. For the adjoint matrix let J(v) be the Lie algebra action X -> [T(v),X] in the fixed adjoint basis. Expanding U X U* exactly using U-I, and 2(1-c) bounded by C||U-I||², gives ||Ad U-I-J(u)||<=C||U-I||² globally on SU(2); this is not a claim that small u excludes a center-negative lift. The fundamental chord in (2) controls the error. Let L_R(f) denote the hop stencil b_zw tensor J(f_e), on retained edges only. Taking operator norms by bounded-degree row/column bounds yields, for every fixed s>=1,
```
  || ||sqrt(beta) D_R||op ||_s + || ||L_R(f)||op ||_s <= C_s R^(5/4),
  || ||sqrt(beta) D_R-L_R(f)||op ||_s <= C_s beta^-1/2 R^(13/4).
                                                          (3)
```
Indeed there are O(R^4) retained directed edges. Use a fixed k>=max(16,s), integral or real, and the elementary ||max_e |X_e|||_s <= (sum_e ||X_e||_k^k)^(1/k) <=C R^(4/k) sup_e||X_e||_k. The single-edge second-line error is O_k(beta^-1/2 (R³+R²)) by (2) and the chord-square remainder. No uniform smallness on *each history* is assumed.

For any matrix K on the full space define l(K)=(1/2)Re Tr E* K E O. The finite resolvent expansion is EXACT:
```
  Z_R=G-G D_R G+G D_R G D_R G-G D_R G D_R G D_R Z_R .
```
In particular the root-scaled L^s cost of the last term after applying beta l is <=C_s beta^-1/2 tau^-4 R^(15/4) by (3), since ||Z_R||<=1/tau regardless of D_R. In the second-order term replace both sqrt(beta)D_R by L_R(f) using a telescoping replacement, Holder and (3), for cost <=C_s beta^-1/2 tau^-3 R^(9/2). These products of G are *not* products involving G*, except when bounding norms; conjugating an inner complex resolvent would be wrong.

For the first-order trace, the spin Green g_zw of G tensors with the identity in color. For each retained stored edge put
```
 c_e = (1/2) sum_(z,w orientations of e) Re Tr_spin(g_xz b_zw g_wx O_spin).
```
Exactly beta l(-G D_R G)=sum_e c_e |A_e|² by Tr_Ad U-3=-|u|², including the reverse. The deterministic coefficient sum satisfies sum |c_e|<=C tau^-2: apply Cauchy–Schwarz over all adjacent endpoint pairs to the column G E and the row E* G (equivalently the G* E column), both HS <=C/tau and each site counted boundedly often. The difference of the squared lengths at each edge in L^s is <=C_s R⁴/sqrt(beta) by (2). Hence use the explicit **real homogeneous quadratic polynomial** of actual F:
```
 Q(F) = sum_e c_e |F(S_e)|² + l(G L_R(F(S)) G L_R(F(S)) G).
                                                               (4)
```
The shorthand L_R(F(S)) is the same L_R(f) operator above. Its second-order part is essential, in contrast with R95's first Born result. Treating F as any list of reals defines the same deterministic polynomial. With (1) and these divided Taylor errors,
```
 ||beta(q_tau-s_tau)-Q(F)||_s
  <= C_s [ beta tau^-2 exp(-c tau R)
       + beta^-1/2(tau^-4 R^(15/4)+tau^-3 R^(9/2)+tau^-2 R^4) ] .       (5)
```
Also before Wick contraction, the first term of (4) has L^s size <=C_s tau^-2 R² by the summed coefficients and (2); its second term <=C_s tau^-3 R^(5/2) by (3). Thus ||beta(q_tau-s_tau)||_s and its centered version are <=C_s tau^-3 R^(5/2) <=C_s beta^(1/64), all fixed finite s, at the chosen tau. The same bound holds for q_(tau,R).

## 3. What the exterior actually pays

Expand (4) B_ij F_i F_j in the face/color coordinates with their original signs. Absolute coefficient sum is <=C tau^-3 R^10. Indeed the first term costs <=C tau^-2 R² by sum |c_e| and area bound. The second uses O(R^4)^2 ordered directed hop pairs, fixed spin/color size; each fixed pair coefficient (before the two fans) is <=C tau^-3 from the three deterministic free kernel blocks, and the two fan area sums cost at most C R². This deliberately crude volume bound needs no assumed sign or Wick stability of complex matrix elements. Absolute coefficient costs apply equally to the real polynomial l. Define the deterministic Maxwell contraction b_tau,R=4 sum_ij B_ij P_ij for the actual staggered infinite curl-projection covariance with color delta. Choose 1<t<2, dual p=t/(t-1)>2. The R95 quadratic held-spectator Ward recurrence applies uniformly to each pair in C R=o(L) in one common root frame, even with an arbitrary L^p test J on stored links outside C L. By (5),
```
 |E[(beta(q_tau-s_tau)-b_tau,R) J]|
 <= C_p ||J||_p { beta^-1/8 tau^-3 R^10 + RHS(5) without C_s }.
                                                               (6)
```
Here (5) is used in L^t, whereas (3) may be used in arbitrary fixed moments. At gamma=1/512 the Ward term is O(beta^(-51/512) log^20(2+beta)), hence O(beta^-3/32); every Taylor error has a strictly larger gain. Take J=1 and subtract the true mean. Duality on the exterior sigma algebra Y_x proves
```
 || E[beta(q_tau(x)-E q_tau(x)) | Y_x] ||_t <= C_t beta^-3/32,   1<t<2.     (7)
```
This is neither a deterministic conditional norm uniform over pins nor a signed conditional assertion.

For distances exceeding a sufficiently large fixed multiple of L, apply (6) centered to the *truncated* near-y mark beta delta q_(tau,R)(y), whose complete gauge read avoids Y_x's excluded region and whose L^3 norm is O(beta^1/64). Undo the truncation by (1) at the microscopic radius, using the moment bound at x; after centering both operations only change constants. Consequently
```
 |Cov(q_tau(x), q_tau(y))| <= C beta^(-2-5/64),                 d>C L.
 |Cov(q_tau(x), q_r(y))|  <= C beta^(-51/32) sqrt(log(2+beta)), d>C L+R_q.
                                                               (8)
```
The second follows from R93's bound on the centered actual q_r in any fixed L^p with 2<p<3, <=C_p beta^-1/2 sqrt(log(2+beta)); R_q denotes its *complete* stored-link read. No R96 local concentration result is needed for (8). Bounds are per pair; on the positive law center at the same mass, restore only bounded polynomial-price gauge readings by R78. Restoration of physical mass insertions still uses R78's compatible contact prescription and undivided source comparison.

Put d_x=q_(r,x)-q_tau(x) on all fields. Then q_r=q_tau+d exactly, and on the R78 common good set d_x matches, up to its protected approximation error,
```
  (tau²/2) Re Tr E* H^-1 (H²+tau²)^-1 E O .
```
Do not integrate that last inverse on the bad complement. This is a low-frequency *weighted* true-source remainder, not a hard projector or an independent random law. Its inverse multiplier is tau²/[lambda(lambda²+tau²)]; for |lambda|>>tau the attenuation relative to the inverse is O(tau²/lambda²). At d>C L+R_q, bilinearity and (8) bound the difference Cov(q_r(x),q_r(y))-Cov(d_x,d_y) by C beta^(-51/32) sqrt(log(2+beta)), with no a power, no summability at distance of order 1/a, no positivity of this difference, and no bound proved on the remaining physical transfer band. At physical precision all q_tau occurrences may instead use the finite read R_phys of (1); this latter truncation and concentration are logically separate. The retained stochastic covariance of localized marks is NOT paid by localization alone. No tuned mass, arbitrary physical rotation, D06 or score claim follows.
