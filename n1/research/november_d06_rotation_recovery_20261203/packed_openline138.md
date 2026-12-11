# R138 — actual packed Haar-ball contraction with a linked Pfaffian expansion, no global product-TV price

D06 Issue #300 / evidence PR #303, Wilson–Majorana only, human operator Renko6626; native Dot parent, independent AI review requested. Input 10907de7c0c0148059638c48c6026751a5c8bef0; frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Original signed all-AP inner-subpole law, original adapted tiling and beta=4 log N/K. No Codex, other route, criterion, score or contact change.

This improves **the genuine original open charged-line estimate**, not the remaining equal-clock singlet Gram. R74 (1) separated the selected links by beta^3 to make a global product approximation error superpolynomial; this R138 replacement needs only separation C beta. Crucially, it never estimates the interacting conditional measure by a global product in TV: the determinant interaction is retained in a linked expansion, and each term pays the lost contraction of its own support only. For a straight temporal line the decay power improves from t/beta^5 to t/beta^3. Applied to the actual R137 bosonic roster it yields a narrower relative virtual window and a shorter internally propagated physical comparison. It is not smallness of the remaining instantaneous common overlap and does not control neutral scalar H3.

## 1. Original sources and packed conditional expansion

Read the actual R74 `haar_ball_wilson_graphs.md` be4e1b97b58210697fd03a5f1034b26dd486e17d §§1–4 (original conditional Haar balls, safe center contexts, determinant Schur compression and nontrivial character contraction); historical native `critical_mass_subpole_signed_chessboard.md` f2f17d338387bba7ef075c905fcffe116fae9151 at 548321c0d44bf166c895ad11d69bf25978425a54 (1)–(5). R137 `instantaneous_window137.md` 16cf5d7f282cb7628dad59de43e33822b77a3940 §§1–4 (actual colored cut endpoints and two-sided removal), `propagated_short137.md` b4811570ede8878ce9fef37165e70deb24cce694 (2)–(6) (actual central Casimir mark), `relative_poisson137.md` e732279fef55e70e34c67af5a9b82a6676ac15c4 (P) (positive spectral moment). Same signed Z and physical AP seam.

Take deterministic selected stored links S, separated endpoint sets at periodic fine-lattice distance at least r=ceil(C_* beta), each read exactly once in a holonomy in a fixed nontrivial unitary SU(2) irrep pi. Bounded spectator does not read S; no invariance assumption on the spectator. Use R74's exact symmetric auxiliary ball radius delta=c0/beta, its safe centers and conditional completion. On every safe context all completions and single-link completions have original positive oriented Pfaffian and true singular gap c/(2 beta); unsafe absolute mass divided by Z is <= epsilon_N=C exp(-c beta²). Let P_e be its rank-24 endpoint projection, A_e the complete hopping difference with ||A_e||<=C delta. The original inverse G_B at the center obeys the actual Combes–Thomas estimate ||P_e G_B P_f||<=C beta exp(-c d(P_e,P_f)/beta). Define the diagonal block M_e=I+P_e G_B P_e A_e, with inverse norm <=4/3. Determinant Sylvester compression gives the exact product of the diagonal determinants times det(I+H), where
```
 H_ef=M_e^-1 P_e G_B P_f A_f (e != f),    H_ee=0.
```
Each block depends only on U_e,U_f and fixed context; M_e^-1 depends on U_e only. We have a deterministic majorant h_ef=C exp(-c d(P_e,P_f)/beta) off diagonal, h_ee=0. This is on all completions, not average.

**Packing, not J:** select one endpoint per link, with mutually r-separated periodic centers. Disjoint balls of radius r/3 show that the number of chosen endpoints at distance in [k r,(k+1)r) from a given center is <=C(k+2)^4 for k>=0, uniformly in the torus size (periodic ball volume is bounded above by C R^4, and the disjoint small balls have volume >=c r^4 for r<=N/8; cofinal here). Distances between the selected endpoint sets differ from center distances by at most 2; since the sets have distance >=r, use shells [k r,(k+1)r) of endpoint-set distance, k>=1 with at most a constant shift in the center radius. Thus
```
 rho := sup_e sum_f h_ef <= C sum_(k>=1) (k+2)^4 exp(-c k r/beta).
```
For C_* fixed sufficiently large this is at most any prescribed small positive constant rho_*, in particular rho_*<1/4, uniformly cofinally. The same symmetric majorant bounds columns though row bound alone suffices for the trace series. There is no factor J in rho, even for J of order the full volume.

R74's genuine single-link reference probability nu_e, including its original Wilson plaquette and single-link Pfaffian ratios, dominates uniform Haar ball by a fixed alpha. Since all completions have positive Pfaffian, the **exact** conditional density relative to nu=product nu_e is
```
   exp(V(U))/E_nu exp(V),        V=(1/2) Re Tr log(I+H).
```
Wilson action factors exactly (no plaquette reads two selected links). The log is the absolutely convergent power series because ||H||<=rho on block max norm (h symmetric also proves Hilbert norm). Its real part is log|det|, and positivity of all Pfaffians fixes the positive square-root, so there is no orientation ambiguity. In particular V is a real sum of closed-walk potentials
```
 v_(e1,...,ek)(U) = (-1)^(k+1)/(2k) Re tr[ H_e1e2 ... H_eke1 ],  k>=2,
 support(v) subset {e1,...,ek}.
  |v_(e1,...,ek)| <= (24/(2k)) product_(l=1..k) h_e_l,e_(l+1).
```
The ordered sum includes rotations and repetitions exactly as in Tr H^k; no combinatorial identification or missing diagonal terms. Per fixed start the sum of majorant path products over closed walks of length k is at most rho^k, by dropping the closing constraint after iterating the nonnegative row-sum bound. Thus with J=|S|,
```
  sum_(walks length k) ||v||inf <= 12 J rho^k/k, k>=2.       (1)
```
The countable sum is uniformly absolutely convergent on each fixed finite context. For a fixed finite field size this justifies exponentiation by a convergent power series/product, regardless of J. The parameter J need not be small.

## 2. Product contraction with only touched-support losses

Under nu_e, R74 gives ||E_nu_e pi(U_e)||<=s=1-c_pi/beta² (with c_pi decreased so 1/2<=s<1); inverse uses the adjoint and the same norm. Let W(U) be a product of ordered unitary matrices in pi in which each selected variable appears once, interspersed with fixed unitaries (the context supplies the other edges). A fixed selected variable may appear as U_e^-1. For any nonnegative bounded scalar A(U_R) reading only R subset S, integrate untouched variables conditionally under the product nu to get the stronger bound proportional to the integrated weight, not its supremum:
```
  ||E_nu[A W]|| <= E_nu[A] s^(J-|R|).                    (2)
```
No commutation: untouched factors are replaced in their literal matrix order, and fixed/touched factors have norm one. Integrate touched factors last, taking their scalar weight A which is nonnegative. This also bounds a normalized trace/fixed matrix coefficient. Spectator is a fixed scalar in this conditional integration.

**Positive shift and exact denominator cancellation.** For each ordered walk w, replace v_w by u_w=v_w+||v_w||inf, so 0<=u_w<=2||v_w||inf. This is a deterministic context-dependent constant shift, cancels exactly from conditional numerator and denominator, and preserves its support. Put U=sum_w u_w. Expand exp(U) in ordered tuples of walks, coefficient 1/n!, all products of u nonnegative. For a tuple with lengths k_1,...,k_n its support is their union R, |R|<=sum k_j, and (2) bounds its contribution by s^J s^(-sum k_j) times **its own integrated nonnegative weight**. Therefore absolute expansion gives
```
  ||E_nu[exp(U) W]|| <= s^J E_nu exp(sum_w s^(-k(w)) u_w).
  E_nu exp(U) is the exact interacting normalizer after the constant shift.
```
Uniform absolute convergence and interchange follow from (1) and rho/s<=1/2; the denominator is positive. Unlike a separate supremum bound on the numerator and infimum envelope on the denominator, compare the two integrands pointwise:
```
  sum_w (s^(-k(w))-1) u_w
  <= 24 J sum_(k>=2) rho^k (s^(-k)-1)/k.
```
For 1/2<=s<1, s^(-k)-1 = (1-s) sum_(l=1..k) s^(-l) <= k(1-s)s^(-k). Thus
```
  sum_w (s^(-k(w))-1) u_w
     <=24 J (1-s) sum_(k>=2) (rho/s)^k
     <= C J (1-s) rho².                                   (3a)
```
Choose the fixed spacing constant C_* sufficiently large that C rho_*²<=1/2. Dividing the displayed numerator by the EXACT normalizer yields
```
 ||E[W | safe context]|| <= exp(J log s + C J (1-s) rho²)
                         <= exp(-J(1-s)/2)
                         =  exp(-c_pi J/(2 beta²)).       (3)
```
The key gain is the factor (1-s) in the interaction penalty from positive shifting and the common normalizer. Thus fixed small rho suffices; an inverse-beta rho or any log beta in the spacing is unnecessary. No native sign is changed by the walk shift; it is a bounded positive weight within each safe context only. Restore the exact signed centers, absolute unsafe-context bound, safe total mass <=1+epsilon_N, and the original bounded spectator:
```
 |<J_ext pi(Hol)_{ij}>| <= C ||J_ext||inf [exp(-c_pi J/beta²)+exp(-c' beta²)] . (4)
```
The factor epsilon_N is solely the original native exceptional signed mass; it is not a per-link conditioning loss. The same bound holds for normalized characters. Compare R74 §3's global product-density error J² exp(-c r/beta); here the normalized interaction is controlled in the numerator by its support, not treated as an additive total-variation error. This is a strict strengthening of the actual supplier at the chosen sparse spacing.

## 3. Actual R137 charged consequences

A straight direct arc of length t<=N/2 (or 2t<=N/2 for the distinct middle-Casimir geometry) has J>=c t/r pivots for t>=C r, avoiding the bounded number of actual endpoint reads and, for the marked middle Casimir, O(1) additional reads. Use the exact frame-restored actual endpoint operators and middle cut from the pinned R137 papers (not boundedness of the midpoint operator itself). Then the two distinct cut colored endpoint moment of every bosonic constituent (clover, native midpoint electric, actual Haar gradient) and the distinct middle uncolored Casimir-marked positive moment have bound
```
   poly(beta) exp(4 beta) [exp(-c t/beta³) + exp(-c' beta²)] . (5)
```
For magnetic F and ordinary P the exp(4 beta) loss is unnecessary but retain it uniformly. True site electric a_P* is exactly shifted by one clock using R137 matching; same bound. The original odd flip keeps the independent stronger undivided cofactor CT estimate of R137 (3); no new approximation of inverse fields by bounded spectators.

Choose t0=ceil(C beta^5), so (5) at t0 yields <=C exp(-c'' beta²). Since S_O(0)<=poly(beta), the identical positive Markov proof (instantaneous_window137.md §3) removes near relative internal energy with d=eps beta²/t0=Theta(1/beta³), on the whole actual R127 active external band H_ext<=W N^(gamma/2)=o(d) on both calendars. The upper cutoff C_A log N, cap and nesting/reverse error proof of R137 are unchanged. Thus all bosonic kept instantaneous virtual legs have relative energy >=c/(a beta³), rather than c/(a beta^5); the odd flip remains >=c/(a beta). Weighted squared replacement can still be paid to arbitrary prescribed N^-A. This is not a uniform full charged spectrum gap or an estimate on the remaining overlap of the kept high virtual vectors.

On the original propagated diagnostic, R137 Bessel gives the sole oriented price exp(t H_ext) times the actual one-input moment with center B=I+sum local Casimirs. For each fixed A choose **t=ceil(C_A beta^4)**, so the first term in (5) is N^-A to any prescribed exponent after the exp(4 beta) loss (log N=K beta/4 with fixed K), and t H_ext=o(1). This applies on the full actual active external band with original spatial Parseval and strict sigma² K_W DC norm; physical time a t ->0. The flip retains its sharper O_A(beta²) clock. This improves R137's beta^6 common clock. The actual single-leg Poisson norm supplier (P) of relative_poisson137.md uses the same moment interpolation and finite geometric residual, with new tau=t0/beta²=O(beta³) for bosonic legs (flip unchanged). No claim of a local neutral Poisson coboundary or a product of thermal norms is made.

The main scientific debt remains the instantaneous neutral common virtual overlap and independent far scalar H3. No arbitrary rotation, tuning, full graded common limit, criterion or score closure follows.

## 4. Finite check and scope

PackedOpenline138.lean proves scalar finite support/weight and exponential budget algebra; verify_packed_openline138.py exact rationally checks noncommuting matrix-product conditional contraction with support-restricted marks, determinant block factorization and finite trace walk enumeration, including a repeated support with walk multiplicity. The analytic CT, signed completion and packing argument are written above and not claimed formalized end-to-end. Commands and outputs recorded in the eventual replay receipt after independent review.
