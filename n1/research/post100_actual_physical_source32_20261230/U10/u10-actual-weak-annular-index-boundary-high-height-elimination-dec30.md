# Eliminate actual high nonzero heights from the weak-collar index partition trace

Source-only. Use actual local boundary obstruction85ed1df7, explicit cubic annulus frame39e07bef and actual Wilson gap/exponential path resolvent kernels (original e534f2,922f4c4e, U13 local curvature7a152814). A real deterministic near-micro weak collar of width comparable R is assumed, not any occurrence statement. We show that its true boundary trace is reduced to nonzero low singular heights; no uniform bound on that remaining term.

Fix scalar cutoff F on actual short lift as in85ed: supported in B_CR, |F|<=1, Lipschitz C/R, transition in middle of actual weak annular shell, separated by cR from both shell boundaries. D actual massless half-overlap, E0 whole exact kernel and D^+ the inverse on complement. Let C_F=[F,D]. Exact native Γ and B_F=(1/2)Tr(C_F D^+ Γ). From the uniform exponential overlap kernel,
  ||C_F||_1 <= C R³ .
Indeed the matrix trace norm is at most fixed block dimension times sum absolute entry norms; each nonzero difference F(x)−F(y) pins one endpoint to actual support of size CR⁴, and Lipschitz times kernel sum ≤C/R per pinned endpoint. Similarly cutting both endpoints to a transition neighborhood P with buffer cR incurs trace-norm error <=C R⁴ exp(−c'R): if either endpoint outside P and F differs, its distance to the other before transition is at least cR, and one endpoint is in actual F support; sum the kernel first, no period-volume factor.

For any auxiliary real 0<mu<1/2 put A_mu=D_mu and T_mu=(1−D)D_mu^-1, exact same matrix, no change of physical history. For fixed integer k define the finite massive approximant
  S_k=sum_{r=0}^{k−1} (mu T_mu)^r D_mu^-1.
All are functions of normal D. Exact geometric telescoping on the nonzero complement gives
  D^+= S_k(1−E0)+(mu T_mu)^k D^+.
On E0, S_k=(k/mu)E0, whose commutator trace vanishes because Tr(C_F E0 Γ)=0. Hence
 B_F=(1/2)Tr(C_F S_k Γ)+(1/2)Tr(C_F (mu T_mu)^k D^+ Γ).
This is literal finite operator identity, no truncated inverse on zero.

## Local comparison of the massive approximant

Choose actual annular gauge frames from39e07bef, yielding near-identity links with log cap eta<=C R² delta on the shell (delta actual weak plaquette chord cap). Extend frames arbitrarily outside shell; scalar F and all traces gauge invariant. Define proof endpoint U_sharp to agree with that gauged U in an annular neighborhood containing P with cR margin, and put every remaining link equal to identity. Every link of U_sharp is near identity even at joins, so all its plaquette chords <=C eta and it is actually admitted for small eta. U_flat is the original free operator with identical AP seam. Wilson finite hop operator differences at fixed cutoff satisfy
  ||H_sharp−H_flat||<=C eta,
  ||D_sharp−D_flat||<=C eta.
The second follows by the exact sign resolvent identity with common Wilson gap (integrable inverse difference). For D−D_sharp, the changed finite-hop Wilson inputs lie outside the fixed collar subneighborhood. At any interior subneighborhood Q whose distance to changed links >=cR, the same resolvent difference through the true changed input gives
  ||(D−D_sharp) Q||, ||Q(D−D_sharp)|| <= C exp(−c'R).
To see this without a volume factor, sign integral H(H²+t²)^−1 uses ΔH and ΔH² finite-hop supported outside Q's cR margin, the exact exponentially weighted resolvent operator row/column Schur bound at the actual uniform gap, and the product inverse difference; restrict the inside factor through the distance-to-Q weight and integrate the uniform integrable t bound. All endpoints admitted; no claim of a small global op norm for U−U_sharp. Extend the earlier P/Q buffers by fixed fractions of R.

For massive A_mu, normality gives ||A_mu^-1||<=mu^-1. Its exponentially weighted inverse norm at lower rate c mu is <=2/mu: conjugate actual exponential D kernel by exp(c mu d(x,X)), whose log is c mu Lipschitz; weighted perturbation operator norm <=C c mu from row/column Schur, absorb with original inverse. Thus products of finitely many A_mu^-1 have off-diagonal norm <=C_k mu^-j exp(−c mu R) across distance cR, using the same weight. The identity mu T_mu=mu/(1−mu)(A_mu^-1−I) writes S_k as finite polynomial in A_mu^-1 with power-r coefficients carrying mu^r/(1−mu)^r. In particular ||S_k||<=k/mu since ||mu T_mu||<=1 from original Source(3). For two globally close D endpoints, use inverse difference and telescope finite powers, obtaining
  ||S_k(D_sharp)−S_k(D_flat)|| <= C_k eta mu^-2.
For actual U versus U_sharp, same telescope with rightmost product applied to P: before the D−D_sharp hit restrict to Q, where its norm is exp−cR; outside Q the preceding inverse product from P has exp−c mu R decay. Left products use globally bounded actual inverse, and each power-r coefficient pays mu^r. Hence
  ||(S_k(D)−S_k(D_sharp))P|| <= C_k mu^-2 exp(−c mu R)
(up to decreasing c and harmless fixed factor). This is local comparison of the same finite approximant, not a globally gapped physical massless inverse.

For the commutator on P, its D−D_sharp difference trace norm <=C R⁴ exp(−cR) by finite rank P and local operator difference; its tails already paid above for either actual endpoint. Compare traces using trace norm and bounded multipliers, Γ commutes P. This gives
  |Tr(C_F(D) S_k(D) Γ)−Tr(C_F(D_sharp) S_k(D_sharp) Γ)|
      <= C_k R⁴ mu^-2 exp(−c mu R).
For U_sharp versus flat, trace norm of [F,D_sharp−D_flat] <=2 rank(F)||F||||D_sharp−D_flat||<=C R⁴ eta, and ||C_F(flat)||_1<=C R³. Consequently
  |Tr(C_F(D_sharp) S_k(D_sharp) Γ)−Tr(C_F(D_flat) S_k(D_flat) Γ)|
      <= C_k (R⁴ eta/mu + R³ eta/mu²).
The exactly flat trace vanishes for arbitrary scalar F: cyclic rewrite as Tr F[D_flat,S_k(D_flat)Γ]; true AP translation character means each diagonal internal trace is the average of matrix commutator traces at sampled momenta, individually zero (no physical p=0 assumption). Thus the entire local massive approximant term is o(1) for mu=R^-1/2 and true annular weak cap with R^7 delta→0, since eta<=C R² delta, and the far exp−c sqrt R wins all fixed powers. Constants are fixed in k prior to R; no simultaneous arbitrary derivative order.

## Exact high-height remainder

For original nonzero height c=|D|, d_mu(c)>=c and |1−d|<=1, hence |mu T_mu|<=mu/c (and <=1 globally). Let E_hi=1_{c>=R^-1/4} and E_lo=1_{0<c<R^-1/4}, actual spectral projections commuting Γ and D. Then
  ||(mu T_mu)^k D^+ E_hi|| <= mu^k R^{(k+1)/4}=R^(-(k−1)/4).
Using ||C_F||_1<=CR³, the true high trace remainder is o(1) for fixed k>=17. Therefore on the named actual weak near-micro collar,
  B_F = (1/2)Tr(C_F (mu T_mu)^k D^+ E_lo Γ) + o(1),
with literal low-height remainder and exact zero excluded. Neither tail from actual far exterior nor flat/massive piece nor high nonzero height can obstruct local index partition under these actual hypotheses. The remaining trace is genuinely nonzero low heights of the original massless D, with collar commutator; it can still be order one or larger and is not paid by an operator norm small cutoff alone.

At near-micro R=beta^alpha, delta=beta^-p, choose 7alpha<p before actual delay to meet this stronger deterministic cap. No assertion such annulus occurs under p_* weighted sector, or that the low boundary trace is small enough to force J=nu. No use of positive residual mass inverse as physical substitute for D^+ at zero, and no score.

## Exact whole-height trace refinement (NP observation)

For any scalar function g(D) with g(0)=0, cyclic trace and ΓD=D*Γ give
  Tr(C_F g(D)Γ)=Tr(F g(D)(D−D*)Γ).
For each whole singular height E_c, Γ interchanges the conjugate nonreal eigenvalues d,dbar with |d|=c and Re d=c². Since F commutes Γ and E_c commutes Γ, conjugation by Γ in the trace shows the two chiral trace coefficients for the conjugate eigenspaces agree; equivalently replace h(D)=g(D)(D−D*) in this trace by (h(D)+h(D*))/2. For g=D^+, the GW identity dbar/d=2dbar−1 at d nonzero gives h(d)=2(1−dbar), so the exact real whole-height coefficient of B_F is
  B_F=sum_{0<c<1}(1−c²) Tr(F Γ E_c).
At c=1, D=1, commutator trace contribution vanishes; at c=0 already excluded. This means no inverse-mass amplification survives after taking the COMPLETE signed trace, though individual sub-block absolute bounds may lose it.

For the low remainder in the preceding decomposition take g=(mu T_mu)^k D^+ E_lo. On each nonzero low height the same trace average yields exact weight
  w_c=Re[(mu T_mu(d))^k (1−dbar)],
so
  B_F=sum_{0<c<R^-1/4} w_c Tr(F Γ E_c)+o(1),
  |w_c|<=1,
using |mu T_mu(d)|<=1 and |1−dbar|<=1. For nonnegative cutoff 0<=F<=1 the remaining absolute value is therefore at most Tr(F E_lo), since F and Γ commute and |Γ|=1 (or keep the signed local chirality sum for a sharper bound). This is the actual whole-height low local spectral mass criterion for the partition-index step, not an inverse product bound or a statement that the low modes are absent. A strict bound Tr(F E_lo)<4 with uniform spare on the p_* sector would suffice for the previous J=nu conclusion, but no such actual bound is proved; physical low modes can be present, and deterministically only the high part has just been eliminated on the named weak collar. No cutoff-dependent rank lower, no p_* occurrence, no score.
