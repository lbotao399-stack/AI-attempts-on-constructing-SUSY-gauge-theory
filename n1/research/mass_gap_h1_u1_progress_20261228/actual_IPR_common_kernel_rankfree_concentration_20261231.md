# Stronger rank-free adaptive constrained spatial concentration using squared IPR kernel envelope

New stronger necessary concentration theorem, same original positive fixed even old law F_I, m=a rho, actual Hermitian contraction C_I=mK_I Gamma. Uses accepted four fundamental phase commutator and local constrained inverse trace, no new phase source. Compare prior B7 L4/3 common-kernel rank-halving, which gave one power rho; raw l² density endpoint yields two powers with B0 (rather than B0^.5).

## 1. One common actual deterministic random envelope

For any subunit complex/spinor vector y, n_y(x)=||y_x||², and any unit h, Cauchy spatial kernel with w_phys=sum_mu |U_mu(x)-U_mu(y)|² gives
 |h† C_I y|²<= C ||n_y||_2 [a^-2 sqrt(log1/a) ∑_(x≠y) w_phys ||C_I(x,y)||HS² +∑_x ||C_I(x,x)||HS²].
Indeed sum n_h=1, sup_y Coulomb w^-1 counting l²<=Ca^-2 sqrt(log1/a) in fixed d4 periodic lattice (site diagonal excluded), and diagonal contribution uses ||y||∞²<=||n_y||_2 and ||h||=1. Define Q(U)=C a² times the bracket. Taking supremum h yields the deterministic ALL-VECTOR bound
 ||C_I y||² <= a^-2 ||n_y||_2 Q(U).
Actual same-law sources give
 E F_I Q<=P_N rho²:
offdiag E F ∑w||C_I||²<=P_N rho² from actual four phase K_I bound P/a² multiplied m²; diagonal E F ∑||C_I(x,x)||²<=P_N m² V via actual local inverse trace, and a² m² V~rho². Uniform constants, no chosen-vector probability union.

## 2. Trace concentration on EVERY adaptive occupied subspace

Let R_alpha=1_[alpha,1](|C_I|), alpha>0 fixed or residual-power. For every nonzero subprojection R'<=R_alpha of rank r', write n_R'(x)=Tr(P_x R'), sum_x n_R'=r'. At this field choose H(R')={x:n_R'(x)/r'>a^4 B0²}, with B0>=1 deterministic. Then |H|<=a^-4 B0^-2, i.e. physical volume fraction O(B0^-2), no rank dependence.

Take auxiliary Haar unit vector w in ran R' for this deterministic proof only (not gauge law), y=P_Hc w. For each site, standard complex sphere fourth moment gives E_w n_w(x)^2<=2[n_R'(x)/r']² (positive site compression trace). Thus
 E_w ||n_y||_2²<=C a^4 B0²
from pointwise outside H threshold and sum normalized density1; Jensen gives E_w||n_y||_2<=Ca² B0.
Since w belongs R_alpha, v=C_I^-1w on R_alpha has norm<=alpha^-1 and C_Iv=w. Exact ||y||²=<y,w>=<C_I y,v>, so
 ||y||⁴<=alpha^-2 ||C_I y||².
Average sphere and use §1:
 (Tr(R' P_Hc)/r')² <= E_w ||y||⁴ <=C alpha^-2 B0 Q(U).
This is a deterministic trace leakage fraction bound for EVERY R'<=R_alpha on the SAME history, independent of adaptive choice, no added expectation/union.

## 3. Rank-halving gives one adaptive common spatial support

Let q(U)=sqrt(C alpha^-2 B0 Q(U)). On event q<=eps²/2, maximal eigenvalue threshold eps² of R' P_Hc R' gives good spectral subspace G⊂R' on which ||P_Hc G||<=eps, and bad rank<=r'/2 by trace bound. Repeat on bad subprojection with its own H; every iteration uses SAME q bound from §2. In J<=1+log2(dim native)<=P log(1/a) steps all occupied range R_alpha decomposes into orthogonal good pieces. Let H_union union of their adaptive masks. Volume fraction<=C J B0^-2. For w=sum orthogonal w_j, ||P_Hunion^c w||<=eps sum||w_j||<=eps sqrt(J)||w||. Therefore whole occupied projection has operator leakage<=eps sqrt(J) to complement. No probabilistic union over ranks, dimensions, or adaptive masks.

Only bad event is common q>eps²/2, whose weighted mass by Markov and actual E F Q bound is
 E F_I 1_bad <=P_N alpha^-2 B0 eps^-4 rho².
Choose alpha=rho^eta, B0=rho^-b, eps=rho^e with fixed positive eta,b,e. Weighted bad exponent 2−2eta−b−4e. Against raw near-mass fractional cap P rho^(p−1), it vanishes whenever
 1+p−b−2eta−4e>0
and P_N,J residual-subpower. Thus b can approach 1+p while eta,e small, giving stronger adaptive spatial support fraction O(P_N rho^(2b)) than prior L4/3 proof (b<2p there). The leakage exponent still residual, not physical. This is a true rank-free necessary localization of constrained occupied space at residual mesoscopic spatial fractions; it does not produce subcritical physical supports, strong native one-sign mirror localization or sharp old-span height dephasing, nor prove actual class occurrence of compact defects. Same original law, no score.


Independent narrow peer acceptance of §§1–3 (B7/U13). Conditional physical/geometric source; no generic occurrence, mass gap, or canonically closed gate implied.
