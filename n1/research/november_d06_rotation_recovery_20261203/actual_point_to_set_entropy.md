# Actual boundary information area law and scalar point-to-set decay

D06 Issue #300 / PR #303, original Wilson–Majorana, human Renko6626. Input `170968f581652c487be95fafcd88aba15c97b0f2`. Native Dot root, native Astra point_to_set (independent entropy/geometry derivation and audit) and far_sources (far source analysis); distinct proof and finite review. No Codex. This proves a true point-to-set power bound and pointwise and squared-tail estimates for the **unobserved** original scalar covariance. The exponent is weaker than the physical angular requirement; no D06 closure.

## 1. Same positive original representative

Use the native strict subpole real mass interval and logarithmic calendar beta=4 log N/K, V=N^4, a=P/N (admitted fixed P or joint R75 sequence P~a^-1, N~a^-2). With [compressed_gibbs_heatbath.md](compressed_gibbs_heatbath.md), blob 69cec95f49d52927e6a12e564e7cd27e2de68d43 (R78), literal actual positive law
```
 mu_r(dU) ∝ exp[-beta E(U)+F_r(D_m(U))] dHaar^E,
 F_r=1/4 Tr P_r(D^*D),  F_d=1/4 Tr L_d(D^*D),
 d~beta³ logbeta, r~beta² logbeta,
 L_d(x)=log B_D²−sum_(j=1)^d(1−x/B_D²)^j/j.
```
Here E in the exponential is the original Wilson gauge action, and the stored-link product uses one SU(2) per oriented positive unit edge. B_D>sup||D_m|| fixed. The R78 uniform Chebyshev compression bound is |F_r−F_d|<=C V H_d exp(-r²/d)=superpoly in N (for every fixed polynomial price). It holds by spectral calculus on every matrix with norm <=B_D and dimension <=12V, regardless of gap. P_r bounded O(log d), and real polynomial read radius O(r). Define q_x=q_{r,x}=partial_(m_x) F_r, complete read within periodic lattice max-distance R=Cr (enlarge C for all offsets), sup q<=C beta². All fields real. This law preserves translation/proper-hypercubic invariance and actual signed source normalization with superpolynomial errors, by R78 and native PR53@548321c0d44bf166c895ad11d69bf25978425a54, critical_mass_subpole_signed_chessboard.md (1)-(5), blob f2f17d338387bba7ef075c905fcffe116fae9151. No conditioning of the signed law.

Use R87 [actual_scalar_source_entropy.md](actual_scalar_source_entropy.md), blob ef917c7b875f30f4472b435d31505faea48424c1 (4),(6),(7). For the actual compressed law, and actual fixed-tiling all-AP positive lift mu_l (native), both have all-profile real centered MGF for |h|_infty<=kappa/beta, hence
```
 ||E_nu q−E_mu q||_2² <=4 B[D(nu||mu)+eps].
```
For q_r the coefficient B'_m=C(d+1+A_m) averages O(beta³ logbeta) and at refined common selected mass has that bound; for q_l=.5tr G_xx of the actual native positive lift B_m=C(beta²+1+A_m) O(beta²) both selected and averaged. Intercepts eps superpoly. The source Hessian argument controls all deterministic h profiles in that amplitude, not just homogeneous shifts. At each m actual translation-invariant centered scalar C_m(h)=Cov_r(q_0,q_h) has Fourier covariance upper M_m from [mass_selected_variance.md](mass_selected_variance.md), blob 6e375e82bda22bd6461ccc709a09c4aae4006424 (2),(5) and R78 comparison: at refined selected m, M_m=O(beta^15/16); uniform mass average M=E_m M_m=O(beta^15/16). Do not multiply unrelated mass-average bounds. The lift and mu_r (at fixed uniform m) differ by superpoly TV, q_l and q_r agree superpoly on common native no-mark good event, polynomial sup on its complement of superpoly probability. All fixed polynomial costs are paid.

## 2. Boundary information: matrix rank cut and thin gauge separator

We improve the naive range-R surface cost (beta+r logbeta) b³ to a truly microscopic boundary cost **O(b³ logbeta)** on the actual mu_r. For any site subset A, assign a stored link to X if its stored base lies in A, otherwise Y; in all cases the link variable is the full fundamental quaternion. Let n_boundary count the sites on both sides within max-distance 2 of a nearest-neighbor crossing of A and its complement (empty for the trivial cut). A periodic cube of side b with b<=N/4 has n_boundary<=C b³. For arbitrary nontrivial shapes we use n_boundary instead of b³.

Let P_A and P_E be the spin-color site projections, E=A^c, and
```
 D_cut=P_A D P_A+P_E D P_E .
```
This is a matrix compression on the original field, not a different gauge ensemble or a fermion inverse. Both blocks have norm <=||D||, Q_cut=D_cut^*D_cut has spectrum in [0,B_D²]. The only omitted matrix entries are nearest hopping links crossing the cut; their rows are in the boundary layer. Consequently rank(D−D_cut)<=12 n_boundary, rank(Q−Q_cut)<=24 n_boundary by the exact expansion D^*(D−D_cut)+(D^*−D_cut^*)D_cut. For two selfadjoint matrices with difference of rank k, the eigenvalue counting functions differ pointwise by at most k (restrict any maximal spectral subspace to the kernel of their difference, dimension loss <=k; min-max in both directions). For any bounded nondecreasing scalar f on their common spectral interval, integrating the counting-function difference against df gives |Tr f(Q)−Tr f(Q_cut)|<=k osc f. Apply to increasing L_d, osc L_d=H_d=O(log d), then use the uniform R78 compression bound on both matrices. Thus on **every** field
```
 |F_r(D)−F_r(D_cut)| <= C n_boundary log d + superpoly.       (1)
```
There is no r factor multiplying the surface area, no spectral gap for the cut, and no assertion that P_r itself is monotone.

Use auxiliary positive probability rho ∝ exp[-beta E(U)+F_r(D_cut)] on the original links, keeping ALL Wilson plaquettes including crossing ones. The actual relative entropy D(mu_r||rho) = E_mu ΔF−log E_rho exp ΔF <=osc ΔF <=C n_boundary log d+superpoly by (1). The fermion part of rho is direct sum of two cut matrix trace functions, each using only links wholly within its site subset. In particular it separates X and Y. Let Z be the thin subset of X containing all its link coordinates appearing in plaquettes that also read Y; |Z|<=C n_boundary since each plaquette has unit extent and uses at most four links. Write X'=X\Z. Conditional on Z, rho makes X' and Y independent: internal Wilson terms belong to one side, and every crossing Wilson term reads only Z,Y. Chain rule for relative entropy (and conditional product decomposition) therefore gives
```
 I_mu(X';Y|Z)
 <= E_(mu_Z) D(mu_(X',Y|Z) || rho_(X'|Z)⊗rho_(Y|Z))
 <= D(mu_r||rho)
 <= C n_boundary log d + superpoly.                     (2)
```
All conditional quantities are ordinary probabilities on compact product spaces with smooth positive densities.

For I_mu(Z;Y), the actual original one-link conditional density has logarithmic Lipschitz constant K_beta<=C[beta+r²(1+log d)] from R85 [actual_noise_localization.md](actual_noise_localization.md) blob 5bfded6d3b6d93a0eddba199b4398323e53ac015 §4 (Wilson fixed read; trace derivative with endpoint rank and polynomial Markov, no rare inverse). A normalized density with K_beta-Lipschitz logarithm on unit S³ has sup<=C(1+K_beta)^3: at a maximum its values throughout a geodesic ball of radius 1/(1+K_beta) are at least e^-1 times the maximum, and Haar mass of that ball >=c(1+K_beta)^-3. This uniform bound in any held full exterior remains true for each coarser conditional by averaging. Chain the Z links one at a time conditional on Y; density relative to product Haar <=[C(1+K_beta)^3]^|Z|. Thus
```
 I_mu(Z;Y) <= E_Y D(mu_(Z|Y)||Haar^Z)
             <= C |Z| log(2+K_beta).
```
The first inequality is the KL chain splitting off the Z marginal. Combining via mutual information chain rule, log d and log(2+K_beta)=O(logbeta), yields the **sharp boundary information price**
```
 I_mu(U_X;U_Y) <= C n_boundary log(beta) + superpoly.     (3)
```
In particular periodic cubes give C b³ logbeta. Uniform in actual links, shape and mass in the strict window. The positive cut auxiliary is used only as an entropy reference; no mixing or replacement of the physical law, and no entropy of an unnormalized/signed distribution. The rank cut with all Wilson crossing terms retained is important: discarding the entire range-R log trace by local counting would cost O(r b³ logbeta), and dropping Wilson crossings naively would cost O(beta b³).

## 3. Interior source entropy and sharper lift coefficient without comparing exponential moments

Fix a cube B of b sites per side (integer, say b<=N/8 and b>=C R), X=links based in B, Y=all exterior links, K=core source sites at least R+2 from its boundary, |K|>=c b^4. Every q_r,x for x∈K is measurable in X. The R87 direct compressed MGF on these sources (set all other h zero) descends to the X marginal. Apply entropy (7) of R87 conditional on Y and integrate. It gives immediately
```
 sum_(x∈K) Var_mu(E[q_x|Y]) <=4 B'_m[I_mu(X;Y)+eps'_N].
```
We can improve B'_m to B_m with negligible errors despite q_l not having a complete finite read and its fixed tiling not translation invariant. This improvement uses ONLY a finite discretization of the compressed source vector and bounded expectation comparison. Do not transfer an extensive exponential moment by TV.

Let A be the vector of q_r,x, x∈K rounded with mesh delta=exp(-beta logbeta); use the same deterministic function of the hidden links in both positive laws. It has finite alphabet size with log|alphabet|<=C |K| beta logbeta, and is X-measurable. The joint (A,Y) laws under mu_l and mu_r differ by total variation <=epsilon_sp, superpoly by R78. For finite A and arbitrary continuous Y, mutual information is continuous at this precision:
```
 |I_l(A;Y)−I_r(A;Y)| <=2 epsilon_sp log|alphabet|+2 h_2(epsilon_sp).
```
To see this, express the two joint probabilities as (1−epsilon_sp) times their common normalized part plus epsilon_sp times their separate remainders (if the true variation is smaller use that value). For either mixture, conditional entropy H(A|Y) differs from the weighted average of its two components' conditional entropies by between 0 and binary flag entropy h_2. This is the conditional entropy chain rule with the binary mixture flag; every conditional entropy lies in [0,log|alphabet|]. The same holds for H(A). Subtract them, yielding the displayed bound. No discretization or density lower bound for Y. All such errors remain superpoly even after V factors or polynomial in N.

Under mu_l for each Y=y define a positive auxiliary law nu_y on full links by giving A the law P_l(A|Y=y) and then resampling links with the **unconditional mu_l conditional on A**. Precisely it has density P_l(A=a|y)/P_l(A=a) on each bin a of positive mass. Then D(nu_y||mu_l)=D(P_l(A|y)||P_l(A)), average I_l(A;Y). R87 lift source mean inequality (restrict coordinates K in the norm) gives
```
 E_y ||E_(nu_y) q_l,K−E_l q_l,K||² <=4 B_m[I_l(A;Y)+eps_N].
```
The difference E_(nu_y) q_l,K−E_l(A|Y=y)=E_l[E_l(q_l,K−A|A)|Y=y] has mean-square <=E_l||q_l,K−A||² by two conditional Jensens. This is superpoly: rounding error, R87 good-event equality and bad-event bound for both bounded marks, sum at most V coordinates. Centering reduces the variance of the difference. Therefore sum Var_l(E_l[A_x|Y]) <=C B_m[I_l(A;Y)+eps_N]+superpoly. For a bounded scalar f the exact variational identity E(E[f|Y])²=sup_{|g|<=||f||inf} E[2fg−g²] compares these projection variances between the two laws with polynomial sup and TV error. Sum all |K| and replace rounded A by q_r (bounded rounding). Since I_r(A;Y)<=I_r(X;Y) by data processing, (3) yields on the **actual** compressed law
```
 sum_(x∈K) Var_r(E[q_r,x|U_Y]) <= C B_m b³ logbeta + superpoly.    (4)
```
The B_m coefficient is O(beta²) at the refined selected mass and in the uniform per-mass average; product with TV error is harmless even for bad masses since A_m<=C V beta² (R87 §1). No locality assumption of q_l, no entropy transfer on arbitrary continuous alphabet with only TV, and no conditioning of a mass-mixture. This is an averaged **source** conditional response of the unobserved law, not a pointwise all-boundary estimate.

## 4. Actual point-to-set and distant even scalar covariance

Use periodic max-distance d_inf. For x let E_x(l) denote the sigma-field generated by stored links based outside the centered periodic max-distance ball of radius l. Define f_x=q_x-Eq_x and T_x(l)=E(f_x|E_x(l)). Translation invariance makes Var T_x(l)=v_m(l) independent of x. For each x∈K of B, the cube B lies inside the centered ball of radius 2b about x (shortest periodic distance). Therefore E_x(2b) is contained in sigma(U_Y), and conditional expectation as orthogonal projection implies v_m(2b)<=Var(E[q_x|U_Y]). Sum over the >=c b^4 core sites in (4):
```
 v_m(2b) <= C B_m logbeta/b + superpoly.                 (5)
```
For arbitrary l with C R<=l<=N/4, choose b=floor(l/2) (or smaller fixed fraction to ensure inclusive boundaries); monotonicity of v_m, (4), and integer rounding give C B_m logbeta/l. For smaller radii use the prior polynomial sup and enlarge the poly(beta) prefactor; we only claim the precise log prefactor for l≫R. This also bounds v_m(l) if l>N/4 by monotonicity at N/4. In particular at refined selected common subpole mass, and for E_m v_m(l) in the uniform mass average,
```
 v_selected(l), E_m v_m(l) <= C beta² logbeta/l + superpoly   (C R<=l<=N/4).
```
This is an actual **point-to-set** variance: all unobserved exterior variables, no additional noisy conditioning.

For h with d_inf(0,h)=d_h≫R, choose two centered balls of radius l=floor(d_h/5) about 0 and h. They are disjoint, complete mark reads contained, and their mutual separation exceeds complete interaction diameter R. The periodic shortest-distance geometry holds also when d_h near N/2 since each radius<=N/10. Conditional on the common exterior of these two balls, actual finite-range mu_r makes the two interiors independent (all factors either read one interior and held links or held links alone). Therefore by total covariance,
```
 C_m(h)=Cov(E[f_0|Y_common],E[f_h|Y_common]).
```
Common exterior is a sub-sigma-field of each ball's individual exterior, so Cauchy–Schwarz and (5) give
```
 |C_m(h)| <= C B_m logbeta/(1+d_h)+superpoly.            (6)
```
At selected common mass or for the absolute value of the per-mass average covariance this is O(beta² logbeta/(1+d_h)) for d_h≫R. It is a true prior correlation power decay on the actual scalar closed-word law. By R78 pair comparison it also applies to the scalar gauge covariance of the whole original positive tagged lift with superpoly error, not the full graded hierarchy nor a determinant one-body gap. Crossed direct fermion loop and contacts were paid separately in the existing H3 reduction.

## 5. Stronger far squared-tail and its physical limitations

Use the R78/R87 actual Fourier operator bound: for any deterministic vector v on sites, Var_mu(sum_y v_y f_y)<=M_m sum |v_y|². Fix l with C R<=l<=N/4. For y with d_inf(0,y)>l+R, f_y is measurable in E_0(l), hence C_m(y)=E[T_0(l) f_y]. The synthesis operator from vectors v to sum v_y f_y has L² norm <=sqrt(M_m); its adjoint gives
```
 sum_(d_inf(0,y)>l+R) |C_m(y)|² <= M_m v_m(l)
 <= C M_m B_m logbeta/l + superpoly.                    (7)
```
At selected mass M_m=O(beta^15/16), B_m=O(beta²); thus far squared-tail O(beta^(47/16) logbeta/l), not merely the full covariance spectral bound with no radius. The corresponding result for the **mass-averaged covariance kernel** Cbar(y)=E_m C_m(y) does NOT require E_m M_m B_m. On the direct-integral Hilbert space of per-mass centered L² probabilities, (7)'s dual proof applies to a deterministic vector v supported in far region:
```
 |sum_y v_y Cbar(y)|=|E_m <T_m,sum_y v_y f_m,y>|
 <= sqrt(E_m v_m(l)) sqrt(E_m M_m) ||v||_2.
```
Thus squared tail of Cbar is bounded by the product of the two actual average bounds, with the same beta^(47/16) prefactor; no bound claimed for E_m sum|C_m|². For a shell l<d_inf<=2l with l≫R, replace initial radius by l/2 and use shell size <=C l^4. The absolute shell sum is bounded by C beta^(47/32) sqrt(logbeta) l^(3/2) (plus paid superpoly), a half-power improvement over the raw L² spectral bound. Dyadic tail summation also gives finite weak weighted squared moments sum (1+d_inf)^alpha |C|² <=poly(beta)/(1−alpha) for fixed 0<alpha<1, with poly(beta) log N at alpha=1, after treating d<=C R by the raw spectral bound. No claim of angular regularity uniformly at the zero of physical momentum.

There is also a positive spectral approximation, stronger than a signed hard cutoff of C. For b≫R, partition each periodic coordinate into intervals of comparable lengths b/2..b and hold a grid S of base-link strips of width C R at the cuts. Distinct remaining interior cells are separated by >R. For core marks whose complete read is in one cell, (4) applies equally to these comparable rectangular cells by the boundary count and same finite-alphabet argument. Conditioning on S, a subset of that cell's exterior, only decreases the variance relative to conditioning on its entire exterior. Sum over O(V/b^4) cells. The remaining source anchors occupy O(V R/b) sites; bound their projection variances by M_m each. Conditional covariance of two marks given S vanishes if their complete reads meet no common interior cell, and hence vanishes for separation >Cb. Average a grid over all translations and proper-hypercubic rotations. Total covariance decomposes C=P_b+K_b, with P_b=E_grid E Cov(q|S) and K_b=E_grid Cov(E(q|S)); both PSD and invariant, P_b supported in periodic d<=Cb. In Fourier, P_b is a finite trigonometric polynomial, 0<=P_b_hat<=C_hat on the discrete grid, and
```
 V^-1 sum_k (C_hat-P_b_hat)(k)=Tr K_b/V
 <= C (B_m logbeta+R M_m)/b + superpoly,
 V^-1 sum_k |C_hat-P_b_hat|² <= M_m Tr K_b/V.
```
At selected mass this is O(poly(beta)/b); the same estimates hold for the averaged kernels using averages of B_m,M_m and the uniform bound M of the averaged covariance operator before taking the last inequality. This is a positive finite-support approximation of the scalar spectrum by the actual conditional-interior kernel, not an arbitrary Fourier truncation. It does not control low-momentum exceptional peaks where the physical test is concentrated.

The R61/H3 scalar physical rotation defect still has the a^-2 factor and requires much stronger signed annular cancellation (sufficient B_N(l)=O(poly(beta) l^(-2−eta))) or pointwise absolute C=O(poly(beta) d^(-6−eta)). This new pointwise d^-1 and squared-tail d^-1 are actual nonperturbative advances but DO NOT meet these requirements. A priori area law alone cannot multiply successive shell rates: the MGF is for the unconditioned source vector, not a uniform centered MGF for every held boundary. No conditional uniform mixing rate, gap, continuum limit or full D06 closure. Next seek genuinely scale-improving conditional source entropy or signed angular cancellation instead of assuming nested projections multiply. 

Live inputs main 1617836c3360bdd26a4ec40f516f9c2bcb6b3332, D06 Issue #300/PR #303 no comments. Donor PR #268 535c66d3c1f0c5f104777cbbd118804abebea827 adds overlap-only b02_native_guard_gap_obstruction_0042.md blob 99bc9db35643bea0657bb254bef0b7d0a75ddee4: fixed free and toron guard Schur gap upper O(1/R), O(tN/R); no probability or Wilson scalar supplier. No scores, G, other owners or other-route edits.
