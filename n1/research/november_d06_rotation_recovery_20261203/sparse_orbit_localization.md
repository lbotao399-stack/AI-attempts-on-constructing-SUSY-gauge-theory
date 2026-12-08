# Sparse gauge-orbit observation, exact plaquette carrier and paid thick-collar terminal bracket

Issue #300 D06 / PR #303, original Wilson–Majorana only, human operator Renko6626. Input `b90a6ef8384677d98510849118c3caefad87ecbc`. Native Dot root; independent native Astra middle_locality (orbit channel expansion), neutral_source (sparse thick-collar construction); distinct algebra and scope review. No Codex. We remove a power-sized fraction of the observation variables, pay the conditional interior covariance at physical normalization, obtain the exact first nonzero gauge-invariant likelihood Gram and pay it on the joint physical-volume calendar. The remaining neutral scalar bracket is not proved small; no spin/source hierarchy or D06 completion.

## 1. Actual law and sparse separating observations

Keep the actual positive compressed law `mu_r` and compatible local sources of [compressed_gibbs_heatbath.md](compressed_gibbs_heatbath.md) (R78 blob 69cec95f49d52927e6a12e564e7cd27e2de68d43), on the admitted strict subpole Wilson mass strip and logarithmic calendar beta=4 log N/K, V=N^4, a=P/N. Original signed restoration uses the native PR53@548321c0d44bf166c895ad11d69bf25978425a54, critical_mass_subpole_signed_chessboard.md blob f2f17d338387bba7ef075c905fcffe116fae9151 (1)-(5), then R78; we never condition signed measures. Write q_x=q_{r,x}, f_x=q_x-Eq_x, bounded by C beta^2, with complete read radius R=Cr, r asymptotic to beta^2 log beta. Enlarge R to dominate the entire interaction diameter, source diameter and unit edge offsets. Fix the common selected mass for which 0<=C_hat(k)<=M=C beta^(15/16), C(h)=Cov(q_0,q_h) (R61/R78). Do not factor unrelated mass averages. R84 [center_quotient_covariant_transport.md](center_quotient_covariant_transport.md) blob cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9 gives actual fixed plaquette E(1-c_p)^2<=C beta^-2, c_p=Re U_p. All bounds below use those actual inputs, no independent weak-field prior.

Let T=floor(a^-1/2 beta^(-15/64-eta0)), eta0>0 fixed, the R61 near window. Choose integer ell=floor(T/beta^A), fixed A>1; ell is faster than every power of beta, ell<<T<<N. Partition each coordinate circle into ceil(N/ell) intervals of lengths between ell/2 and ell (integer rounding harmless). On their four-dimensional grid take a core H of all stored links with an endpoint within distance 3R of a cut hyperplane. Let the **observed** collar S be all links with an endpoint within distance w of cuts, w=ceil(B R log N), B sufficiently large numerical constant. Distances here may be periodic max-coordinate distances; graph-distance constants adjusted in R. H lies inside S with margin w-3R. Links outside H lie in rectangular cells of side at most ell, distinct cell link sets at distance >R. Every local action term and every q_x read meets at most one complement cell. The same holds for S. On each of the finite translated and proper hypercubic rotated grids, conditional on H (or S), the remaining cells factor exactly under the positive finite-range Gibbs density, also after arbitrary one-link likelihood factors. Each mark's conditional expectation depends only on held links in its own read or in the collar of its unique touched cell, contained within distance C ell of x. If no cell is touched, it is a held-coordinate function. This is exact conditional finite range, not unconditional mixing.

The stored-link count s=|S| obeys c V w/ell <= s <= C V w/ell for large N, by the union of coordinate strips (for the lower bound take a single direction). This remains true under the grid group average; choose one initial grid, all translates and proper hypercubic images have the same s. Each plaquette is included with the same probability theta=Pr_grid(p subset S); proper hypercubic rotations are transitive on unoriented planes, translations on anchors, and the trace is independent of orientation. Counting incidences gives theta<=Cs/V.

Given S, the residual C_res^grid(x,y)=E Cov(q_x,q_y|S) vanishes for d(x,y)>C ell by factorization and complete reads. It is PSD and <=C as quadratic forms by total covariance. Average the grid over translations and proper hypercube orientations. The residual is then a convolution with 0<=C_res_hat<=M. For its angular pairing insert a smooth radial cutoff identically one up to C ell, with support in a constant multiple of ell. The normalized Fourier l1 bound R61, using the proper hypercubic average of the compact smooth relative test psi with jets through order 3 zero, is <=C_F(a ell)^4. Hence
```
 |a^-2 sum_h C_res(h) psi_bar(ah)| <= C_F a^2 ell^4 M = O_F(beta^(-4eta0-4A)).
```
The complement covariance of E(q_x|S) is resolved by observing only S: J_e(t)=t U_e+W_e(t), e in S, independent real four-dimensional Brownian motions, fundamental unit quaternions. This is an auxiliary filtration of the actual law. E_t q_x -> E(q_x|S) in L2 (the hidden S is recovered from J/t). R85 [actual_noise_localization.md](actual_noise_localization.md) blob 5bfded6d3b6d93a0eddba199b4398323e53ac015 (1) gives the exact resolution
```
 C=C_res + C_S,[0,infinity),
 C_S,I(x,y)=E_grid E int_I sum_(e in S) chi_x(t,e) dot chi_y(t,e) dt,
 chi_x=Cov_t(q_x,U_e)=partial_(m_x) E_t U_e .             (1)
```
Posterior is the full mu_r with one-link likelihood factors on S, not a signed conditional law. Every interval kernel after grid averaging is convolution, PSD and <=C. All fixed polynomial engineering prices for original source restoration were paid before this experiment. The random grid is independent of the hidden field and noise and is known in each conditional experiment.

## 2. Exact low-noise gauge-invariant plaquette Gram

Work first on any deterministic S subset of links, s=|S|, with t small and z=s t^4<=c. Let lambda_t be the product-reference one-link noisy Haar output in R85; k(j,u)=e^(j dot u)/M_0(j), M_0(j)=int e^(j dot u) dHaar, delta k=k-1. All uniform R85 L^p (p<=4) bounds ||delta k||_p<=C_p sqrt(t), both reference and Haar means zero, hold on these links. For invariant real centered f,g in L2(mu_r) put L_f=E[f prod k], L_g similarly, ell_J=E prod k, d_J=ell_J-1, sigma_f=||f||_2. Then
```
 Cov(E_t f,E_t g)=int L_f L_g / ell_J d lambda_t^S.
```
Every nonempty subset expansion term with a leaf vanishes by a site Haar rotation, including orbit average for fixed U. Distinct subsets are orthogonal under product lambda_t. The graph is the original simple periodic nearest-neighbor graph with N even and N>4 on the compatible calendars, or its subgraph S. Each connected leafless nonempty set has at least four edges, and the four-edge sets are elementary plaquettes; for the six-edge remainder below assume N>=6. A five-edge connected leafless bipartite simple set is impossible: min degree two implies v<=5, v=5 would be a five-cycle, v<=4 allows at most four bipartite edges among four vertices. Rooted traversal counts at most s C^k connected sets of k edges. Disjoint-component unrestricted product counting gives total weight O(z) for nonempty leafless sets, O(z^2) for at least two components.

**Denominator retained with cubic cancellation.** R85 fourth-moment union count extends to signed source numerators:
```
 ||L_f||_4^4 <= C z^2 sigma_f^4,  ||d_J||_4^4 <= C z^2.
```
Indeed four nonempty leafless subsets appear in independent orbit replicas; any single-occurrence edge integrates to zero, with k union edges and n occurrences, n>=max(2k,16). At most 15^k assignments, uniform per-edge Holder moment and independent hidden replicas bound by C^k t^max(k,8) times (E|f|)^4. One connected component costs Cs t^8, >=2 costs Cz^2. No fourth moment of f assumed. Same uniform bound for the centered fixed-orbit likelihood of every U. Thus on B={ell_J<1/2}, lambda(B)<=Cz^2 and every orbit assigns output probability <=Cz^2 by Holder. Weighted Cauchy as R85 gives int_B L_f^2/ell_J<=Cz^2 sigma_f^2.

Use exact 1/ell_J=1-d_J+d_J^2/ell_J. The full reference cubic integral int L_f L_g d_J has three nonempty leafless contributing subsets; every union edge appears at least twice and n>=max(2k,12). At most 7^k assignments; same independent orbit estimate, connected union contributes Cs t^6, disconnected Cz^2. Hence its absolute value <=C sigma_f sigma_g(s t^6+z^2). For quadratic remainder on B^c, Holder with the above fourth moments costs Cz^2 sigma_f sigma_g. On B, |d_J|<=1, the weighted bad bounds and Cauchy cost the same, without dividing by a small deterministic lower bound. Consequently
```
 |Cov(E_t f,E_t g)-int L_f L_g d lambda^S|
       <= C sigma_f sigma_g [s t^6+z^2].                  (2)
```

**Elementary plaquette calculation.** Write T_j=|j|, n_j=j/T_j when nonzero. The one-link reference is radial, n_j Haar on S^3 independent of T_j. Put m(T)=M_0'(T)/M_0(T), with M_0 radial. The projection of delta k on angular degree one is k_1(j,u)=4 m(T_j) (n_j dot u), since int n_i n_j=delta_ij/4. The residual k_2=delta k-k_1 is perpendicular to constant and linear functions in n_j at each radius, also in u by the same spherical expression. Uniform ||k_2(.,u)||_2<=Ct: Taylor of k about j=0 gives k=1+j dot u+O(|j|^2 e^(2|j|)); projection kills the linear term and has L2 norm at most one (for fixed u). At a vertex of a cyclic plaquette with one k_1 incident and one k_2 incident, site Haar integration pairs a linear function of that site quaternion with a residual orthogonal to it (left/right multiplication/inversion are orthogonal). Thus every mixture of degree one and residual on the cycle vanishes before observation integration. The pure residual plaquette term has L2 <=Ct^4 sigma_f; moreover it is orthogonal to the pure degree-one term in observation at each radius. This controls its unweighted Gram by Cs t^8 sigma_f sigma_g.

Orient the four plaquette links cyclically, inverting both hidden quaternion and observed direction for a reversed stored link (orthogonal transformation). Conditional on the orbit of holonomy H, three successive edge quaternions u_1,u_2,u_3 are independent Haar, and E(u_4|u_1,u_2,u_3)=c_p (u_1u_2u_3)^-1 by the remaining uniform global conjugation. The conditional sampling identity follows by gauging three edges to identity, then taking four independent site gauges: the first three edge products and the base site gauge are independent Haar. Quaternion multiplication is real multilinear, dot(v,u)=Re(v conjugate(u)), and int u (n dot u)=n/4. It follows that
```
 int_orbit prod_i (n_i dot u_i)=4^-3 c_p Re(n_1 n_2 n_3 n_4)
```
(cyclic permutation of the real part is harmless). Multiplying by 4 m(T_i) each gives exactly 4 c_p prod_i m(T_i) Re(prod_i n_i). The product of four independent Haar unit quaternions is Haar, so E Re(prod_i n_i)^2=1/4. Its unweighted Gram over J equals
```
 A(t) Cov(f,c_p) Cov(g,c_p),  A(t)=4 (E_lambda m(|J|)^2)^4 .
```
Here m(T)=T/4+O(T^3) near zero from Haar second moment, |m|<=1, and reference |J| is bounded drift t plus Gaussian sqrt(t) scale, with E|J|^2=4t+t^2 and fourth moment O(t^2). Thus E m^2=t/4+O(t^2), A(t)=t^4/64+O(t^5), and 0<=A(t)<=Ct^4. No fixed-N asymptotic is substituted for a uniform bound. Non-plaquette connected subsets have at least six edges, costing Cs t^6, and disconnected ones Cz^2. Orthogonality across subsets plus (2) proves the actual uniform bilinear theorem
```
 Cov(E_t f,E_t g)=A(t) sum_(p subset S) Cov(f,c_p) Cov(g,c_p)+R_t(f,g),
 |R_t(f,g)| <= C sigma_f sigma_g(s t^6+(s t^4)^2).       (3)
```
For complex Fourier tests use Hermitian polarization or real/imaginary parts, with universal constant. Applying actual R84 E(1-c_p)^2<=C beta^-2 gives also
```
 Var(E_t f)<=C Var(f)[s t^4/beta^2+s t^6+(s t^4)^2].    (4)
```
One full extra beta^-1 over the R85 plaquette numerator, and no total-volume fourth moment of the source. This carrier is specific to gauge-invariant sources; it is not an estimate of its long covariance by locality.

## 3. Physical early-sector price, including the joint volume

For shifted/rotated grids let G(h)=sum over all plaquettes p Cov(q_0,c_p) Cov(q_h,c_p). Then (3) averaged gives C_S,[0,t](h)=A(t) theta G(h)+R_t(h). The error operator form bound relative to C is at most C[s t^6+(s t^4)^2]; translation average therefore |R_hat(k)|<=CM[s t^6+(s t^4)^2]. The R61 unit-normalized Fourier l1 of sampled test psi is bounded independent of a,P (fixed P or joint P grows). Choose any fixed eps>0 (e.g. eps=1/10), t_*=(a^(1+eps)/s)^(1/4), so z=a^(1+eps). At fixed P, s asymptotic to V poly(beta)/ell with ell~a^-1/2 beta^(-15/64-eta0-A); on the joint calendar s is larger. Hence a^-2 M z^2=M a^(2eps) and a^-2 M s t_*^6=a^-2 M z^(3/2)/sqrt(s) both tend to zero with a power (since s>=c a^-7/2 at fixed positive physical P, for large beta, and larger jointly). Thus at **either** calendar the entire early sector before t_* except the single explicit plaquette Gram vanishes at physical normalization.

On the joint calendar a=(36*3^n)^-1, N=36*3^(2n), P=3^n (hence V~a^-8, P~a^-1), the Gram itself is paid. Let c_i,x for the six oriented-plane traces. The 2x2 spectral covariance of the same actual law gives
```
 G_hat(k)=sum_i |Cov_hat(q,c_i)(k)|^2
        <= C_hat(k) sum_i Cov_hat(c_i,c_i)(k)
        <= M sum_i Cov_hat(c_i,c_i)(k).
 sum_k Cov_hat(c_i,c_i)(k)=V Var(c_i,0)<=CV/beta^2.
```
Here unnormalized DFT is used for covariance, and normalized DFT psi_check(k)=V^-1 sum_h psi_bar(ah)e^(-ikh) for test. Compact physical support gives sup|psi_check|<=C_F a^-4/V=C_F/P^4, no spectral concentration premise. Consequently
```
 |a^-2 A(t) theta sum_h G(h) psi_bar(ah)|
 <= C_F a^-2 A(t) theta M (a^-4/V) V/beta^2
 <= C_F a^-2 M (s t^4)/(beta^2 P^4).                      (5)
```
For z=a^(1+eps), this is O_F(M beta^-2 a^(3+eps)) jointly. At fixed P this estimate alone is not small; retain the explicit mixed Gram. On either calendar (4) also pays the entire early interval through t_b=(a^(2+eps) beta^2/(M s))^(1/4), because s grows polynomially, so the two other terms are lower order after a^-2 M. Relative to R85's t_-=(a^(2+eps) beta/(MV))^(1/4), t_b/t_-=(beta V/s)^(1/4) asymptotic to a^-1/8 times logarithmic powers. Relative to the old t_- the joint t_* buys an additional power (not a reparametrization of an observation on all fine links): the whole conditional interior covariance already vanishes physically. For no mass averaging beyond a common uniform M is this factorization asserted.

### Stronger joint payment by Bessel and all fixed-order bad-likelihood moments

The Gram restriction is informative even at fixed physical P, but the growing-volume test has an additional trace mechanism that pays **all** early chaos (not just the plaquette carrier). Fix any integer p>=2. For a fixed orbit U the 2p-th even moment of its centered S-likelihood obeys
```
 int |ell_U-1|^(2p) d lambda^S <= C_p z^p, z=s t^4<=c_p.  (6)
```
Expand into 2p independent orbit replicas, each a nonempty leafless set. A union edge appearing once cancels and n total occurrences of k distinct edges satisfy n>=max(2k,8p). The R85 moment estimate extends to any fixed p: ||delta k||_(2p)<=C_p sqrt(t) by the bounded drift plus Gaussian exponential moment. Thus each assignment (at most (2^(2p)-1)^k) has absolute price C_p^k t^max(k,4p). For c connected union components the rooted connected set count is <=s^c C^k times the number of compositions of k (absorbed into C_p^k); k>=4c. For c<=p, sum k<=4p using s^c t^(4p)<=z^p, and k>4p by a geometric series in C_p t. For c>p, sum k>=4c using the bound (C'_p z)^c, then sum c>p with z sufficiently small. This is uniform in U and s; no constants independent of p claimed. Jensen gives the same bound for ell_J-1. For B={ell_J<1/2} we have lambda(B)<=C_p z^p and uniform orbit output P_U(B)<=lambda(B)+||ell_U-1||_(2p) lambda(B)^(1-1/(2p))<=C_p z^p. Weighted Cauchy implies for all centered invariant f
```
 E_actual[|E_t f|^2 1_B] <= C_p z^p Var(f).              (7)
```

For the good part G=B^c, take normalized Fourier source f_k=V^-1/2 sum_x exp(ikx) f_x. The nonzero f_k/sqrt(C_hat(k)) form an orthonormal set in complex L2(mu_r) by translation invariance. Gauge invariance allows L_{f_k}=E[f_k(ell_U-1)] exactly. Bessel in that hidden Hilbert space, at each J, and 1/ell_J<=2 on G give
```
 sum_k E_actual[|E_t f_k|^2 1_G]
 <= 2 M int E_mu |ell_U-1|^2 d lambda^S <= C M z.        (8)
```
The last inequality is the R85 orbit second-moment connected-set count on S. The Gram matrix for either observation event is PSD and <=C; average each over the independent grid images, which restores translation/proper hypercubic invariance. Its Fourier eigenvalue sum equals the mode trace just bounded, even though an individual deterministic grid is not translation invariant. For B use (7) as a quadratic form bound; for G use (8) and the sup of the unit-normalized Fourier test. The resulting physical early estimate without selecting any carrier is
```
 |a^-2 sum_h C_S,[0,t](h) psi_bar(ah)|
 <= C_F a^-2 M [P^-4 z + C_p z^p].                       (9)
```
Here the bad term uses the bounded Fourier l1 of the fixed smooth test; the good term uses its sup <=C_F/P^4. On the joint sequence choose arbitrary fixed delta>0 and p integer with p delta>2, t_delta=(a^delta/s)^(1/4); then z=a^delta and (9) is O_F(M[a^(2+delta)+a^(p delta-2)]), all paid. In particular delta=1/2,p=6 gives physical error O(M a) and t_delta~a^2 up to logarithms, since s~a^(-15/2) polylog on the joint sequence. More generally exponent 15/8+delta/4, versus R85 ~5/2+eps/4. This is a real quantitative extension of the paid joint early interval. At fixed P the Bessel estimate alone does not pay the good term for such delta; (3)-(5) remain the precise carrier and early bound there. For mass averaging the same proof can be applied with the per-mass bound M_m from mass_selected_variance.md (2),(5) and E_m M_m<=C beta^(15/16); the plaquette moments are uniform in m. We state the main theorem at common selected mass.

## 4. Thick observed collar pays the terminal interval at poly(beta) observation time

A thin-only approach observing all separating S links but marginalizing their interiors produces an effective interaction degree of order ell^4; crude marginal Dobrushin would push the terminal time to an algebraic power of a^-1. Instead use the **inner core H** and the observation margin w. Fix t and J_S, on good observations min_(e in S)|J_e|>=t/2, whose complement has joint probability <=Cs exp(-ct), uniformly over hidden U for t>=1. The original prior one-link Lipschitz K_beta<=C[beta+r^2(1+log d)] and degree Delta<=CR^4 (R85 §4) apply on full links, with additional likelihood on S. For any noisy site in S the conditional TV influence coefficients for held exteriors in the complete fine interaction graph have row bound
```
 lambda(t)<=C K_beta Delta/sqrt(t)
```
for t>=C(1+K_beta^2), by R85 spherical IBP and interpolation. Rows for links outside S need no bound. Pick t_+=C{beta^2+(K_beta Delta R^4)^2+1}, so lambda(t)<=c_0 R^-4 (t_+/t)^(1/2) with c_0 small. This is still poly(beta).

Consider the effective core law on H under the partial posterior, integrating out every other link. Since H separates cells, the conditional density on one core link given all other H depends only on core links within spatial C ell (factorized cell partition factors + core terms). To compare the marginal one-core-link conditional at e when only held f changes, freeze all other core links, and use the fine-graph ball around e of spatial radius w/4 (all free coordinates there belong to S). Condition also on the exterior of this ball. For any two exterior assignments, coupled finite random scan of the free coordinates in this ball gives the R85 walk comparison; other held core coordinates are deleted from the walk, so the row bound on free noisy sites persists. A difference at f inside the ball costs <=lambda^j/(1-lambda), j=max(1,ceil(dist(e,f)/R)) up to fixed norm convention (R already dominates maximum graph step). All exterior differences cost <=lambda^L/(1-lambda), L=floor(w/(C R)) with absolute C, since any path to the ball exterior must have at least L steps. This includes f outside the ball. The conditional comparison holds uniformly over both exterior assignments, hence also over their two arbitrary, possibly different conditional exterior distributions (integrate the uniform TV bound). Thus the **effective core** one-link influence satisfies
```
 c^H_ef <= C[lambda(t)^j + lambda(t)^L] if d(e,f)<=C ell, zero otherwise.
```
For the exterior term count at most C ell^4 candidates. For the first term count at most C R^4(j+1)^4 links at distance jR, giving sum <=CR^4 lambda for lambda<=1/2. Choose B in w=ceil(B R log N) so L>=c B log N and C ell^4 2^-L <<1 uniformly. At t>=t_+ the row sum is then <=lambda_H(t)=(1/2)(t_+/t)^(1/2) (use L>=1 to pull out the common time factor). No pointwise convexity, smallness, or mixing of unobserved cell interiors. This is uniform on good partially observed J.

R85 finite walk/coupling on the true effective core law now gives covariance of bounded core marks with separated complete reads <=C||F||||G|||A_F| lambda_H(t)^D, where graph steps have spatial range C ell. For q_x and U_e under the full partial posterior, first condition on H. Whenever d(x,e)>C ell they cannot read the same complement cell; conditional covariance vanishes exactly. Their conditional means are bounded core marks supported within C ell of x and e. Hence |chi_x(t,e)|<=poly(N,beta) lambda_H(t)^floor((d(x,e)-C ell)/(C ell)) when well separated. At d(x,y)>=T, every e is distant >=d(x,y)/2 from x or y. Use that decay for one factor, uniform sup for the other. No separate 1/t smoothing needed: with D>=c T/ell-O(1)>2,
```
 int_(t_+)^infinity lambda_H(t)^D dt
      = t_+ 2^-D/(D/2-1).
```
Summing s terms and bad probabilities gives the true terminal far contribution bounded by poly(N,beta)[2^-D + exp(-ct_+)], superpolynomial because A>1, D>=c beta^A and t_+>=C beta^2. The near terminal pairing is paid exactly by PSD <=C, the R61 near test Fourier bound, O_F(beta^-4eta0). This establishes actual terminal localization on a **sparse thick collar**, at polylogarithmic time despite ell growing almost as a^-1/2.

## 5. Result and omissions

On the actual joint physical-volume sequence, (1)-(9) and Section 4 show the angular defect of the original two-mass H3 source after paid contacts and anchor cubature equals
```
 a^-2 sum_h C_S,[t_delta,t_+](h) psi_bar(ah)
 + O_F(a^2 beta^8 + beta^-4eta0 + beta^(-4eta0-4A))
 + O_F(M[a^(2+delta) + a^(p delta-2)]) + superpoly,
 z=s t_delta^4=a^delta, p delta>2.
```
At fixed P the corresponding surviving bracket starts at t_* rather than t_delta; keep A(t_*) theta G's angular pairing as an additional explicit term with early remainder O_F(M a^(2eps) + M a^-2 z_*^(3/2)/sqrt(s)), z_*=a^(1+eps). Alternatively start at t_b to pay the entire early part by (4) with error O_F(a^eps)+lower order. All neighborhoods, early Fourier bound and spectral comparison apply to common selected mass, original strict subpole, not tuned critical mass. The remaining bracket reads only s/V=O(w/ell)=a^1/2 polylog of the links; its conditional source responses are still actual nonlocal neutral responses, not small merely because few links are observed. It lacks the required signed far-angular or source-retained decay. In particular neither partial-tilt Dobrushin at large information time nor these exact early carrier prices prove prior mixing, an all-source common D10 hierarchy, or rotation recovery. No score change, G register item, or other route transfer.

Live check: main 1617836c3360bdd26a4ec40f516f9c2bcb6b3332, D06 Issue #300 Renko6626 open and PR #303 unchanged discussion. Donor PR #268 c57448774e3a477da40dfd975335bfdea64e696f adds overlap-only `x3_native_absolute_chart_rarity_local_vertices_2242.md`, blob 01aa9017f2b0eff869c3419f1c45a859c0d7f254: absolute Coulomb chart exponentially rare and local gapped Wilson-sign vertex convergence are on overlap route; reduced massless Green and soft legs still uncontrolled. No automatic Wilson–Majorana scalar transfer.
