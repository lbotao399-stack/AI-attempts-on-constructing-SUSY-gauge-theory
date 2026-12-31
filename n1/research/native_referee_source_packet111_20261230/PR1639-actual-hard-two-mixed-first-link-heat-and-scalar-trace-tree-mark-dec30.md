# Actual fixed-order mixed first-link heat and scalar trace marks on the hard-two lattice

Source: #2132 exact 2f4dee3667b65d0c9e67eb42c6f142d2535cffe9, auxiliary-heat-mark/ActualProjectedHeatMark.lean and auxiliary-local-heat actual H/regular source, with original GramHeat §1 extraction. This extends the first literal fine-link finite difference to any fixed positive number of distinct literal first fine links. No independent gauge samples are introduced.

## 1. Genuine physical simultaneous turns

Fix one actual doubled fine gauge U and distinct coarse oriented positive links e_i, i=1,...,m. Update precisely fineFirst(e_i) by left multiplication g_i. The original hard-two first/second link parity and injection imply all these updates affect distinct linked coarse transporters, never a second link belonging to another transporter. Denote the actual endpoint by U_S for subsets S. Under the explicit premise that all 2^m linked endpoints are regular, the actual Hermitian Wilson H_S, using the same AP seam and chart, has spectrum in [-13,-1/2] union [1/2,13]. One has exactly H_S=H_empty+sum_{i in S} V_i. This follows from the actual Wilson row, linear in each linked transporter and its adjoint, with the diagonal unchanged. Each V_i has both support legs within one hop of a_i=base(e_i), and entry l1 norm <=C ||Adj(g_i)-I||. The constant is uniform in volume, including n=2 repeated neighboring site pairs, because different link labels are retained separately. No admissible path between endpoints is required. This is a finite-difference estimate on the actual same raw history, not a derivative in freely independent constrained chart coordinates.

## 2. Uniform actual resolvent locality

Use two fixed positively oriented rectangles enclosing [-13,-1/2], [1/2,13], with real sides -14,-1/4 and 1/4,14 respectively, and imaginary sides +/-1. Every contour point has distance at least 1/4 from every endpoint spectrum. The inverse G_S(z)=(z-H_S)^(-1) has operator norm <=4. The actual H_S has finite range one and uniformly bounded absolute row and column sums B (fixed spin-color dimension and number of neighbors).

For any physical root q let D_q be the positive diagonal with entries exp(r d(p,q)) in the actual torus graph distance. The difference D_q H_S D_q^-1-H_S has absolute row and column sums <=B(exp(r)-1), because every nonzero matrix entry joins distance <=1. Choose r>0 with 4 B(exp(r)-1)<=1/2. The Neumann inverse gives ||D_q G_S D_q^-1||<=8. Thus |G_S(p,q)|<=8 exp(-r d(p,q)). The same argument applies to all four/all endpoints, not to an interpolated field. For s=r/2, the actual periodic ball count <=12(2R+1)^4 bounds both weighted row and column sums of G_S by a finite constant C_G uniform in volume and contour. Boundary AP and adjoint color signs have modulus one; no enlarged twisted volume is needed.

## 3. Exact mixed difference with a rooted connection

Define Delta_I F=sum_{S subset I}(-1)^(|I|-|S|)F(H_S). Resolvent identity gives G_{S+i}-G_S=G_{S+i} V_i G_S. Since V_i is independent of other turns, applying each of the remaining finite differences by telescoping the product produces exactly m! ordered terms, indexed by permutations pi of I. Each has m+1 resolvents evaluated at legitimate endpoint configurations, with a V_{pi(k)} between successive resolvents. Proof by induction: a new difference of the ordered product telescopes once per resolvent factor, leaves every V fixed, and inserts the new V in the unique chosen position; all m! possibilities occur. The endpoint configurations may vary with position; they are never replaced by a common chosen midpoint.

For each permutation define path length
D_pi(p,q)=d(p,a_pi(1))+sum_{k<m}d(a_pi(k),a_pi(k+1))+d(a_pi(m),q).
Since the support legs of every V_i are within one hop of its own root, D_pi is at most the sum of the m+1 resolvent segment lengths plus 2m. Sum the absolute entries of that ordered product weighted by exp(s D_pi). The end resolvent sums use weighted column and row bounds C_G, each internal segment uses the weighted entry bound <=C_G, and each V_i contributes precisely its complete finite entry l1 norm. Hence
  sum_{p,q} exp(s D_pi(p,q)) |ordered product(p,q)|
       <= exp(2ms) C_G^(m+1) product_i ||V_i||_entry1.
There is no volume factor; each V support is finite. This works also when roots coincide or are adjacent. For m=2 the root distance is paid at least once. More generally every path through all roots has length at least the minimum spanning tree length. The inequality remains true for the mixed sum after replacing D_pi by min_pi D_pi; alternatively retain the exact permutation decomposition for marked source routing.

## 4. Actual projected heat and real extracted trace

On these two contours choose analytic f(z) independently on the two connected domains. Functional calculus is exact:
  Delta_I f(H)= (2pi i)^-1 sum_contours integral f(z) Delta_I G(z) dz.
This uses only the finite spectral theorem and the preceding algebra, not an assumed holomorphic gauge contour.

For actual signed thermal tensors take f_+(z)=exp(-2uz) on the positive rectangle, zero on the negative; f_-(z)=exp(2uz) on the negative and zero on positive. Their sup norms are <=exp(-u/2), u>=0. Consequently the mixed difference of each actual Pi exp(-2u|H|) and (I-Pi) exp(-2u|H|) obeys the preceding connected root bound times C_m exp(-u/2). Multiplication by the actual fixed pairing J and adjoint reverse costs only a bounded same-site spin-color norm (and reverses the permutation order). This gives precisely the original creators Q T J and removers (Pi T J)*. There is no polynomial u loss and no interpolation derivative.

For the real extracted scalar s_u(H)=u Tr(H Pi), take f(z)=z on the positive domain and zero on the negative; its contour sup is uniformly bounded. Trace absolute value is bounded by the sum over p=q of the same entry bound. Thus, for m>=1,
  |Delta_I s_u(H)| <= C_m u exp(-s MST(a_i)) product_i ||Adj(g_i)-I||.
The same holds for u Tr|H| using f=+z or -z on respective domains. This is the actual gauge-dependent extracted scalar, not a pointwise reciprocal reweighting. In particular the two-root interaction between distinct local turns in this scalar is volume-independent, exponentially suppressed in their separation and quadratic in the two turn sizes.

## 5. Scope in the actual physical marked history

All evaluated U_S are turns of the same actual fine field, using the same literal first-link labels; no factorization of the gauge measure is used. The estimates are valid on the event of simultaneous true admitted linked endpoints, and can be inserted before the original owner integration, retaining all fixed local mark names and true selecting predicates. They supply finite fixed-order connected estimates for the actual unnormalized heat/excitation source and its extracted real scalar. The original finite-volume Gaussian/gauge history still needs the same actual source decomposition and ordinary selected-sector norm, and the heat family own coupling/mass fit and subsequent signed scalar subtraction must remain as in GramStep/GramTrajectory. These inequalities alone do not control changes of arbitrary hard repairs, derivatives of Borel selection, or exact normalization of normalized physical moments. No claim of uniformity in unbounded m; factorial-size fixed-order constant is explicit.