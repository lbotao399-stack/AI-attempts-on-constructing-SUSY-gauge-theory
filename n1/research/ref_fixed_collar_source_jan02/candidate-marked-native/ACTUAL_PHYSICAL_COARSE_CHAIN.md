# Physical replica chain, exact flat projector jets and raw field mixed color contacts

Scope: explicit complete coarse-coordinate chain for the literal degree-one strength times the actual native K low row, through order two in reference Gaussian fluctuations; includes uniform fixed-stage local bounds of these reference coefficients under common source receipts, not the full interacting Ward derivative, normalized current, native replay, or score. Native source pin 986dd35e0c0c930b90b0cd5886fb066ff7126be0. Uses ACTUAL_NATIVE_MIXED_TRANSFER and ACTUAL_SELECTED_GAUSSIAN_CONTACT.

## 1. True selected physical coarse coordinate, including fine replica and coincident turns

Fix a bareStores flat germ, no frozen links, actual Forest F and original Choices k. At a positive active raw fine link e, the physical chart is exactly
```
U_e(a,V) = exp(colorMat(a_e)) replica(V)_e.
```
This is Shell.physical through Tree.Cut.drape and Haar.release, not a made-up affine profile. PCalc/Chart.replica assigns 1 on parent-equal links, otherwise V(parent(e.1),e.dir). All crossing bonds remain free by Distinct.retained_cross; bareStores has no chilled bonds. For a single actual coarse positive raw link c, define R(c) to be exactly those fine positive crossing bonds mapped to c by replica. Let b be its physical Pauli-orthonormal color coordinate d, i.e. V_c=exp(i b sigma_d). Transform the native real ColorIndex to Pauli directions using the actual orthogonal O of the previous note.

For a genuine smooth two-profile function such as K, its physical coarse derivative is the explicit coarse-link derivative plus sum over e' in R(c) of the fine-link directional derivative. Derivative with respect to an active fine a_e followed by this coarse perturbation is not a symmetric exponential coordinate turn on the same link: if e=e' in R(c), the fine link is exp(a X_a) exp(b X_d), X_c=i sigma_c. Writing L_q f(U)=d/dt f(exp(t X_q)U)|0 on that positive link, the mixed operator is L_d L_a f, since it reads f(exp(s X_a) exp(t X_d)U) in its stated order. For distinct links the operators commute. Trunk links cannot appear in R(c), and no derivative is introduced into a frozen field. The near-flat germ of exact knitHere makes seine=W on this whole finite-lattice chart as in the previous note; no extra graft derivative there. This is finite-lattice local in parameter space, not uniform global gauge-nearness.

For a literal actual path in native drag/track or in the raw plaquette, let its occurrences be ordered pairs (e_j,s_j), s_j=+1 for forward positive link, -1 for its inverse. Define two integer counts for fine labels e,e':
```
n_da = sum_(j<k, e_j=e', e_k=e) s_j s_k
       + 1_(e=e') number of inverse occurrences of e,
n_ad = sum_(j<k, e_j=e, e_k=e') s_j s_k
       + 1_(e=e') number of forward occurrences of e.
```
All equalities use the actual wrapped positive link address, including repeats/seams. The exact mixed derivative of the adjoint path product is n_ad G_a G_d+n_da G_d G_a with G_c=-2 epsilon_(i c j). For different links this is simply the ordered path product rule. For one coincident forward occurrence, exp(s G_a)exp(t G_d) contributes G_a G_d; for its inverse, exp(-t G_d)exp(-s G_a) contributes G_d G_a, with both minus signs canceling. Thus the contracted mixed row gives **+8 n_da delta_bd**. This fixes both the same-link order and sign independently of an arbitrary chart choice. AP spin/translation scalar factors remain in their original path weights; they do not affect these color contractions.

The raw fundamental plaquette formula is especially useful. In Paper.Step24.strength_smooth the strength is Tr(sigma_a U_p)/(2i). The actual fundamental generators obey X_c X_d=-delta_cd I - epsilon_(c d a) X_a, so for the above mixed path coefficient
```
partial_(e,c) partial_(replica e',d) F^a = (n_da - n_ad) epsilon_(c d a).
```
Contract this with a first fine derivative of the native row carrying G_c:
```
sum_(a,c) (n_da-n_ad) epsilon_(c d a) (G_c)_(a b)
 = 4(n_ad-n_da) delta_bd.
```
There is no 8 here: this is a raw fundamental field strength times one adjoint derivative. Both signs are needed; a single same positive raw link gives +4, a single same negative inverse gives -4. The coefficient is multiplied by the actual first stripped row derivative and actual selected covariance. This is the concrete mixed raw F component of the coarse replica chain, separate from the mixed row part.

The next raw third derivative needed for a quadratic fluctuation correction can be generated without trigonometric guesses. In an ordinary exponential chart at a positive raw link, expand exp(sum_j t_j X_j) in its Taylor series to total degree three, multiply by exp(b X_d) if that bond crosses the designated coarse replica link, and invert by reversing the two factors with their minus signs. For distinct active link labels use their actual positive address. For separate active labels at the same link (two colors), the Taylor coefficient in a single exponential is symmetrized, not the ordered L_dL_a rule for the replica factor. This computes all signed orientations/repetitions exactly from the original path. In the color-diagonal covariance contraction the two fluctuation colors coincide, c; three ordered fundamental generators then obey
```
sum_c X_c X_c X_d = -3 X_d,
sum_c X_d X_c X_c = -3 X_d,
sum_c X_c X_d X_c = +X_d.
```
So the raw degree-three coefficient projects to -3, -3, +1 times delta_(a d) with the respective actual signed path coefficients. No unmentioned cyclic rearrangement of the source field is used.

## 2. Actual fine/fine transfer part and finite projector jets

Use the exact A_u,T_u,C_u,B_u,H,X,hood of ACTUAL_NATIVE_MIXED_TRANSFER. For two independent fine derivatives f,g (the g link is now an actual e' in R(c)), B_u, hood remain fixed. Let H_f=sum_v B_v C'_v(f), H_g similarly. Denote by Z_(da) the coefficient of the reversed generator word G_d G_a in the actual mixed kernel jet Z_fg. These matrices are spatial/spin only; native path entries at flat are sums of these two color orders, and products, inverses, adjoints and convergent projector series preserve this property. The physical same-link mixed kernel uses the path rule in section 1, not a symmetric Lie-coordinate assumption.

By the ordered product and inverse differentiation,
```
partial_fg K_u =
 A_fg X B_u hood + A_f X_g B_u hood + A_g X_f B_u hood
 + A_u (X H_g X H_f X + X H_f X H_g X - X H_fg X) B_u hood.
```
After contraction of the left fine row color with fine fluctuation color a, the entire independent-fine/fine contribution (including both derivatives placed on one native factor) is delta_bd times
```
8 [ A_(da) X B_u - A_g X H_f X B_u
   + A_u X H_g X H_f X B_u - A_u X H_(da) X B_u ] hood.
```
Here H_(da)=sum_v B_v (C_v)_(da), and C_(da)=T_(da) A+T_g A_f+T A_(da), with the unreversed cross term T_f A_g removed by color contraction. A mixed adjoint in ticket's conjugate branch reverses word order; derivative of inverse uses the true H/T inverse rule, so these formulas are executable using both ordered coefficients rather than discarding one before taking adjoints. A second independent checker solves the actual-shaped fine/fine inverse coefficient arrays and verifies all six color/chirality contractions with arbitrary ordered second jets. This plus the independent-fine/coarse formula in ACTUAL_NATIVE_MIXED_TRANSFER, summed over the actual R(c), is the full physical coarse chain derivative of K_u at fixed chart coordinate a. Any explicit coarse dependence of other marked outer shear, scale or scalar source is still separate.

There is a useful exact simplification specific to this native regulator. Tulip/Guard.art_one proves on a flat odd-male M>1 branch that art=2P-1 and P is a projection. Thus write J=art(1), J^2=I, with J now a **spatial/spin involution** after stripping the flat color identity. The actual coarse upMale L M>1 for a nontrivial odd block L>=3, so its coarse projector is always this art case. The fine projector also uses this case when M>1; when M=1 it is dome and the original convergent projector series must be used, not the involution formula.

For a single tangent kernel derivative E carrying G_a,
```
partial projector(J)[E]=(E-J E J)/4.
```
This follows by expanding 1/2(1+H(H^2)^(-1/2)) at J^2=I on the actual sign-function branch. For the second physical jet of H, write E for first fine a derivative, F for other d derivative, W_da for the reversed mixed coefficient of H itself. The coefficient of G_d G_a in the mixed projector jet is exactly
```
(W_da-J W_da J)/4
 - J F E/4 - F (J E+E J)/4
 + 3 J (J F+F J)(J E+E J)/16.
```
Indeed H^2-I has first coefficients J E+E J and J F+F J and mixed reversed coefficient J W_da+W_da J+F E. The binomial expansion (1+Y)^(-1/2)=1-Y/2+3Y^2/8+... is exact through degree two. For skewE(false) take the negative of these derivatives. Native reserveP and pale in Guard (pale=star A(ice x)) provide the actual art kernel paths and reverse order, rather than a substituted filter. On the fine M=1 dome branch retain the derivative of the native convergent series through degree two, with the same exact path coefficients. The independent checker verifies both finite projector formulas directly by multiplying the dual coefficient arrays; it also checks 336 signed periodic-address path cases and all raw field mixed color contractions exactly.

## 3. Complete reference Taylor coefficient of this simple current component

Let h(a,b)=sum_a F^a(a,b) R_(a b_out)(a,b) for one actual field-strength component at its declared fine site, and one fixed output coarse K row after the fixed physical spin/color port. Here b denotes the coarse chart variable and b_out its fermion color index, not the same object. The declared gamma/spin/orientation sum commutes with these derivatives. For the actual selected reference cloud, a=m(b)+s z, z Gaussian covariance C(b), s=beta^(-1/2) at fixed stage beta. At b=0 and bareStores clear, m=0 and C=C_sp tensor identity as in the previous note. Actual m' and C' are:
```
m'=-P^T l'       (l=0 at flat),
P' column_i = -lift[(Gram restricted panel_i)^(-1)
                     (Gram' restricted panel_i)
                     (Gram restricted panel_i)^(-1) column_i],
C'=(P'+P'^T)/2.
```
The panel membership is fixed on this same analytic branch. Gram'=move'^T move+move^T move', l'=move^T source' since source=0; no Gram or window derivative is omitted. Both depend on the actual same signed finite-cut channel matrix, not on the full-tree ideal.

For fixed stage parameters the formal s^2 coefficient of the **reference** first coarse derivative E_{C(b)} h(m(b)+s z,b) at b=0 is
```
(1/2) sum_ij [ C'_ij h_ij + C_ij D h_ij ](0,0),
D=partial_b + sum_l m'_l partial_(a_l).
```
The zeroth coefficient is D h(0,0). This follows directly from centered Gaussian Taylor moments, and includes the shift derivative, rather than treating b solely in an independent coarse profile. It is a Taylor coefficient in the auxiliary width s with fixed stage ingredients, not a uniform asymptotic remainder when stage inputs vary.

At flat F=0, and componentwise
```
h_ij = F_ij R+F_i R_j+F_j R_i,
D h_ij = (D F_ij) R + F_ij D R
       +(D F_i) R_j+F_i D R_j
       +(D F_j) R_i+F_j D R_i
       +(D F) R_ij.
```
Under C (not C') the F_ij D R term vanishes by diagonal fluctuation colors and antisymmetric rank-three raw F_ij. D F_i and D R_j are the actual physical mixed chains, including the mean-direction derivative (same-exponential symmetric coordinate rule), calculated above. D F_ij uses the raw triple word rule; D F uses literal raw linear curvature. The C' expression retains all terms including F_ij R, since an offdiagonal color derivative of C is not a diagonal covariance. These formulas enumerate the complete reference s^2 derivative of the stated simple current row, not merely the earlier independent-profile component.

## 4. Uniform local reference bound on the actual eligible fixed stage

Use the same true native Tax radii already selected within the common Save receipts (ACTUAL_CROWN_WEIGHTED), fixed L,j and sufficiently large original side, and the actual flat bareStores Cert P K S T x. Chosen.opaqueCost gives Pours Gram with uniform exponential rate, positive active precision gap eta and fog positive, plus actual window difference Pours(fog-Gram^-1) at unweighted row/column cost E exp(-b radiusB/60). Windows.provides and Revenue.per provide uniform absolute row/column of the actual Gram inverse, hence also of fog by this actual difference. This is a finite active coordinate precision bound, not physical mass gap.

The actual higher derivatives of K have a useful absolute local bound. Each same Crown witness from Peaks.Pan and CF/Drapes/Camp decomposes the row into holomorphic Suite terms on legal G e, with Ledger sum of exp(a |S|) fee(S;i,j). The holomorphic condition is badge Looks (Drapes/Open). A raw positive link variable of a Suite enters only if it belongs to leaks S on the fine profile, or leaks(cloudG G S) on the coarse profile (Peaks.Guide.deal, Tulip.Lens.fare, Expo.variation). If absent, its variation at any legal pair is exactly zero. Mural.leak_size gives at most 4|S| fine links; coarse cloudG has cardinal at most |S| because its embed is injective. The actual replica chain into fine links adds at most one coarse-parent direction per involved fine link. Thus the number of active or coarse link-color coordinate choices influencing a Suite is <= a fixed constant times |S|. No need for a global all-link probability.

For any fixed number k of such coordinate insertions, complexify the declared honest group paths in the profile directly: exp(z X) and its opposite exp(-z X) on fundamental and exp(z G), exp(-z G) on adjoint, with the product order of the actual chart. At fixed sufficiently small polydisk radius r, all profiles lie inside the original legal open set using the flat pair as witness, uniformly in volume; each affected raw link has at most k factors. Suite fuel gives holomorphy along complex lines, and finite separate-variable holomorphy gives the iterated Cauchy formula. Its exact bound is at most k! r^-k times the original entry fee, and zero for an absent coordinate. Therefore after summing differentiated link choices and output row, the extra factor is <=C_k |S|^k; it is paid by the original positive rent exp(a |S|), since sup_{n>=0} n^k exp(-a n) is finite. This supplies a uniform absolute row sum for every fixed derivative order used here at the flat source, including the replica chain and coincident derivatives. No replacement of true K or increased stage radius. The raw strength has only its four positive raw plaquette links, so its finite derivatives have uniform counting bounds independently.

For actual C' and m', CF/Newt/Vist.gallery bounds derivative of gall=P^T in the native coarse counting chart under its Estimate; CF/Newt/Stage obtains the actual uniform eligible Allows n bounds on that same flat bareStores source and Cert. Reindex pageX/visitX is the exact active equivalence. C'=(P'+P'^T)/2 consequently has each entry uniformly bounded; use no unproved column-sum derivative. CF/Newt/Dawn.month supplies the actual uniform derivative bound on budX=visitX forecast, and PhysicalNext/Heir/Dissent identifies forecast with meanLog on the exact bareStores, empty frozen chart. This gives uniform entry/sup norm for m' on a unit coarse coordinate (the real physical native-to-Pauli change has fixed dimensional cost). The C' entry bound, m' sup bound, true C row bound and absolute derivative sums of h give a uniform fixed-stage, fixed-fine-anchor row bound for the displayed reference s^2 coefficient; the corresponding term is O(beta^-1). This does not give an integrated over x one-hit derivative bound without further decay of the selected C',m' in the coarse hit address, nor a cumulative all-depth normalized physical bound.

## 5. What remains in the physical current

The actual dyad is reweighted by exact p exp[-beta residual + adjustment]. The scalar and interacting marked coefficients are not constant. The actual reference H multiplier contains the quadratic adjustment; the residual can have a nonzero Hessian at flat (finite path-cut and selected-channel differences), so it is not valid to treat its beta coefficient as a uniformly negligible Taylor perturbation. The complete undivided physical derivative is the one in ACTUAL_SELECTED_GAUSSIAN_CONTACT: differentiate physical p exp[-beta(residual+guide)] with the actual insertion and outer factors, including p', beta residual', beta guide', geometric branch surfaces and the derivative of the full mark. At zeros no logarithmic division and at chart interfaces no dropped flux. Its normalized form requires the same actual full partition/current normalization. The rank-three color zero at flat removes the zeroth one-adjoint coefficient and hence its scalar quotient derivative, not the genuine rank-four numerator derivative. The uniform reference beta^-1 component above neither cancels nor controls that full physical derivative without its true score/contact terms. No quantum Ward closure, no physical mass gap, and no score claim.
