# Actual hard2 scalar Schur and stationary curvature zero-read source

Scope: original literal hard2 conditional stationary map and normalized marked comparison in ACTUAL_HARD2_WEAK_CONDITIONAL_MEAN, ACTUAL_HARD2_CONDITIONAL_FORCE and ACTUAL_LITERAL_MASS_RATIO_AND_MARKED_PUSH. The actual root-fixed Haar quotient and true marginal gauge law are retained. This proves the exact flat effective kinetic read, local covariant stationary curvature factorization at weak coarse plaquettes (with finite-buffer controls), and a precise complete composite AP test-shift/fermion-difference split on the same coarse lattice. It does not identify the original native one-lattice Wilson action with the actual marginal or assert its downstream full zero-read bound, all external Z, or a target Ward score.

## 1. Actual scalar effective action versus the native bare action

For every coarse positive plaquette, its exact V holonomy is the ordered product of four transported fine unit plaquettes in the actual doubled rectangle. Thus its chord squared is <=4 times the sum of their squared chords. For a fixed plane, the tiles of these side2 rectangles at odd roots are disjoint (other transverse coordinates remain odd); each fine face occurs at most once in this selected set. Hence every fine field in the true hard2 fiber satisfies

    E(U) >= (1/4) E_coarse(V).

The actual block repetition field B(V) of the weak conditional proof satisfies E(B)=4 E_coarse(V). For the true stationary a*(V) on the admissible weak coarse domain, strict convexity to the chart origin gives E_*<=E(B). Thus (1/4)E_coarse<=E_*<=4 E_coarse on that domain. This is not equality of actions or conditional scalar densities. The actual marginal also has its verified determinant and cutoff/Haar corrections in ACTUAL_HARD2_CONDITIONAL_FORCE.

At the flat point write d_A for the fine curl on active variables and d_R for the fine curl of the block-repetition linear lift of coarse potentials v (within-cell zero, crossing-edge v). The actual linear energy is 1/2||d_A a+d_R v||². With Q=d_A^T d_A, the actual stationary response and effective quadratic kernel are

    a_*'(v) = -Q^-1 d_A^T d_R v,
    Q_eff = d_R^T (1-d_A Q^-1 d_A^T) d_R.

The linear bar lift of a coarse pure gradient is the fine gradient of the potential extended constantly per cell, so d_R annihilates such v. Coarse harmonic constant potentials also have curl zero under this lift. Thus the resulting effective kernel kills the actual gauge gradients and holonomy zero directions; the positive Q is the constrained *internal* Hessian, not a gap of the effective gauge or physical theory. Q_eff is exponentially local by the actual finite-range Q^-1 estimate; its quadratic energy is bounded above and below by the corresponding factors 4 and 1/4 of the coarse Maxwell quadratic energy by the same tile argument. Its constant affine curvature read is exactly the coarse Wilson kinetic coefficient: stationary fine curl is 1/4 coarse, there are 16 fine faces per plane/coarse physical volume, giving 16*(1/4)^2=1 in the energy. This compares the local flat kinetic reading, not an actually periodic nonzero uniform curvature or the entire nonlinear effective action.

## 2. Exponentially local flat stationary curvature row and exact factorization

On the infinite doubled flat lattice the active Q has a bounded l2 inverse by the same local filling argument for finitely supported arrays; its kernels decay exponentially by the same finite-range Neumann series. Translation by a whole coarse cell preserves the trees, crossing construction and flat source. The derivative at a fixed odd root of the stationary fine curvature is therefore a row A_ell acting on coarse stored positive link potentials, with uniform exponential decay in coarse distance. At flat the three color coordinates have identical independent rows. The row is gauge-invariant at the root (the output curvature transforms adjoint, whose derivative at zero curvature on a pure gauge is zero), so it annihilates coarse gradients. This also follows from the block lift of a gradient and the explicit a_*'(v).

A useful precise real-space factorization is obtained as follows. For each vertex x choose the signed canonical path from the root p to x (ascending coordinate directions, with the actual signed displacement). For a coarse potential v define its path sum Phi(x). For a stored positive edge ell=(x,i), the expression

    v_i(x) - [Phi(x+e_i)-Phi(x)]

is the line integral around canonical(p,x), e_i, and reverse canonical(p,x+e_i). Move the appended positive i step through the later directions, and cancel a preceding negative i step if necessary. Each interchange is exactly one signed oriented coarse plaquette curl, with basepoint moved as for the exact signed path convention. Number and extent of the faces are polynomial in 1+dist(p,x). Their sum is an integral of the coarse curl. This proof also covers paths crossing a sign of one coordinate and does not discard negatively oriented faces.

Applying the exponentially decaying row A to v-dPhi gives the same result as to v: its exact annihilation of gradients extends to polynomial-growth Phi by absolute summability and a compact cutoff limit. Consequently the flat stationary curvature derivative can be written

    F'_{*,p}(v) = sum_q sum_i<j B_p(q,ij) (d_coarse v)_ij(q),

with scalar B rows of exponential decay (decrease the available rate to pay the polynomial sizes of the actual path fillings). The identity holds for bounded or polynomial-growth v, not merely Fourier plane waves. The periodized finite flat kernel is the periodized infinite kernel, since the absolutely convergent sum of inverse Q translates solves the finite periodic inverse equation. For a contractible local test/tail the two kernels thus differ only by the exponentially small distant periodic images; no winding affine field is used.

The exact affine calculation of the earlier packet gives

    sum_q B_p(q,ij) = 1/4 times the selected fine output plane delta,

by testing constant coarse curvature in each plane (on the infinite affine polynomial source with the actual stationary uniqueness). This is the zero-momentum curvature reading and is exact in fundamental Pauli coordinates. It accounts for the true factor4, independently of the native T_a and fermion field-order normalizations.

## 3. Actual nonlinear weak-plaquette factorization with exterior untouched

Fix a contractible coarse cube around p, with radii 4R (R>=2 and e.g. 10R<N to avoid identification of opposite faces). Inside the cube gauge-fix the signed canonical tree rooted at p, keeping g(p)=1, and extend these gauges arbitrarily outside without changing the physical plaquette norms. Every stored link whose endpoints lie in this cube is then within C R² tau of1: compare the two actual canonical words with one extra step by signed adjacent interchanges/cancellation, using only plaquettes inside their bounding box. All exterior links may remain large and exterior holonomy is unrestricted. The stationary map is covariant under this root gauge choice by the previous uniqueness construction.

Make a temporary field V0 only by replacing the links with both endpoints in the radius3R interior cube by identity, leaving all other links *unchanged in this gauge*. Interpolate each replaced link along its small principal log, V_s=exp(s log V). Every affected face stays inside the radius4R gauge-fixed cube and has chord <=C R² tau along the entire interpolation; all other original faces are unchanged. Thus if C R² tau<=tau0, the *whole* interpolation remains in the domain of the actual stationary local Hessian proof. This is not an attempt to flatten the unknown exterior or to cut a nontrivial toron arbitrarily.

At V0 the reference fine block lift is identity on the inner fine cube. The original stationary gradient at relative a=0 is zero in that inner region (all its incident reference plaquettes are identity). In the actual nonlinear stationary equation write

    a*(V0) = - [ integral_0^1 H(s a*(V0),V0) ds ]^-1 g0(V0).

This averaged Hessian is finite range with the same uniform gap/upper bounds, so its inverse exponentially decays. Since g0 outside is O(R² tau) and inside exactly zero, the interior stationary relative field is bounded by C R² tau exp(-c dist_to_boundary). In particular F_*(V0) at p is bounded by this same tail. No outside strong-convexity assumption has entered.

The actual local first derivative at V0 is close to the finite-flat derivative for output p and a coarse link within radius R. To see it, use the exact implicit derivative with its local direct source, and the resolvent identity

    H(V0)^-1-Q_flat^-1 = H(V0)^-1 [Q_flat-H(V0)] Q_flat^-1.

Inside the buffer the reference V0 is identity and a*(V0) exponentially small, so true local Hessian entries and the nearby direct derivative source differ from flat by that tail (finite smooth path derivatives). Outside the buffer the entries are uniformly bounded, but any contraction to the center pays the exponential inverse tail. Summing these finite-range terms gives Ce^-cR (with a reduced rate to pay polynomial volumes). Actual derivative rows for coarse links farther than R are themselves exponentially small. Together with flat periodization this compares the whole relevant derivative row to the infinite polynomial flat row with summable tail Ce^-cR.

For the Taylor remainder a uniform *row sum* of second derivatives is needed, not merely a pointwise derivative. It follows directly by differentiating the actual stationary equation twice in the local coarse link coordinates. The first derivative a_l=-H^-1 r_l has exponential row and column bounds because r_l is supported near the finitely many crossing edges of l. The second satisfies

    H a_lm = -[ E_a,lm + E_aa,l a_m + E_aa,m a_l + E_aaa[a_l,a_m] ],

in the same fixed relative chart (E partials at a*, with chain terms indicated). The explicit terms are local in the link address, H^-1 has absolute row/column sums, and the last term has bounded local tensor incidences. Summing absolute contributions over l,m for each output edge gives a uniform constant: each first-derivative row sum is paid once, or twice in the last product. The curvature output is itself a smooth finite path of a* and V, so the same uniform second derivative row-sum bound applies to F_* at p. This argument stays at fixed derivative order and throughout the actual open weak-plaquette interpolation; no hard threshold is differentiated.

Write v_l=log V_l in the interior relative to V0=1 there, and zero outside. The local Taylor formula and the derivative comparison above now give

    F_{*,p}(V) = sum_l A_l v_l + O( R^4 tau^2 + R^2 tau e^-cR ).

This error includes F_*(V0), the buffer derivative tails and quadratic remainder with max|v_l|<=C R² tau. In the inner chart, actual coarse curvature differs from its linear curl of v by O(R^4 tau²); there all canonical transports from p are identity in the chosen gauge. The delayed row tails outside the inner region are paid by the exponential B kernel, actual coarse chord tau, and the bounded cut-log v. Restoring gauge covariance using the original signed canonical paths T_pq (for distant or wrapped q use its integer-lift path), one obtains the actual nonlinear expression

    F_{*,p}(V)=sum_q,ij B_p(q,ij) Ad_(T_pq(V)) F^coarse_ij(q)
                 + O(R^4 tau^2 + R^2 tau e^-cR).

The sum is indexed by infinite lifted coarse addresses with exponentially decaying coefficients and actual periodic transport, so the tails retain arbitrary winding instead of being equated with identity. Gauge matrices are in fundamental Pauli form and Ad transports the color vector; no separate factor is assigned to the fermion.

The coarse clover at p is the exact average of its four correctly oriented transported positive coarse faces (the negative-negative path chosen in ascending axes is allowed by the exact plaquette conjugacy identity). Subtract it from 4F_* using the exact row-sum normalization. This gives a sum of terms

    Btilde_p(q,ij) [ Ad_(T_pq(V)) F^coarse_ij(q) - F^coarse_ij(p) ]

plus the same error bound. Each such difference telescopes along its actual path into based covariant first differences: Ad_prefix [Ad_link F(next)-F(current)]. They have exponential coefficient/length moments. The resulting linear curvature source has exact zero constant reading, not a pointwise O(tau²) difference of rough fields.

On the genuine initial tau<=4t and the explicit additional port slow N>=log beta (see ACTUAL_INITIAL_SCHEDULE_SOURCE_CORRECTION), take R=c0 log beta with c0 small for the contractible chart. Then after multiplying by sqrt(beta) the local remainder is bounded by beta^-1/2+o plus beta^-c'+o. Under the actual normalized literal coefficient majorant and fixed degree, the auxiliary gamma can be chosen smaller as needed to pay these powers. Without a lower side/separation rate retain the explicit finite R tail rather than infer its vanishing. No assumption is made that the covariant first-difference part itself is O(a) as a quantum source.

## 4. Exact complete composite product difference on the actual coarse AP lattice

After the hard2 conditional integration both F^coarse and raw lambda live at the *same retained fermion sites*. For a path from p to q with actual color transport T and actual AP sign eps(p,q) (product of the original fermionic seam signs along that path), define S(x)=F^coarse(x).lambda_b(x). Then the following is exact, in the original Grassmann field order:

    (Ad_T F(q)-F(p)).lambda(p)
      = eps(p,q) S(q)-S(p)
        - (Ad_T F(q)).(eps(p,q) Ad_T lambda(q)-lambda(p)).

The Ad is the same orthogonal color representation on the two slots; eps is applied once to the odd slot, not to the gauge field. This is valid for any ordered path and across the actual AP seam. Unlike the raw fine-versus-clover difference, it is now a complete coarse composite difference plus a genuine covariant coarse gluino difference. The latter cannot be dropped.

For a path offset z in integer coarse coordinates, use the actual centered representative tilde p in (-N/2,N/2], Delta=d/N. The path sign is eps(p,z)=(-1)^(sum k_i), where k_i=(tilde p_i+z_i-tilde(p+z)_i)/N. This records exact crossings of the original opposite cut. For an odd smeared source the wrapped test is

    f_AP(p)=sum_n (-1)^(sum n_i) f(Delta tilde p+d n).

This is exactly the original SiteFields.smeared with parity -1 on that source. Reindex n to obtain

    eps(p,z) f_AP(p) = [f(.-Delta z)]_AP(p+z).

Thus in the first complete composite term, changing the finite sum variable from p to q=p+z gives the exact smeared field S(f(.-Delta z)-f), retaining the entire ordered outside word, normalization and Delta^4 sum. No spectator is moved. For each fixed smooth seminorm this difference is bounded by Delta |z| times a next-derivative seminorm. Exponential row moments pay |z|. To deduce smallness of the actual physical correlation requires the genuine uniform measured composite-test norm on separated supports. For shifts inside the separation room use that norm on the slightly shifted test; large offsets beyond room pay the actual exponential tail and raw coefficient minor/volume bounds when their rate is sufficient. The previous proven conditional transfer may be used for the stated bare scaled coefficients, with the same actual Pf ratios; it is not an automatic physical Z estimate.

The second term is a true coarse covariant gluino difference meeting the actual measured physical source. Its flat constant-spinor read is zero exactly on any fixed finite unwrapped path in the polynomial symbol: at V=1 the transported constant slot difference is zero, and at zero gauge curvature F itself is zero. In the leading constant-curvature one-slot reading, the F first variation multiplies that zero constant slot; a differentiated transport/end multiplies zero flat F. The combination therefore has exact P_(7/2) zero-read in the actual curvature-spin reading, with exponential path moments from the row. It carries one further coarse slot difference and belongs to the derivative/weight 9/2 type rather than an independent leading curvature--gluino normalization. To conclude the true renormalized coefficient vanishes needs the actual same-action marked low-read supplier (including lower leakage, spin projector and scalar/mixed terms); it is not enough to take a bare sup or one-step geometric power. The actual native donor Conservation/Columns argument is conditional on its source action and covariance, so the Schur/determinant/nonlinear marginal identified here must first be accommodated by that genuine bank. No full current Ward transfer is claimed solely by this product rule.

Independent verify_stationary_zero_read.py checks 9604 exact signed canonical path curl fillings and 1177 exact AP composite test shift identities on multiple even and odd mesh sides, including multiple period crossings. The weak nonlinear bounds use the actual stationary derivative proof, not a simulated fit.
