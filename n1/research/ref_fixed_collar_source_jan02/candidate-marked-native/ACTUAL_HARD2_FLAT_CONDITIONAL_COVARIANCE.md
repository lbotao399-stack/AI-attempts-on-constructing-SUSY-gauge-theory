# Exact hard2 flat conditional curvature covariance on the literal fine Wilson law

Scope: actual original Paper doubled gauge law conditioned continuously at the flat retained field V=fermionLinks=1, with its exact normalized Haar fiber and fixed original smooth cutoff. It proves a uniform local constrained gauge Hessian gap (not a physical mass gap), the leading conditional high-noise coefficient on the genuine initial even-period schedule, and decay of separated flat conditional curvature covariances. It does not estimate the full original V marginal, the retained physical current map, or a target Ward row. Pinned source 986dd35e0c0c930b90b0cd5886fb066ff7126be0: Paper/Functional, Target, Step02, Step03, and the Haar disintegration and conditional positive moment in ACTUAL_HARD2_CLOVER_AND_DONOR_RATIO.

## 1. Exact gauge fixing within the original hard2 fiber

On the 2N fine lattice, assign each coordinate of a fine site x its odd predecessor r_i (itself if odd, x_i-1 mod 2N if even). Thus x=r+b with b_i in {0,1}. Each odd root r corresponds to exactly 2^4 sites. In that cell fix a rooted tree, parent of a site with nonzero bits obtained by deleting its largest set bit. The tree path from r to x goes through its nonzero bits in ascending direction order.

Every first stored edge of a coarse pair is the single-bit tree edge starting at the odd root; the second edge is not a tree edge. It is fixed by the first and by the actual retained V. On the exact hard2 Haar fiber (V, first-pair links Q, unused links), use fine gauge transformations with root gauges g(r)=1, recursively g(y)=g(x) U(x,y) on the trees. This sets all 15 N^4 tree edges to identity, the first and second edge of each coarse pair becoming 1 and V respectively. It preserves V, since coarse endpoints have identity gauge; it preserves the original Wilson and cutoff weights; and F_p at each odd root itself is unchanged, not merely its norm. A simultaneous global root color rotation is a separate symmetry, not integrated as part of this fixing.

The Haar measure exactly splits: the tree links comprise 4 N^4 internal first-pair variables and 11 N^4 of the unused coordinates. The remaining 45 N^4 unused coordinates are transformed by left and right unitary multiplications determined by the tree links. Conditional on those tree links this is product Haar preserving, with inverse from the recorded tree transports. The forced second links are V after gauge fixing. Integrate the independent tree Haar, total mass one. The resulting original conditional gauge law at V=1 is on exactly 45 N^4 active SU2 matrices, all other stored fine links fixed1. This is an exact change of coordinates of the original normalized hard2 law, no new gauge distribution. The scalar gauge normalization is positive, and the literal free AP Pf depends only on V=1 and is nonzero on the actual even periods (as in the genuine free singular value bound in ACTUAL_CENTERED_VACUUM_CONTACT). Thus normalized conditional gauge moments on this fiber need no Pf factor.

## 2. Uniform nonlinear energy coercivity by local paths

For a positive active edge e=(x,i) let y=x+e_i. Compare two paths from r(x) to y.

* A is the tree path from r(x) to x followed by e.
* If b_i=0, B is the tree path from r(x) to y.
* If b_i=1, B is the coarse straight two-edge path from r(x) to r(x)+2e_i followed by the tree path in that next cell to y.

Each path is a monotone word in the same multiset of directions; length at most five. The only repetition is a possible second i step. The coarse path is identity because V=1, the tree paths are identity, so the two path holonomies are U_e and 1. Transform A into B by adjacent interchanges (e.g. scan B from left to right, moving the next direction to its required position). This takes at most 10 swaps of distinct adjacent directions; each interchange of paths differs by a single oriented fine plaquette conjugated by the prefix transport. Consequently

    ||U_e-1|| <= sum_{p in local filling(e)} ||P_p-1||.

This is the telescoping product inequality for unitary matrices, with inverse holonomies having the same chord. The same proof is valid across periodic wraps: direction words have equal endpoints modulo 2N and each swap is an actual stored periodic face. No global spanning-tree winding claim is used. At N>=2 all these local cells have distinct sites in each bounded edge direction needed; possible wrap only changes their representatives.

Every filling lies within a fixed-radius box of its actual root and uses at most 10 faces counted with multiplicity. Each stored fine face can occur in only a uniformly bounded number of these fillings, since a source root within that box is required and there are at most four stored edges per site. For example one can use the deliberately loose bound 10*4*11^4 on the total incidence of a face (every source e lies within coordinate distance 5 of it; 10 counts repeats). Cauchy-Schwarz of each sum, followed by this incidence bound, gives an absolute K (e.g. K=100*4*11^4) such that for all active fields and all N>=2

    sum_active ||U_e-1||^2 <= K sum_fine faces ||P_p-1||^2.

This is nonlinear and global on the specified V=1 conditional quotient. It does not follow for general V by ignoring its nontrivial root-to-root transporter; that path was identity precisely because V=1.

## 3. Actual flat conditional Hessian and its inverse

Write local coordinates U_e=exp(i a_e.Pauli) on active links, zero on fixed links. For a positive fine face p its linear curvature coefficient is the signed oriented curl ell_p a, exactly in the Paper real Pauli-coordinate convention. Differentiate the above local path relations or the uniform energy inequality at the all-identity field. The linear map d with rows ell_p has

    ||a||_2^2 <= K ||d a||_2^2.

Each face has at most four active edges and each stored edge belongs to six positive faces of the four-dimensional fine lattice, giving ||d a||_2^2 <=24 ||a||_2^2. The actual selected conditional flat quadratic form Q=d^T d on active edges (one scalar color coordinate) therefore satisfies 1/K <= Q <=24. The three colors have exactly the same Q and no cross terms. The source Wilson action is beta times E=beta sum_p(1-(tr P_p)/2), hence the conditional Gaussian precision is beta Q, without changing beta to a guessed coarse coupling.

Q has finite range in the fine edge graph, since two active edges can share a nonzero matrix entry only when incident to a common face. The inverse

    Q^-1 = (1/24) sum_{k>=0} (I-Q/24)^k

has ratio <=1-1/(24K), and entries vanish before a number of steps proportional to their fine periodic distance (each step moves by at most a fixed distance). Thus |ell_p Q^-1 ell_q^T| <= C exp(-c dist(p,q)), with positive absolute constants independent of N. This is a constraint on gauge fluctuations at one conditional hard2 step, not a mass gap of the physical theory.

For an odd-root positive face i<j, three of its stored edges are fixed: both first edges from the root and the j edge after i (the tree's ascending order). The remaining edge from r+e_j in direction i is a genuine unused non-tree variable. So the linear row ell_p has exactly one entry -1; its variance is bounded below by 1/24 since Q<=24. The exact checker independently verifies this orientation and all local filling identities for sides 4,6,8.

## 4. Genuine conditional small-field Gaussian comparison on the initial schedule

Let Mvol=N^4, n_act=45 Mvol, n_face=96 Mvol. The conditional law after the exact Haar change of variables is

    const^-1 product_p [c(P_p)/c(1)] exp[-beta E(U)] prod_active dHaar(U_e),

with E=sum_p ||P_p-1||²/2. The removed common factors are exactly c(1)^n_face and exp(beta n_face); neither depends on active links. This is the original IsCutoff, smooth as a function of the trace and positive near identity. No global lower or positive derivative of c is assumed. The actual positive conditional normalization and Pf independence were established in §1.

Use the principal SU2 exponential chart with |a_e|<pi (the excluded antipodal point has Haar measure zero). Chord=2 sin(|a_e|/2) >= (2/pi)|a_e| on that range. The nonlinear coercivity gives E>=c sum_e |a_e|². Put r=beta^-2/5 and let the strict chart core be max_e |a_e|<=r. Outside it, the action is at least c r². The cutoff ratio is bounded above on the entire compact SU2 group, so the unnormalized outside integral is at most exp(C Mvol-c beta r²). For a lower bound on the same true conditional denominator restrict each active |a_e|<=beta^-1/2. Then all face chords are <=4 beta^-1/2 and beta E<=C Mvol. Smoothness in trace gives log(c(P)/c(1))=O(||P-1||²) uniformly in that small neighborhood; thus this factor costs at worst exp(-C Mvol/beta). Product Haar chart volume has lower exp(-C Mvol log beta). This proves the actual normalized outside probability

    P_out <= exp(-c beta^1/5 + C Mvol(log beta+1)).

The genuine initial even-period AdmittedSeries from ACTUAL_CENTERED_VACUUM_CONTACT has log N=o(log beta), so Mvol is subpower in beta and this probability times any fixed power of beta tends to zero. The comparison does not assume a relation at arbitrary deeper scales.

On the strict core expand all four ordered matrix exponentials of each face. Uniformly there,

    F_p^a = ell_p a^a + O(r^2), 
    E = (1/2) sum_{p,a} |ell_p a^a|^2 + O(Mvol r^3).

The energy formula follows from the linear chord expansion and the exact SU2 chord identity; conjugated terms and noncommutativity first contribute degree two in the curvature, and the energy error is cubic. Haar density in these coordinates is fixed constant times (sin|a_e|/|a_e|)^2, whose log relative to its flat value is O(r^2). The total cutoff log error is O(Mvol r^2) by the same trace argument. With b_e=sqrt(beta) a_e, actual density relative to the Gaussian exp[-1/2 sum_a (b^a)^T Q b^a] on the core, up to its single normalization constant, therefore lies between exp(±C Mvol beta^-1/5). This error tends to zero on the stated schedule. The Gaussian outside max_e |b_e|>beta^1/10 has probability <= C Mvol exp(-c beta^1/5) from the uniform Q^-1 bound. Together with the actual outside probability this proves uniform relative density comparison on the strict core and total variation convergence of the scaled conditional law to the N-dependent Gaussian. This is not a pointwise change of an externally imposed soft cutoff.

For second moments retain both sources with their actual field coefficients: on the core sqrt(beta) F_p^a-(ell_p b^a) is uniformly O(beta^-3/10). Gaussian first/second moments of every ell_p b are uniformly bounded. The error in the core product expectation is therefore O(beta^-3/10+Mvol beta^-1/5); actual outside moments after multiplication by beta are bounded by beta P_out since |F_p^a|<=1, and Gaussian outside second moments by the Gaussian tail (Cauchy-Schwarz with uniform fourth moments). Uniformly in odd-root faces p,q and their color indices, the exact normalized conditional moment thus obeys

    beta E_g[F_p^a F_q^b | V=1]
       = delta_ab ell_p Q^-1 ell_q^T + o(1),

where the explicit o(1) is controlled by the above error terms on the actual initial schedule. The global color symmetry is exact; so the conditional mean of each F_p^a is exactly zero. For p=q the earlier conditional c0 satisfies beta c0 >=1/48 eventually, using the variance >=1/24. For distinct remote p,q the scaled conditional covariance is bounded by C exp(-c dist(p,q))+o(1). The exact local same-chiral two-mark conditional fermionic contact at V=1 from ACTUAL_HARD2_CLOVER_AND_DONOR_RATIO therefore has nonvanishing beta-scaled coefficient 3 beta c0 C_st in its original order, even as beta grows.

This is only the actual flat retained fiber. The original full V-marginal weight, arbitrary nonflat conditional means, their fine current transfer and physical external Z factors, and all deeper-scale limits remain outside the result. In particular no conclusion about a physical Ward limit or separated normalized high-noise cancellation on the full V measure is drawn solely from this conditional estimate. The actual tree path comparison suggests a local quotient at nonflat V as well, but its transported coarse path, true holonomy and conditional first moment must all be retained.

Independent exact integer replay verify_hard2_flat_conditional.py tests 15885 active-edge curl filling identities, exact counts and all odd-root face rows for fine sides 4,6,8. Tested maximum face incidence 8 and swaps 6 are not needed for the proof's conservative uniform constants. It does not use Monte Carlo or a fitted curvature covariance.
