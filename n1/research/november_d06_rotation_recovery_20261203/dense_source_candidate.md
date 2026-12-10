# Two Haar integrations extract the actual squared hopping polarization from the full neutral D covariance

D06 (Issue #300 / PR #303), original Wilson–Majorana all-AP, R111 input head d79e73b39f650cbbad1223400788c7324e028833. Human operator Renko6626, native Astra lane, no Codex. Use R110's compatible strict negative-mass calendar, K_cal=1, β=4 log N, and the same positive compressed gauge-history law μ. R78 §2 blob 69cec95f49d52927e6a12e564e7cd27e2de68d43 controls the compatible **first and second** affine source jets, not just the partition value. Retain the original local D of R103 eb8f3aef85af1363610908d9365fc2a56f869625 including its contracted quartic. No change to H3, D06 score or grading. This controls a new microscopic/mesoscopic raw neutral Mark correlation, rather than assuming that the far conditional force means mix at the physical normalization.

**Statement.** Let two distinct stored positive oriented edges e,f share no plaquette; let r be minimum periodic graph distance between their endpoints. Uniformly in N, masses in the stated strict strip, and e,f,
```
 Cov_mu(D_e,D_f) = E_mu ||K_ef||_F²
                   + O(β^-1/2 (1+r)^-6 + β^-1),                 (1)
 |Cov_mu(D_e,D_f)| ≤ C [(1+r)^-12 + β^-1].                    (2)
```
Here K_jk = X_f^k j_ej = X_e^j j_fk is a true mixed source jet of this positive Gibbs representative. It is real; the scalar in (1) is invariant under independent adjoint rotations of the two generator frames. The error need not be positive. For two *fixed* such edges (take N→∞ first), the left side has the explicit limit ||K_ef,free(0)||_F², where
```
 K_jk,free(0) = (1/2) Re Tr[ G0 · (X_f^k H_f)_0 · G0 · (X_e^j H_e)_0 ].
```
G0 here is massless infinite-volume **lattice** Wilson, used only in finite endpoint blocks; no unbounded full inverse placed in a trace without the finite-rank insertions. This limiting kernel is O((1+r)^-12); reflections/trace averaging over the finite incident directions preserve that upper bound. There is no asserted nonzero limit in every direction. The finite-cutoff (2) is a real bound even at r increasing with N, but the displayed power dominates the bound only up to scale β^(1/12) and is not a relative asymptotic. It is not the physical source–source kernel.

### The exact identity

In L = log w = -βE+F_r(D) (normalizing constant immaterial), put V_e=Σ_j j_ej X_e^j, S_e=div_μ V_e. In particular E S_e=0, and the exact adjoint Casimir on a single link gives D_e=-2 b_e-S_e with b_e=F'_r[H_e]. For any bounded smooth local test B on the finite compact configuration space, E S_e B = - E V_e B. The following removes all third derivatives without setting any score to zero pointwise. For X=X_e^j and Y=X_f^k one has [X,Y]=0 (distinct independent Haar factors; no commutation of different generators at one edge). Set p=j_ej, q=j_fk. Then
```
 E[(Xp+p XL)(Yq+q YL)]
   = -E[p (YXq + (Xq)YL + q XYL)]
   =  E[(Yp)(Xq) - pq XYL].
```
The second equality integrates the f derivative of p Xq against its *full* density. Since the two links share no plaquette, XY E=0, while XF_r=-p and YF_r=-q give XY L=-Xq=-Yp. In particular on all configurations, not just invertible ones, the last term inside this expectation equals +pq K_jk. Thus
```
 Cov(D_e,D_f) = 4 Cov(b_e,b_f) -2 E[V_e b_f + V_f b_e]
                + E||K_ef||_F² + E Σ_jk j_ej j_fk K_jk.             (3)
```
For a shared plaquette do not drop its term +β E Σ pq XY E; neither a diagonal/same-edge identity nor commutation within SU(2) is being used. Formula (3) is not a free Gaussian substitution.

### Actual same-history input bounds

On the common Γ use native G=D^-1 with *these same* AP signs and the compatible R78 sup jet comparison (sp = smaller than every fixed polynomial price N^-1). On Γ the ordinary inverse is the unalarmed lifted one; B2 of subpole_bare_scalar_angles.md gives ||G_uv|| ≤C exp(-c d(u,v)/β), uniformly for all pairs. This is a fieldwise block estimate, not the O(β) global inverse norm; the uniform bound C will be needed to estimate a fourth moment with only a small second moment. Off Γ only the well-defined smooth compressed marks/jets with their fixed polynomial β bounds are read; their squared/fourth fixed-order costs times μ(Γ^c) remain sp. No native log at Pf=0.

* Fixed edge: R110 current-thermal §1 gives ||j_e||₂ ≤ C β^-1/2. Its *untraced two-endpoint* Green-block comparison in the e-rooted tree also gives ||b_e-b_e,flat||₂ ≤ C β^-1/2: e is flattened, H_e is then the bounded **fixed** spin-direction hopping, and its free trace need not vanish (subtract that actual finite-m finite-AP constant). The HS times fixed-rank trace bound follows by polarization against matrix units in (1) of that note. Equivalently apply the rooted column comparison at the two adjacent endpoints, aligning the finite additional loop. Thus |Cov(b_e,b_f)| ≤ Cβ^-1.
* Cross edges: writing B_e=X_e^j H_e, B_f=X_f^k H_f, the mixed jet on Γ is K_jk=(1/2)ReTr[G B_f G B_e]+sp; indeed X_fD=-B_f, X_fB_e=0 so X_fG=G B_f G. Likewise X_e^j b_f=(1/2)ReTr[G B_e G H_f]+sp. Both are bounded by C Z_ef²+sp on Γ, where Z is the maximum norm (include reverse directions) of finitely many cross-endpoint blocks; the rank is fixed and the hopping norms are uniformly bounded. R99 full_mass_candidate.md §1, original good-set rooted arbitrary-row estimate (3), blob 39cc3d2109dcb5b1c43fcf38fe2fdc55c2843d4d, gives ||1_Γ ||G'_uv-G0_uv|| ||₂≤C β^-1/2 **uniformly** in each row/column. Here G' uses a tree rooted at v; the block norm of G is invariant so no unrelated rooted matrices are multiplied. R93 97e38095f5fa689a67004e551421ca3c2316e42f gives free norm O((1+r)^-3). For each block let ε be its gated rooted difference in norm, bounded deterministically by C on Γ by B2 and the free bound. Then E ε⁴ ≤ C² E ε² ≤ C/β. Consequently, by (u+v)^4≤8(u^4+v^4) and the finite maximum,
```
 E[1_Γ Z⁴] ≤ C[(1+r)^-12+β^-1],
 ||K||₂ + ||X_e b_f||₂ + ||X_f b_e||₂ ≤ C[(1+r)^-6+β^-1/2].
```
Also K is O(1) pointwise on Γ. Hence the last term in (3) is O(β^-1) by actual same-law Cauchy on the two j marks and the bad-set budget, and the V b terms are O(β^-1/2((1+r)^-6+β^-1/2)). This proves (1), then (2) by absorption. No independence of gauge and hopping currents, no four-point Wick rule for interacting fields, no unprotected determinant quotients.

### The fixed-offset value and the conditional boundary

For fixed e,f compare in one common root frame on a finite box in a lift not crossing the moving seam. For a column at v, passage from its own rooted R99 comparison to that common frame changes the conjugating transports between the fixed endpoints by a finite contractible loop after factoring out the common endpoint rotation at v. The free blocks are color identity, so the common conjugation cancels. Each such loop differs from I in L² by O_{e,f}(β^-1/2) by the fixed-chart R94 plaquette-moment and triangle argument. Both hopping insertions transform as matrices *after* differentiation, with the generator bases at their two anchors transported orthogonally; the Frobenius norm is invariant. In the common chart those transported-basis insertions differ from their fixed-generator identity-link counterparts by O_{e,f}(β^-1/2) in L². Expanded finite products on Γ have uniformly bounded factors (B2). Thus E||K||² converges to the finite-m free squared norm up to o(1); the R99 fixed-offset Fourier comparison (ordinary 4D AP mesh, m→0) gives the displayed massless lattice value. No common tree uniform in r has been invoked for that limit.

For the R110 multigrid shielding projector P_x onto the actual fine grid collar and **all** retained V, its cell-local conditional law applies to D precisely as it did to f. For d∞(x,y)>C b the other D mark and the other projected mark are measurable in the full exterior at x (and conversely), so the twice-exterior expectation gives exact Cov(P_x d_x,P_y d_y)=Cov(d_x,d_y) for d the centered incident-edge average/sum. The fine marginal of μK is exactly μ. Thus (2) also gives a far pointwise bound for these particular full predictors, **not** the microscopic fixed-r raw limit for growing-cell predictors, and not a uniform conditional covariance bound at specified realizations of V. At physical r~1/a the mixed K and Vb terms are sp by B2 on Γ and the exceptional budget (indeed strictly zero once the compressed action reads do not overlap). Equation (3) returns 4 Cov(b_e,b_f), not a paid tail. For the scalar sum the R103 equation of motion identifies this residual with 4 A² Cov(q_x,q_y)+sp after centering. Its known R96 pointwise β^-11/10 variance bound already beats the β^-1 floor in (2) there. A uniform additive β^-1 at physical scales cannot pay a^-2 times the 4D lattice sum. No claim on H3, tuned mass, or a new G.

**Checks.** DenseSource111.lean: six exact finite algebraic statements, not a Gibbs/continuum formalization. verify_dense_source111.py: two truly interacting rational densities with vanishing boundary currents check the two IBPs and the complete covariance signs against exact integrals, not as substitute for the Wilson proof. Additionally it builds the 4-spin 3-color free Wilson inverse on an all-AP 3^4 torus at m=-1/3 via exact paired rational Fourier coefficients, checks Dirac inversion and 108 polarization entries (7 nonzero of 12 edge-orientation pairs), reverse hopping and the adjoint Casimir. This small free fixture checks the source algebra, not the physical asymptotic or all cutoff values.
