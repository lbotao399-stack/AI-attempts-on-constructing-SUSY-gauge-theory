# Signed finite matrix comparator for the original lower opposite-handed coefficients

December 28, research only. This note uses the exact null-free O/Y blocks and fixed local two-label coefficient construction of the preceding signed packets. It eliminates the continuous angular-stress reconstruction for the specified independently normalized Y tensor when the original prescription defines Y from its fixed raw source by physical chirality projection. It does not compute an interacting finite prefix.

## 1. Three lower charge maps, with all original tensor and current units frozen

Work in the actual finite original reference coordinate space, not a moving free-only field quotient. Algebra (blob 5d6e73239bb2937d3225e85794f27910c7446791) Lemma 1(9) gives the low null dimensions and finite group representation. Generation through four (665ec8161370442f24ec4a74efc49f2925192fb7) (22), (24), (25) gives the exact physical continuous Spin(4) action and charge algebra through four. Older fields (9619a59c52f07cfea9d24405b46bfa1a675e0575) Theorem 2(10), Corollary 3, identifies the same physical fields and separated nested words in the actual selected Common family. Use the full invariant projectors of np-qO-null-free-Y-O-isotypic-fixed-reference-dec28.md; they remove all true nulls in the two specified output blocks.

Let S_L,S_R be the original normalized spinor representation spaces in the native gamma convention. The fixed tensor K:Sym^3 S_L -> V_{7/2,+1} and its specified reflected tensor bar K:Sym^3 S_R -> V_{7/2,-1} have no input null; their coefficients are the original ones. Do not change either field or the currents. The physical charge actions use the original J and bar J in the fixed selected normalization. Define the following ordinary complex-linear finite maps by the actual separated current-shell coefficient extraction, projecting each output by its exact H projector:
\[
\begin{array}{ll}
 B_L: W_L=\operatorname{Sym}^3 S_L\otimes S_R\longrightarrow V_Y,&
 B_L(k\otimes d)=P_Y\,\bar q_d K(k),\\
 B_R: W_R=\operatorname{Sym}^3 S_R\otimes S_L\longrightarrow V_Y,&
 B_R(k'\otimes e)=P_Y\,q_e \bar K(k'),\\
 B_O: Z_L=\operatorname{Sym}^4 S_L\longrightarrow V_O,&
 B_O(e_a e_b e_c e_d)=P_O\,q_{(a}K_{bcd)} .
\end{array}
\]
Symmetrization has divisor 4 when acting on a symmetric rank-three K; with all indices + there is no factor. The order of the odd current action is identical to the frozen lower Ward theorem. In particular B_L is rho times the original physical Y intertwiner, not minus rho. The opposite physical handedness on bar K is a separate lower shell map, not a new high operator or an assumed bare reflection transpose. Its nonvanishing follows by the actual reflected low-source Ward and original free limit; equivalently repeat the same signed free calculation with reflected tensors. Its overall phase need not be determined independently for the projection below, but its actual nonzero full map is required. B_O is u times the original physical O intertwiner, because the three epsilon terms in q_a K_bcd cancel on complete symmetrization (Algebra and the signed physical opposite-handed theorem). Hence each of these three maps is a true physical Spin(4) intertwiner with the displayed domain. The actual fixed raw matrices represent them uniquely in V_Y or V_O because those full H blocks contain no null. No statement about arbitrary fixed raw stress or current null coordinates is needed.

## 2. Determine the actual chiral image projection using only lower Ward matrices

In the physical quotient V_Y = Y_L direct sum Y_R with one copy of each of spins (3/2,1/2) and (1/2,3/2). The two representations are inequivalent on continuous Spin(4) but equivalent on the proper signed permutation H. The exact nonzero intertwiners B_L and B_R each have rank eight; their images are the two true physical chiral spaces. Thus
\[
                 M_Y=[\, B_L\quad B_R\,]:W_L\oplus W_R\longrightarrow V_Y
\]
is an ordinary invertible 16 by 16 matrix on the original fixed raw reference block. The continuous left isotypic projection (not a choice of a bare chiral component) is therefore exactly
\[
             \mathsf P_{Y,L}=B_L\,\operatorname{pr}_{W_L}\,M_Y^{-1}.
\]
This recovers the actual physical Spin(4) chiral projection without reconstructing any angular generator or using an arbitrary inner product on the raw reference. In particular it is not an orthogonal projection in an unknown numerical raw Euclidean metric. It is the unique projector along the other actual continuous irreducible. Its existence follows from the exact physical charge algebra and representation, not from an eigenvalue approximation.

For the original independently specified Y source let A_L:W_L -> V_Y be the literal fixed numerical reference map of the symmetric same-chirality two-spin derivative stencil X_(a D_{b dot}X_{c)}, with the same original field/profile unit and original reference scale, followed only by the exact H projector. All 8 components of A_L are known finite coordinates in this reference. This map is H-equivariant since the full raw source and full compact profile action are. It may have both *physical* chiral copies and is not asserted to intertwine the continuous action before projection.

In the prescribed scheme Y was defined as the physical left projection of A_L with a fixed nonzero prescribed finite normalization c_Y, i.e.
\[
                      i_Y=c_Y\,\mathsf P_{Y,L}A_L .
\]
For an externally specified independent physical Y not defined this way, use its known fixed normalized tensor coordinates directly; do not assume its normalization is c_Y. Here we keep the original c_Y, not choose it after the Ward read.

Set T_Y=pr_{W_L} M_Y^{-1} A_L. This is an H-equivariant endomorphism of W_L. The exact 192-element Gram proves W_L irreducible over the complex numbers, so T_Y=alpha I_8 with
\[
             \alpha=\tfrac18\operatorname{tr}(\operatorname{pr}_{W_L} M_Y^{-1} A_L).
\]
The prescribed independent map satisfies i_Y=c_Y alpha B_L. Since B_L=rho i_Y is nonzero, the actual signed coefficient is precisely
\[
                             \rho=\frac{1}{c_Y\alpha}.
\]
This is not a field defined to absorb rho. The input A_L and scalar c_Y have been fixed independently of the Ward measurement. Using the measured charge images only supplies the exact physical chiral projector of that already declared source. The angular-stress route is unnecessary for this particular fixed-reference projection. Likewise there is no numerical ambiguity from the unknown full null plane, since M_Y lies in the known null-free block. A rescaling of the auxiliary B_R changes neither this projector nor alpha. An explicit native mirror identification W_R with W_L is unnecessary, and no phase of B_R enters the result.

## 3. Obtain u in the original O convention without a stress generator

The whole neutral O block has ten dimensions. Its left Spin(4) copy restricts to the two irreducible H summands E_L and T2_L, and the right to E_R and T2_R; the two T2 summands are mutually inequivalent and exclusive. If the original O is normalized by its exclusive raw T2_L tensor component, take that literal original embedding A_T:T2_L -> V_O with its fixed original numerical coefficient and let i_O|_{T2_L}=c_O A_T, where c_O is exactly that prescribed normalization. Only if this was the original O normalization do we use this datum. By Schur, B_O|_{T2_L}=b A_T, so
\[
 b=\tfrac13\operatorname{tr}(A_T^\dagger A_T)^{-1} A_T^\dagger B_O|_{T2_L},
 \qquad u=b/c_O .
\]
Parentheses in the trace mean the trace of the product \((A_T^\dagger A_T)^{-1}A_T^\dagger B_O|_{T2_L}\). Here dagger is any chosen numerical Hermitian coordinate metric, not an additional physical norm or QFT adjoint. The pseudoinverse is exact on the pure three-dimensional image and needs only the fixed known original raw embedding A_T. This formula uses neither the shared E components nor an unproved identification of their raw amplitudes. Native symmetric tensor identification ensures that the same u is the coefficient of q_+K_{+++}=uO_{++++}. Therefore
\[
                      \frac{\rho}{u}=\frac{c_O}{c_Y\,\alpha\,b}.
\]
The coefficient of N in the opposite-handed action is its negative.

If O instead has a fixed original numerical physical tensor map i_O already specified, one can read b/u by the ordinary fixed output dual on its nonzero exclusive T2 vector, without introducing a presumed relation to a different raw T2 normalization. If the original convention defines O from a fixed raw highest vector via the true physical Spin(4) left and highest-weight projector, its coefficient can analogously be obtained by the two physical symmetric charge images: append B_{O,R}=P_O bar q_(dot a bar K_dot b dot c dot d) to B_O, making the invertible 10 by 10 matrix M_O. Both nonzero physical image copies follow from the original reflected nonzero u. In the standard tensor coordinates of Z_L the highest-weight projector is the literal Cartan eigenspace onto e_+^4 (index convention from the native gamma matrices). For that particular independent original definition O_high = c_O times physical left-highest projection of a fixed raw vector A_high, compute beta as the e_+^4 coefficient of pr_{Z_L} M_O^{-1} A_high. Then O_high=c_O beta B_O(e_+^4), u=1/(c_O beta), and rho/u=c_O beta/(c_Y alpha). This alternative costs a fourth lower map but avoids needing an independent angular/stress matrix. It may not silently replace the actual original O normalization by this convention: use precisely the source prescription from which the fixed O was defined, or its given exact physical tensor coordinates. The previous curvature bridge's actual normalization remains unchanged.

## 4. Certified finite numerical error in the same selected trajectory

All the B maps are two-label, current plus K (or reflected current plus reflected K), fixed source-order analogues of the frozen local coefficient cutoff/side note. Applying the full exact H projector to their original complete local coefficient vector changes the error bound only by the finite fixed norm of that projector. The full local shell cutoff-first error, held-prefix restart, tail elimination and local side rates apply component by component under that note's explicit inherited common-label coefficient bounds, original parameter fit and marked finite-prefix caps. There are finitely many components: no extension to high arbitrary operators or normalized whole-state side convergence is required. All approximation phases/weights are tied to the same fixed source vectors and the same original selected trajectory, not independently fitted Ward coefficients.

Write the certified approximate Y matrix as hat M_Y with induced operator-norm error e_M (for example bounded by the sum of the two block errors), and retain the exact independent raw A_L. If
\[
                       \eta=\|\widehat M_Y^{-1}\| e_M<1,
\]
the inverse error is bounded by
\[
     \|M_Y^{-1}-\widehat M_Y^{-1}\|
              \le \frac{\|\widehat M_Y^{-1}\|^2 e_M}{1-\eta}.
\]
It follows by the trace normalized by 8 and the fixed pr_{W_L} norm that
\[
 |\alpha-\widehat\alpha|\le
 \frac{\|\widehat M_Y^{-1}\|^2 e_M}{1-\eta}\|A_L\|,
 \quad
 \widehat\alpha=\tfrac18\operatorname{tr}(\operatorname{pr}_{W_L}\widehat M_Y^{-1} A_L).
\]
For these inequalities choose fixed orthonormal coordinate norms on W_L,W_R and the direct sum; no physical metric is changed. The auxiliary residual T_Y-alpha I is exactly zero for the physical matrices, and the approximate residual is controlled by this same operator error (at most twice). It is an independent finite consistency test, not a fit that changes alpha. The nonzero original Y field ensures alpha≠0, so the disk avoids zero for sufficiently small actual errors. If using A_T, e_b≤norm(A_T^+) e_{B_O|T2}, with dagger and inverse as in §3. The exact scalar ratio can then be enclosed without separate division by numerically small u or rho: write z=alpha b, hat z=hat alpha hat b, e_z≤|\hat b| e_alpha+|\hat alpha| e_b+e_alpha e_b. On |hat z|>e_z and known c_O/c_Y,
\[
 \left|\frac{\rho}{u}-\frac{c_O}{c_Y\widehat z}\right|
 \le \left|\frac{c_O}{c_Y}\right|
             \frac{e_z}{|\widehat z|(|\widehat z|-e_z)} .
\]
For the alternate O_high prescription use the same inverse error estimate for beta. Ratios with uncertainty in the original external normalization constants require separate certified disks for those constants; they must not be set to their leading free values.

One fixed local current amplitude common to both charge maps may cancel if it is a real nonzero scale. Explicitly under a change q -> lambda q, bar q -> bar(lambda) bar q preserving the native adjoint, rho/u changes by bar(lambda)/lambda. The actual physical phase is therefore binding unless fixed by the original current normalization; canceling arbitrary complex or independent current scales would be wrong.

This finite coefficient comparator reduces the remaining computation for the specified original rho/u to actual low current-K shell matrices with exact H projectors, the fixed original tensor units, and effective original local marked prefixes. It removes the independent angular-stress matrix reconstruction and arbitrary full null-section numerical problem for the declared Y projection. It does not provide effective constants or evaluate the actual finite sums, make generic whole-state equality, determine the physical fixed ratio numerically, or close E12.2.

## 5. Two actual highest-component shell vectors suffice

The mirror charge read can be replaced by its *already normalized reflection action* when only its image is needed. Energy bounds e5ce1550d18b6510a95680b5c2920a2690c8e831 (21) states the native reflection of the original J/ bar J, with epsilon and S=C gamma4 on the spin indices, and its exact commute with renormalization. Physical charges 3748d6370edb846beba2f360eb611057151418b2 §2 specifies bar J as that same reflection image, not an independently scaled current. Its source reflection is fixed on X,F, covariant derivative and profile, with complete field-order conjugation. Older fields 9619a59c52f07cfea9d24405b46bfa1a675e0575 Theorem 2(b),(c) includes the exact reflected common-field map modulo the original physical null. Thus on the present full null-free Y/O blocks its induced anti-linear map is literally the original known reflection on fixed numerical coordinates. No unspecified physical high null projection appears. Denote it by v -> R_Y \bar v and v -> R_O \bar v respectively in chosen fixed complex coordinate bases.

This reflection exchanges the continuous left/right Spin(4) components. One can see it directly by reflecting the separated current shell: the spatial/time epsilon on the current cancels the derivative epsilon on the reflected plateau, the order reversal and fixed spinor matrix only change the invertible domain tensor map and an overall sign. It therefore takes im B_L into im B_R and vice versa. This image identity does not require a claim about the sign of an individual reflected current-row coefficient or a separately normalized mirror charge. The projectors of the previous finite H proof are preserved by reflection: on Y the sparse formula depends only on vector trace, invariant under improper conjugation; on O the complete union of both E/T2 copies is preserved. There is no scalar contact in these tensor blocks. Consequently the matrix
\[
                  M_Y^*=[B_L,\ R_Y\overline{B_L}]
\]
is also invertible and has precisely the same left projector, giving the very same alpha and rho as §2. The bar on the coordinate matrix is entrywise conjugation, not Hermitian transpose; the right block's domain may simply use the conjugate standard 8-dimensional basis. The same replacement M_O^*=[B_O,R_O \bar B_O] works in the alternative §3 highest-weight method. This reduces the data to two direct charge-map families, B_L and B_O. It does not assume reflection positivity makes the raw coordinates orthogonal or that all other uncentered operators are reflection-even. The exact reflection commutation on the selected *field* quotient, rather than reflection invariance of an arbitrarily chosen vacuum, is the binding property here. It follows from the same actual Common identification cited above.

Even the entire matrices can be obtained from one lower highest-component shell vector each. For B_L the standard input w=e_+^3 tensor e_dot- is nonzero in the complex H-irreducible W_L. Its H orbit spans the full eight-dimensional domain. Choose any eight elements h_j whose vectors D_{W_L}(h_j) w form an invertible matrix C_W in that fixed known tensor basis; this choice uses only finite exact H arithmetic before the dynamics. Then
\[
 B_L=[D_{\rm ref}(h_1)y,\ldots,D_{\rm ref}(h_8)y]\,C_W^{-1},
 \qquad y=P_Y \bar q_{\dot-}K_{+++}.
\]
All action matrices are literally fixed H matrices in the original coefficient reference. The same construction works for B_O on Z_L with seed e_+^4: its H orbit spans both E_L and T2_L. Indeed in the signed two-form basis used in the exact O-character check the native F_{++} polarization has components proportional to (0,1,i) (or the same vector with duality labels swapped under orientation). Its symmetric traceless square has the nonzero diagonal traceless part diag(0,1,-1) and the nonzero offdiagonal entry i. The E and T2 irreducibles are inequivalent, so the orbit spans their direct sum. Hence select five fixed H elements with independent input tensor columns C_Z and set
\[
 B_O=[D_{\rm ref}(h'_1)o,\ldots,D_{\rm ref}(h'_5)o]\,C_Z^{-1},
 \qquad o=P_O q_+K_{+++}.
\]
The q_+K highest component equals the full symmetrization with all four indices +, so no extra coefficient is needed. For a prescription using only the exclusive T2 projection, the whole five-column reconstruction is not even necessary.

These orbit constructions use the H representations on the abstract *input* spinor tensors (the even center descends), not an arbitrary orientation of a bare output chirality. They also retain the exact raw reference H action on the *output* full isotypic blocks. Operator-norm errors are bounded with the finite fixed orbit constants, e.g. \(\|B_L-\widehat B_L\|\le \|C_W^{-1}\|\sqrt8\,\max_j\|D_{\rm ref}(h_j)\|\,e_y\) for the certified norm error of y. Conjugation/reflection adds only \(\|R_Y\|\) to the block error estimate in §4.

Thus for the source-projection convention specified in §§2–3, the actual local dynamical input can be reduced to exactly these two original highest-spin local shell coefficient vectors y and o in the known null-free full numerical blocks, with the exact original reference/current normalization and effective finite-prefix errors. No separate angular-stress computation, mirror shell evaluation or full null inverse is necessary. This is a reduction of the required dynamical inputs, not their evaluation.

## Independent review (944math, December 28)

Narrow ACCEPT lower signed matrix comparator. B_L/B_R exact same physical bar q K / q reflected-K charge2 maps nonzero irreducible rank8, inequivalent continuous but H-equivalent; direct sum matrix invertible, projection true along other chiral copy (not arbitrary orthogonality). Schur pr_L M^-1 A_L=αI on H irreducible; if and only if independently prescribed Y=c_Y P_L A_L, then B_L=ρ Y ⇒ ρ=1/(c_Yα), no extra minus. O full sym divisor4, exclusive T2 pseudoinverse yields b/c_O only original T2 normalization; alternate 10D charge images recover literal highest-weight projection if original declared that prescription. Inverse Neumann and trace norm/ratio errors exact, actual phases binding since q scale λ yields ρ/u→barλ/λ. Same fixed current normalization, effective local marked prefix caps remain, no numerical rho/u.

Independent §5 ACCEPT: two highest-component data reduction conditional on exact original reflected FIELD quotient map cited (not any vacuum reflection invariance). Antilinear reflection sends im B_L↔im B_R; replacing second block with R_Y conjugate B_L gives same complementary image/projector regardless mirror phase/domain relabel; full H projectors reflection invariant. Nonzero W_L highest input cyclic by H irreducibility; fixed orbit basis C_W exact. O seed polarization (0,1,i) has traceless diagonal (0,1,−1) and offdiagonal i, nonzero both inequivalent E/T2 H irreps ⇒ entire 5D orbit span. Full sym all+ no factor. √8 max||D(h)|| ||C_W^-1|| e_y and R reflection error correct. Original fixed reference/units and effective marked caps still required; doesn't compute y/o.
