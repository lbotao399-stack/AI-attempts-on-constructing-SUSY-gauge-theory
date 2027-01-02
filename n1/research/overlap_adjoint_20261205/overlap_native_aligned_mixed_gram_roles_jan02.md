# Exact mixed Gram and all-role exterior reentry on the aligned reference

Issue [305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint-overlap U03/U04. Input `0aaaa2bcfc610ded9eafad8036c438bb4ea571a0`. Li Botao, operator; OpenAI Dot, 2 January 2027. This is the new mixed rectangular kernel registration required when the [relative repair-frame correction](../actual_raw_repaired_common_frame_audit_20261231/actual-aligned-reference-and-signed-array-correction.md) is made. It does not identify the unaligned and aligned partial-support coefficients.

## 1. The literal mixed matrices on their domains

Use [Rectangular (1)–(7)](overlap_occupied_determinant_dec24.md) and [Chain (2)–(4)](overlap_occupied_chain_dec24.md). Let \(F_\pm,G_\pm\) be the fixed-chirality fine/coarse one-particle spaces, \(P=P_M(V_f)\), \(H=P_{LM}(U_*)\) their old compatible occupied reference projections, \(B=1+C_{\rm gr}(V_f)\). Write \(R\) for the fine-site adjoint multiplication by the actual relative tree frame r, root fixed, preserving spin, chirality, seam and the paired quaternionic orientation. The aligned fine field is \(r\cdot V_f\), with
\[
 P'=RPR^{-1},\qquad B'=RBR^{-1}.
\]
The scalar \(I\) is unchanged by this pure reference gauge transformation, as established in [held primitive §2](overlap_native_aligned_frame_held_primitive_jan02.md). The actual physical raw auxiliary column \(S:F\to G\) of Integrand is **not changed**. For estimates only, express the mixed compression in the old fine-reference coordinates by \(\widetilde S=SR\). Define \(D=R|_{F_+}\oplus1_{G_-}\) on the common target \(J=F_+\oplus G_-\), and the domain isometry \(J_R=R|_{\mathrm{ran}P}\oplus1_{\ker H}\) from \(E=\mathrm{ran}P\oplus\ker H\) onto \(E'=\mathrm{ran}P'\oplus\ker H\). On the actual real columns,
\[
 A_F(S)R=D A_F(\widetilde S),\qquad
 A_G(S)=D A_G(\widetilde S).
 \tag{1}
\]
Indeed the first has components \((R_+u_+, SR u_-)\), and the second uses \((SR)^\dagger=R^{-1}S^\dagger\). For complex wave trials use the two columns of original Rectangular §1: the upper map is the analytic transpose partner T of S (not the Hermitian adjoint of its complex wave continuation). The changed-coordinate pair is \((SR,R^{-1}T)\); both original columns retain the same analytic wave factor. Equations (1) are then polynomial identities, without complex conjugation of any trial parameter.

With \(A'=A(P',B',H,S):E'\to J\) and \(\widetilde A=A(P,B,H,\widetilde S):E\to J\), equation (1) gives
\[
 \boxed{A'J_R=D\widetilde A.}\tag{2}
\]
All spectra of the real positive Gram matrices on their respective domains are therefore identical (unitary equivalence), not merely close. Both \(D\) and \(J_R\) preserve the paired volume elements. Indeed the site adjoint action is real orthogonal of determinant one at each spin component, and a quaternionic unitary map carries the paired oriented volume of its domain onto that of its range. Thus the reference normalization uses exactly the same paired volume, including the plus-before-minus ordering, with no arbitrary determinant phase. In the square-rank case the physical aligned scalar is \(\lambda'=\widetilde\lambda\), including the zero case. In the rank-mismatch case both prescribed scalars are zero; the undivided augmented formula remains valid. Where inverses exist,
\[
 \begin{split}
 K'&=R\widetilde K D^{-1},& T'&=\widetilde T D^{-1},\\
 Y'&=\widetilde Y,&
 M'&=R\widetilde M R^{-1},\\
 E_h'&=R\widetilde E_h,& (E_p')^\dagger&=\widetilde E_p^\dagger R^{-1}.
 \end{split}\tag{3}
\]
Here K maps J to the occupied fine range, T maps J to the coarse missing range, Y is a coarse graph, M a fine projection, E_h maps coarse H to fine, and E_p dagger maps fine to coarse missing range. These are obtained without a new Gram denominator from (2) and original (5),(6). For the complex partner use the identical inverse row formulas and the analytic rectangular particle row in place of the notation dagger; (3) remains algebraic. Every internal contraction and open end built from these kernels by original (7) receives the corresponding fine R or inverse at its slot and the same coarse endpoint. There is no fine R on a coarse root. To make the role registration explicit, set \(x_0=R^{-1}x\), \(y_0=R^{-1}y\). On real arguments the two contractions of (7) become exactly
\[
 y^\dagger M'x=y_0^\dagger\widetilde M x_0,\qquad
 y^\dagger(1-M')x=y_0^\dagger(1-\widetilde M)x_0.
\]
The two output open arguments are \((E_p')^\dagger x=\widetilde E_p^\dagger x_0\) and \((E_h')^\dagger y=\widetilde E_h^\dagger y_0\); same-type contractions remain zero. The same displacement variation of (8) with fine operator Q becomes \(Q_0=R^{-1}QR\) and obeys
\[
 \operatorname{Tr}(M'Q)=\operatorname{Tr}(\widetilde M Q_0),\qquad
 (E_p')^\dagger Q E_h'=\widetilde E_p^\dagger Q_0\widetilde E_h.
\]
Thus the original linked scalar and graph variation share this single corrected mixed inverse. For the complex trial write contractions using the literal analytic paired rows, not conjugating the complex wave parameter.

## 2. Exact exterior map, all signed roles and the physical fit

Let \(\Gamma(R)=\bigwedge R\) on the full fine exterior algebra by degree. For every fine wedge v, every test wedge w of the required complementary output degree, original Rectangular (2) and (1) give
\[
 \begin{split}
 [(\mathcal C_S\Gamma(R)v)\wedge w]
 &=[(\bigwedge A_F(S)R)v\wedge(\bigwedge A_G(S))w]\\
 &=[(\bigwedge A_F(\widetilde S))v\wedge(\bigwedge A_G(\widetilde S))w]\
 &=[(\mathcal C_{\widetilde S}v)\wedge w].
 \end{split}\tag{4}
\]
The middle equality uses the full target top determinant of D, which is one, not a determinant on a subset of selected slots. Degree mismatch is the same on the two sides. Nondegeneracy of the exterior pairing therefore proves \(\mathcal C_S\Gamma(R)=\mathcal C_{\widetilde S}\) on every degree, with no inverse requirement. The physical input vector v_phys, including its complete ordered raw source word and the actual Regions rotation into the aligned reference, can be represented as \(\Gamma(R)(\Gamma(R)^{-1}v_{\rm phys})\) in (4). This is an internal coordinate change only. In those old-reference coordinates a fine creation with vector x is replaced by one with vector \(R^{-1}x\); a fine removal with its usual antilinear vector y is replaced by one with vector \(R^{-1}y\) (unitarity of R). These CAR conjugations preserve the original order and all graded signs; centered-source contacts follow from the same ordered identity. Thus every open/closed sender/acceptor role in the corrected mixed source has exactly the registered matrix from (3) with the appropriate rotated fine slots. The actual coarse output letters and the scalar of the augmented transfer are unchanged relative to this computational-coordinate representation. The original raw measured word and physical S have not been replaced with an SR-measured physical observable.

At fixed trial input and wave, the corrected intermediate gauge-aligned coordinate decomposition of the same physical vector gives the same complete output vector as the undivided transfer formula on the original raw input. This is true for each physical history before integration; the original normalized gauge/share-tag law and scalar compensation are retained. It therefore also holds for every actual full centered output coefficient after such integration, including coefficients of the physical marked words. In [Trajectory §1](overlap_occupied_trajectory_dec24.md), the gauge selectand (2) is the normalized Hessian of the logarithm of the actual coarse occupied-line amplitude after subtracting the prescribed same scalar and gauge rows. At the flat output the wave finite-mesh selectand is the two-excitation coefficient divided by that same line amplitude; the retained displacement vanishes there. Whenever these physical readouts are defined, their values depend only on the complete physical output, not on the intermediate aligned coordinate decomposition. This gives equality of the genuine physical finite readouts, not equality of the intermediate redundant E/K arrays or their local relative basis coefficients. In particular [Normalization §2](overlap_order_normalization_dec26.md) fits \(W^\chi_{q_f}(E'(z))\) on its **regular** array and then moves a short moment \(J_<\) to a long copy. The regular/forced splitting, short support classification and same-array estimate (5) must be re-established on the corrected full physical roster; (4) alone does not identify this short/regular functional with an unchanged array functional. No fitted branch equality is assumed from the complete physical read alone.

## 3. Genuine common-gauge expansion with all endpoint reads

On every actual repaired pair choose the same old raw and repaired tree frames as the alignment correction, with the notation \(g_V,g_{V_*}\), \(r=g_V^{-1}g_{V_*}\). In the root-fixed tree frame of \(V_*\), the new computational column \(SR\) is precisely the old raw column in the root-fixed frame of V. In fact right multiplication by the inverse fine frame transforms a fine input column to its frame coordinates, and
\[
 SR\,R_{g_{V_*}}^{-1}=S R_{g_V}^{-1}.
\]
No coarse frame factor appears because the actual roots are fixed. The old compatible fine reference in this frame is C_rep, whereas the column uses C_raw. Each of their stored links is within 2d0 of the same actual replica U_* by literal Repair(1); hence their difference is at most 4d0. In the adjoint representation and for inverses the difference is at most 8d0. For every original lifted route of length d, including its winding and spin sign, telescope the unitary product to get difference at most \(8d_0 d\). These are exactly the fixed signed path indices of the physical S; do not choose a new route after repair.

This is a quantitative extension of [Curvature §2](overlap_occupied_curvature_dec24.md) to the two actual common-frame fields, by first replacing each column transport along its recorded route by the corresponding C_rep transport, then applying the original path-sorting comparison to C_rep and U_*. The latter costs \(C\delta d^2\) from the true compatible pair; the added term costs \(8d_0 d\). With delta increased by a fixed multiple of d0 and the original cap shrunk within its prescribed reserve, the bound is \(C\delta(1+d)^2\). Curvature (2) sums the actual complete paths with the degree ≤2 length factor and spare exponential. The additional fixed endpoint/tree repair reads of r have the exact finite radius and seed ownership in the held primitive note; include them on every possible r endpoint, retaining the original path and complete masks. Keep two distinct measures of size. The intrinsic matrix path length d in Curvature (2) is measured in the capped fine/coarse fields: R acts by a unitary multiplier at the already recorded fine endpoint and does not lengthen that intrinsic route or change its row/column leading L-power. The actual complete physical support ALSO includes the relative-frame repair/tree decisions. These may have a large radius depending on L and the cap, so one must NOT multiply the pre-ratio open-end norm by an uncontrolled e^{aR}. In the final original b-cover counting, b is chosen after the fixed L and repair cap, sufficiently large that each such extra endpoint window needs at most a fixed number of covering balls at the endpoint. Its fixed factor e^{CA} in the cover weight is paid from the original per-slot reserve with C fixed, not from a supposed L-uniform small repair radius. A site-hit bound on these enlarged windows may have the finite C_{R,L} root/owner factor as in the held primitive and uses the spare intrinsic length rate to sum remote path anchors. It is a fixed-L bound, not a new sharp pre-L open-end bound. Any sharp normalized regular return at the final true support roster still has to verify its original reserves with this separation. On regular intact windows r is identically one under the original strict tests. On a possible fine repair branch r is held exactly at the actual physical raw links and tags throughout output differentiation, so it introduces no derivative of a Borel selection, and the original fixed chart score uses the enlarged I,J once. Differentiate the other original column/reference kernels with their genuine bounded differentiated source estimates, not with a small undifferentiated delta substituted for every higher derivative.

In particular the original common-frame perturbation proof applies to the actual \(\widetilde A\) in these coordinates with the above added error and genuine original graph cap, giving its mixed inverse, determinant, graph and end bounds at the actual shrinkage reserve (original Curvature (1), or the prescribed stronger fixed marked-order cap). Equation (2) transfers those physical bounds to the aligned mixed kernels, with the enlarged true frame supports. This uses the original numerical free-symbol and on-cap bounds and generated stationary graph cap; it is not a proof of those all-depth suppliers. This is a legal reentry of the corrected mixed matrix into the original actual cap estimate, with a full exterior-role identity and explicitly widened reads. The all-depth signed coefficient registration, sharp normalized regular/forced return and actual local short-fit cap still have to be checked on that roster. No U1 score claim.
