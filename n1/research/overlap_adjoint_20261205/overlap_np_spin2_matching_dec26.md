# A ten-coordinate physical comparison for the neutral curvature square

Li Botao, operator. OpenAI Dot, 26 December 2026 UTC. Research-only conditional analytic supplier; no scoring change. Uses the original selected all-four-axis antiperiodic adjoint overlap trajectory, periodic gauge links, trivial external center background, zero mass at each depth, original bare fit, and cutoff first at each selected period then volume. In particular, the mixed retained-level start of the common hierarchy remains unchanged.

## Inputs

Main a8f4b4412fdca3f43097c42baced9ec4b06f1275, PR #949. Exact source blobs:
* [Pairs](overlap_current_comparison_pairs_dec26.md), afee01fdb6a2ebaca66c442a0aa0c946d896894d.
* [Window](overlap_current_comparison_window_dec26.md), 30e69f27b1122fcdf20d753172373db4d7d575d8.
* [Matching](overlap_current_comparison_matching_dec26.md), 9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1.
* [Common](overlap_schedule_common_dec26.md), c07cdcd69795530093b3566ba10ce8640ca61923.
* [Columns](overlap_schedule_columns_dec26.md), 0af3494e8e99bbc22130965f8848da43fbe0af50.
* [Products](overlap_schedule_products_dec26.md), 6e9b4c707fe61b3e652d119cd70eb058fc749b41.
* [Ratio](overlap_schedule_ratio_dec26.md), da2614105c391e79be4e5a213805338f0ff91923.
* [Limits](overlap_schedule_limits_dec26.md), 6cb1cb6755310124994ad9b99596bf95b2c66336.
* [Fields](overlap_fields_all_dimensions_dec25.md), 62a24320746e84e9a011578754baed6f9886bbbd.
* [Insertions](overlap_division_insertions_dec24.md), 580320f6fd4bbbce6466c0472710532b7ed59b82.
* [Short distance](overlap_short_distance_dec25.md), d15ad761d9ce7ffdf0b246d21c0c47e56441c27b.
* [Algebra](overlap_supercharge_algebra_dec25.md), 5d6e73239bb2937d3225e85794f27910c7446791.
* [Original weight-four step](overlap_composite_step_dec25.md), 00e1f47fca40616f1b903db9a731aa1e24dd7e00, (1), Lemma 1(c), Theorem 2 (7), (11).
* [Integration](overlap_schedule_step_dec26.md), 6733e4b85872a5f19ef58c725d7b51242c4d2bd8.
* [Generation](overlap_generation_dec26.md), 665ec8161370442f24ec4a74efc49f2925192fb7, Theorem 2 (21)-(22): the original physical continuous Spin(4) representation, not just the free comparison action.

The November hypotheses of these proofs remain assumptions here. This is an extension of the restricted positivity and congruence step in #949, not a separate construction of the entire continuum theory.

## 1. The correct finite symmetry sector

Let H be the 192 determinant-one signed coordinate permutations in four dimensions. On the real selfdual/anti-selfdual spaces use the orthonormal bases
```
(01 ± 23), (02 ∓ 13), (03 ± 12), divided by sqrt(2).
```
On each, H acts by signed permutations. The trace-free symmetric square splits into the trace-free diagonal E (dimension 2) and the symmetric off-diagonal T (dimension 3). Direct character summation over H yields norm one for each E_+, E_-, T_+, T_-, with <E_+,E_->=1 and all other mutual distinct inner products zero. Each is orthogonal to the trivial representation, either two-form representation and their tensor product. The attached checker computes the entire character matrix; it does not assume that opposite-duality diagonal components are distinguishable by H.

Thus the relevant full neutral isotypic space is W=E_+⊕E_-⊕T_+⊕T_-, of dimension 10. All ten raw coordinates are trace-free curvature squares. To see that no contamination is omitted, the remaining pure curvature squares are scalar traces and the mixed selfdual–anti-selfdual product. At neutral weight four the other polynomial directions have one opposite-chirality fermion pair with one derivative. Their continuous rotation representations occur in (1/2,1/2)⊗(1/2,1/2) = (0,0)+(1,0)+(0,1)+(1,1); the same list covers derivatives of the neutral weight-three bilinear. Equal-chirality bilinears carry charge 2 mod 4 and are excluded. Lower neutral scalar or derivative-profile mixing is forbidden on W by these character orthogonalities; the one-letter adjoint trace vanishes. Thus neither lower readings nor the forty free-null directions of Fields enter W. Original weight-four step (1), Lemma 1(c) and Theorem 2 (7) use the unmasked raw G_pq=t_N^-2 F_p·F_q and fermionic derivative stencils. The possible lower/profile terms in (11) are forbidden in W. Fields (4)-(5) uses a weight-four unmasked right inverse, preserving slot count; 2+2=4 leaves no derivative on the pure curvature coordinates. Its weight-four reading is injective on the 21 symmetric curvature products. Products (3) has no higher components. Thus the two raw centered starts are the same gauge-invariant F_p·F_p' polynomials up to fixed numerical basis conversion, with the same unmasked placement and actual t_N^-2, not a change of stencil. The linear symmetry and trace-free conditions remove a scalar mean. This uses the stated proper rotations, not oblique reflection positivity.

Write O_A = sum_{p,p',a} A_{pp'} F_p^a F_{p'}^a with symmetric A (plane coordinates orthonormal). At separated reflected times ±r/2 along axis four the plane covariance, incorporating the sign of a reflected temporal plane, is 4 I_6/(pi^2 r^4) per color in Matching (3). The two connected Wick pairings and three adjoint colors give
```
G_0(A,B;r) = 96 Tr(A† B)/(pi^4 r^8).
```
This is strictly positive on all W, including the indistinguishable E copies. In the exact difference-of-diagonal-projectors basis and off-diagonal symmetric dyads the eigenvalues, after removal of pi^4 r^8, are 96 and 288 for each E and 192 for each of the six T coordinates. A fixed smooth integral-one reflected test close enough to these points preserves strict positivity.

## 2. The marginal weight-four radius correction

We extend Pairs (2) on W. The crucial change is that the weight-four singleton need not decay to finer scales. Fix α=1/20, p_q=exp(C(1+log log x_q)^3) with enlargements of C, and R_l=M_{q,l} above q. In Columns (1),(5),(8)-(9), use the no-lower-reading property of W, fixed slack smaller than α and the same ratio estimate and profile derivatives as Pairs (3); the factor rho_l/a_q=b_l^2/R_l controls the at-most-two profile derivatives. Then
```
B_l <= p_q R_l^α,
|Delta B_l| <= p_q R_l^α M_{l,t}^{-1/30}.
```
The conversion from M_{l,t-1}^{-1/20} uses the same ratio bound and spare small powers as Pairs (3). Regular and physical starts both have exact reading and the stated initial column bound; their unmarked history is not altered. The cross-pair forcing in Pairs (4) is bounded by
```
p_l B_{l+1}^2 min(1,C exp(-c R_l^(19/20)/b_q)) <= p_q R_l^-8
```
by the additional spare powers of the separation exponential; fixed powers of b_q and L are included in p_q. For differences, retain one M_{l+1,t}^{-1/30} and weaken to M_{l,t}^{-1/40}: the L^{1/30} factor is a local loss covered by the same spare ratio estimate. The homogeneous weighted coefficient is bounded by L^{101/100-7+1/40}<1/2. Descending induction gives D_l<=p_q R_l^-7 and the latter times M_{l,t}^-1/40 for differences. The summed root counts and spare covers give the first two lines of Pairs (2). Below q the sum norm uses the original linear factor C_j L^-3 <= L^-29/10/2 and quadratic forcing of the two singleton sums. The same (5) bound p_q M_{l,q}^-29/10 holds, with a factor M_{q,t}^-1/40 for differences.

The terminal chessboard argument requires a genuine change of radius. In Pairs §3 take r_l=r above the coarser region l<q and r_l=r R_l^-4α for l>=q. Set A_l=M_{max(l,l0),q}^{14/5} for l<q, A_l=1 above q, and Omega_l(I)=r_l^{|I|} A_l^{m(I)}. Here m(I) counts cells; |I|<=2m for these tests. Submultiplicativity remains true at each level. The single-cell inside norm is at most C r p_q R_l^-3α above q and C r p_q M_{l,q}^-1/10 below q. Hence p_l g_{l+1}<=C r p_q^2 uniformly by Ratio (3). For m>=2 the one-step weight restoration costs at most L^{(8α+14/5)m}; direct restoration to level zero costs at most M_{0,l+1}^{(16α+28/5)(m-1)}. The latter bound uses m<=2(m-1), |I|<=2m, and r/r_{l+1}<=M_{0,l+1}^{4α}. Both costs are absorbed in the cross-cell cover e^{-2c0(m-1) X_l}, X_l=M_{0,l}^{19/20}, by fixing l0 independently of q so that
```
(16α+28/5) log M_{0,l+1} + log[4(1+C_j L)] <= c0 X_l.
```
There is at least e^{-c0 X_l}/[4(1+C_j L)] left. For h_N=0, induct h_l<=r exp(-c0 X_l) using Limits (3)-(5). Choose r=p_q^-C sufficiently small so that p_l(g+h)<=1/2 and p_l(g+h)^2<=C r^2 p_q^3<=r, using the decay of g above q. The linear cross term C_j L h_{l+1} plus quadratic forcing is then at most r(1+C_j L) before the spare-cover factor. The finitely many l<l0 have constant weights and a fixed additional cost. One-cell scalar subtraction is exactly the original full scalar subtraction, hence the same cancellation remains true after reflection and field order; cross-cell scalars at final radius have a summable bound proportional to period volume. The filled coefficient has weight at least (r^2 M_{l0,q}^{14/5}) per cell. After the cutoff limit at each fixed period, chessboard extraction gives p_q M_{0,q}^-14/5. This is the third line of Pairs (2), with no new exchange of limits. It is not legitimate simply to apply the original decreasing B_l bound when w=4.

## 3. Free comparison and exact coordinate identification

In Window §§2–5 each principal input remains quadratic. Use n=2,k=0,w=4 in (4)-(5); the constant curl lift and full conditional gauge fluctuation are precisely the ones in that proof. Its lower-end bounds are supplied by §2 above, scalar mean subtraction is unchanged, and the regular two-clover leading coefficient is its quadratic Taylor term. The normalized start coefficient in Window (5) becomes beta_q (epsilon^{4-w}=1); there is no spin factor. The same errors for the two quadratic vertices tend to zero with the chosen moving window. The old Short distance theorem already includes the weight-four fields. Thus under these pinned analytic bounds both prescriptions have a strictly positive Hermitian reflected matrix on W at one fixed physical separation.

The raw readings are the same on the common microscopic law (Common (1)-(4), Columns (7), Products (1)-(3)); their difference has no lower or profile-derivative component in W. Let C_i be the invertible finite reading map in either prescription: in the raw unweighted clover coordinate basis it is the factor t_{N_i}^{-2} times the ordered inverse top-block matrices, with the fixed reference-coordinate conversions of Matching (1) and the common a^4 f(x) factor taken outside the coefficient array. The literal common microscopic spacing a and center are kept, and no independently refitted dimension-four scale is inferred. At separated profiles, singleton means vanish and contact changes are absent. With U=C_2^-1 C_1 the exact finite congruence holds: G_1=U† G_2 U in the conventions of Matching. Hermitian parts obey the same equality, irrespective of finite-cutoff positivity. The strictly positive limiting matrices yield upper and lower uniform singular-value bounds on U at the selected periods (after their cutoff onset). A joint subsequence, cutoff first at each period then volume, gives an invertible intertwining matrix and equality of the normalized singleton fields against separated words in the common chosen reference prescription. Equality of all higher independent coincident fits is not proved: only the separated normalized operator and prescribed common products are in scope.

The T_+ component has multiplicity one already under H. Hence its two limiting readings differ by a single nonzero scalar. The two E copies may mix; H alone does not identify a full continuous spin-(2,0) operator. A complex highest-weight square generically has both E and T components (for example (F_1+iF_2)^2=F_1^2-F_2^2+2iF_1F_2), so the T_+ scalar alone does not identify that raw highest-weight stencil. Use the original physical Spin(4) action from Generation Theorem 2 (21)-(22), transported by the full invertible U on the matched W, or independently establish continuous covariance and intertwinement. Generation Theorem 2 explicitly requires e=0. For this application the common selected cutoff and volume sequence must be taken from that same previously selected e=0 representation, or its equivalence must be proved; compactness cannot create a zero-energy limit or identify separately selected vacua. With that condition and the transported representation, the old (2,0) line is identified by definition, rather than claiming the independently fitted new free action already does this. A fixed reflected norm and phase of the T_+ component can then specify the physical O normalization; it is not the statement that every raw H-weight stencil is the highest curvature square. The proof supplies the needed physical comparison for the chosen separated O channel in the user-directed exact Ward action, not the actual coefficient or its one-loop/NP value.

## Validation

The independent exact 192-element character calculation and ten-direction free Gram are in check_overlap_np_spin2_matching_dec26.py. The radius and window arguments above are conditional analytic deductions from the pinned estimates; the finite checks do not verify those estimates. Fresh independent scientific review is required.
