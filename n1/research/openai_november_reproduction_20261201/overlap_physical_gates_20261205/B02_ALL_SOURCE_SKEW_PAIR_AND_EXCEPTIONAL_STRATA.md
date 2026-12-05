# B02 beyond primitives: exact soft-pair expansion including the topological zero sectors

This examines the original finite-volume massless adjoint AP Gaussian for general polynomial source words. Use the original gauge/collar measure \(d\mu_g\) and divide by the original \(Z=\int p_0\,d\mu_g\). This is an exact source/cofactor identity, not full graded reflection positivity, a bound on all source degrees, or a count toward the score.

## Paired raw expansion (valid even at true zeros)

At each gauge field let \(M=CD\) be the actual complex antisymmetric Majorana matrix in an orthonormal fermion basis. Fix an orientation convention and use the unitary skew singular form \(M=U\bigoplus_{j=1}^d s_j J_2\,U^T\), \(J_2=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\), \(s_j\ge0\). The \(s_j\)'s are one singular value per skew pair; these are the true overlap singular values with half their complex multiplicity after the unitary \(C\). No random eigenbasis or extra gauge field is used. Let \(V\) be the original row matrix of \(2k\) ordered source legs, including actual time/reflection/parallel transport and any gauge-dependent coefficients before Gaussian averaging. Write \(V'\) for its coefficients in the chosen skew basis (\(V\overline U\) with the substitution \(\psi=\overline U\chi\) for the displayed congruence). Choose the insertion orientation so the empty-source coefficient is \(p_0=\det(U)\prod_j s_j\); all comparisons retain the same phase and deterministic Wick orientation. Any harmless global sign from the convention multiplies both compared terms.

For \(I\subset\{1,\ldots,d\}\) of size \(k\), denote by \(V'_I\) the \(2k\times2k\) submatrix of columns in both slots of every pair in \(I\), in original pair order. The exact raw cofactor is
\[
 {\cal F}(M,V)=\det(U)\sum_{|I|=k}\det(V'_I)\prod_{j\notin I}s_j.             \tag{1}
\]
Indeed only terms occupying both slots in each chosen pair can be completed by the block-diagonal Gaussian; filling unchosen pairs yields the indicated product. Moving complete two-slot pairs past one another is even. This computes on the original zero fibers directly, with a finite polynomial in the original \(M\) and rows, regardless of choices of skew basis.

For the convention in (1), the unfiltered skew block covariance is \(J_2/s\) (the negative of the block inverse); equivalently use \(-V M^{-1}V^T\) for ordered Wick contractions on a regular field. Let \(G_\epsilon\) multiply each nonzero skew block covariance by \(h_\epsilon(s)=s^2/(s^2+\epsilon^2)\); assign zero covariance at \(s=0\). Let \({\cal F}_\epsilon\) be the Gaussian Wick expression built from \(G_\epsilon\), multiplied by **the original** \(p_0\), with no mass-lift change to the top. Then the exact raw error everywhere is
\[
 {\cal F}-{\cal F}_\epsilon
 =\det(U)\sum_{|I|=k}\det(V'_I)\prod_{j\notin I}s_j
       \left(1-\prod_{i\in I} h_\epsilon(s_i)\right).                       \tag{2}
\]
At true zeros the formula is unambiguous: if any zero pair is unchosen then that term is identically zero, and if all zero pairs are chosen the bracket equals \(1\). Thus the entire actual saturated contribution on singular fibers is precisely an exceptional term in (2); it is not vacuum-null merely because \(\nu=p_0\mu_g/Z\) does not see those fibers.

## Degree threshold and exact split by saturation

Let \(Z_0=\{i:s_i=0\}\). On every genuine canonical adjoint AP gauge field the accepted A09 chiral even-multiplicity and mod-four index imply \(\dim\ker D\in4\mathbb Z\). Therefore \(|Z_0|=0,2,4,\ldots\). Any ordered primitive of total degree two (\(k=1\)) has zero exceptional term. Total degree four is the first place where the true measure-zero-in-\(\nu\) sector can survive: at \(\dim\ker D=4\), the **only** admissible pair set at \(k=2\) is \(I=Z_0\), so on this entire stratum,
\[
 {\cal F}(M,V)=\det(U)\det(V'_{Z_0})\prod_{j\notin Z_0}s_j,\qquad
 {\cal F}_\epsilon=0\quad (\epsilon>0).
\]
The source determinant is the exact overlap of the four unchanged source legs with the true kernel and keeps their original reflection order. This is an algebraic possibility, not a claim that a given gauge-invariant reflected source has a nonzero integrated exceptional contribution at the prescribed scales. If \(\dim\ker D>2k\), both cofactor and filtered form vanish. The exceptional correction for all words of fixed degree is thus a finite set of separately normalized raw cofactor strata, each still integrated against the original \(d\mu_g/Z\), not against \(\nu\).

For the regular sector, (2) splits by the **ordered first unmatched soft pair** with
\[
 1-\prod_{i\in I}h_i=\sum_{r=1}^{k}(1-h_{i_r})\prod_{a<r}h_{i_a},\quad
 i_1<\cdots<i_k.
\]
This retains original signs and does not double count an overlapping set of low poles. It also makes clear that the two-row signed/unsigned bound cannot simply be iterated by taking a power of a vacuum expectation: one raw Pf top is shared by all contractions, and the pointwise removal of *distinct* pair factors permits saturation.

## What this changes in the proof plan

To generalize the moderate/deep two-row bound to all physical source words, separate the regular terms (2) from the true exceptional source minors. For each allowed degree a vanishing estimate or a reflection-compatible sign estimate for these strata is needed in the original normalization on classes where they contribute. The density \(\nu\) and any of its massless inverse/Fejér bounds alone contain no information about a raw saturated numerator on a stratum where \(p_0\) is identically zero. A gauge/topological suppression argument or an exact source-selection rule must be supplied; an auxiliary positive mass must not be substituted for the physical theory. The canonical cutoff-uniform bound in these strata is not proved here.

The exact checker independently compares the Pfaffian of the original bordered matrix with the pair expansion and the independently assembled filtered covariance. It passed 7,800 finite-field assertions with nontrivial skew basis rotations and exact zero strata. These fixtures verify algebra and sign conventions, not the prevalence or physical sign of a gauge stratum.
