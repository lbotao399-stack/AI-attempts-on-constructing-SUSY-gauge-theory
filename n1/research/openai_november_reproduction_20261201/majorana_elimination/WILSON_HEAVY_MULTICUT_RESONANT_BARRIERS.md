# Multiple cut barriers in an original heavy resonant Pfaffian cofactor

Use the [original native defect Schur variables](WILSON_HEAVY_NATIVE_DEFECT_CLUSTER_SCHUR.md), at \(m=-1/2\) with the physical AP seams. The reduced complex skew matrix \(S\) is a contraction. Divide the original physical cofactor by the magnitude of the nonsingular regular Pfaffian, as in the [split estimate](WILSON_HEAVY_SPLIT_RESONANT_COFACTOR.md). No inverse of \(S\), assumption about its physical orientation, or comparison to the integrated signed partition is made.

Partition defects into ordered groups \(0,\ldots,m\), each retaining complete site spin/color coordinates and hence even dimension. Let \(S_0\) be the diagonal-block part. Suppose that at least \(k\) of its skew singular-value pairs are at most \(a<1\). Take \(2p\) fixed ordered reduced pin columns in their specified groups; after separate unitary congruences, complementary compression deletes a pin direction from the appropriate group for every column. If pins in a group are dependent, the cofactor vanishes; otherwise extracting the exterior volume costs at most the product of their norms.

For cut \(b\in\{0,\ldots,m-1\}\), let \(n_b\) count all deleted columns in groups up to and including \(b\), and let \(\mathcal B=\{b:n_b\text{ is odd}\}\). Choose radii \(R_b\ge1\). For \(i<j\) set \(q_{ij}=\prod_{b=i}^{j-1}R_b\). Define \(J_R\) as the real symmetric scalar matrix with zero diagonal and off-diagonal \(q_{ij}\|S_{ij}\|\), and let
\[
 t_R=2\sum_{i<j}q_{ij}\|S_{ij}\|_1,\qquad
 r_R=\min(1,a+\|J_R\|).
\]
Then the undivided cofactor for these pins, denoted by \(\operatorname{Cof}_{S}\), obeys
\[
 \left|\operatorname{Cof}_{S}\right|
 \le
 \left(\prod_{\text{pins }v}\|v\|\right)
 r_R^{(k-p)_+} e^{t_R/2}\,
 \prod_{b\in\mathcal B}R_b^{-1}.
\]
This supplies a multiplicative barrier test across *every* cut of odd deleted parity, even through arbitrary intermediate resonant groups. Two marks in different groups make every cut between them an odd cut. Single-cut results can still be better when the off-block trace budget is large.

## Proof

Multiply each upper off-diagonal block \(S_{ij}\) by \(\prod_{b=i}^{j-1}z_b\), and its transpose block by the same factor. The compressed skew Pfaffian is a polynomial \(F(\mathbf z)\), including at physical zeros. A monomial from a perfect matching has a number of edges crossing any cut congruent to the remaining dimension on its left modulo two. The original left group dimensions are even, so for \(b\in\mathcal B\) that exponent is odd and at least one. Hence \(F\) is divisible by \(\prod_{b\in\mathcal B}z_b\). Apply the maximum modulus principle successively to the quotient on the polydisc of radii \(R_b\).

On its boundary the off-block perturbation of the complementary diagonal part has trace norm at most \(t_R\) and operator norm at most \(\|J_R\|\). The latter follows by applying the matrix of scalar block-norm bounds to the vector of block lengths. The trace-norm bound sums rectangular off-block singular values and their transposes; compression cannot increase it. By the same codimension-\(2p\) min-max argument as in the [split cofactor](WILSON_HEAVY_SPLIT_RESONANT_COFACTOR.md), at least \(2(k-p)_+\) singular values of the diagonal complementary matrix are at most \(a\). They remain at most \(a+\|J_R\|\) after the perturbation. For the remaining factors use the diagonal complementary matrix's contraction norm. If \(E\) is the off-block perturbation, the singular values in decreasing order satisfy \(s_j(S_0^{\mathrm{comp}}+E)\le1+s_j(E)\), by restricting to a right singular subspace on which \(E\) has norm at most \(s_j(E)\). Therefore the product of singular values larger than one has square root at most \(\exp(\|E\|_1/2)\). Complex skew singular values are paired, and the absolute Pfaffian is the square root of the singular-value product. Combining the soft and large factors yields the estimate uniformly on the polydisc.

The barrier count is sharp already in a chain of two-coordinate skew groups. Keep an internal pair in each group, with one edge of weight \(\eta_b\) from its second coordinate to the first coordinate of the next group. Delete the first coordinate of the first group and the second coordinate of the last. The only nonzero matching of the remaining chain uses all bridges, so the bordered cofactor has magnitude \(\prod_b|\eta_b|\), even when every internal pair is arbitrarily soft. This example is an algebraic control and does not identify the original gauge distribution of the bridge sizes.

## Original marked use

Expand each physical transported source in its group projections and keep the regular contraction term and spills from the original Schur identity. Apply the barrier estimate only to surviving defect-attached pins. The regular-exponential kernel gives actual estimates for \(S_{ij}\) between separated defect groups, with no volume factor in the individual operator norm. The trace budget above must still be checked on the full selected groups. No density weight or sign is inferred from this pointwise estimate. In particular the result does not control the probability of multiple useful barriers, the signed complement or \(P_N(-1/2,4\log N)\).

[Exact replay](check_heavy_multicut_resonant_barriers.mjs): 1,024 cofactor polynomials reproduce the weighted recursion and mandatory exponent parities, including mixed pin placements.
