# Saturated Ward cofactor across a sparse active-set cut

Use the original fixed-negative-mass endpoint domain \(m=-d\),
\(d_0\le d\le1/2592\), \(d_0>0\), both AP arcs, and the regular
resolvent and saturated cofactor of
[the fixed-reference Ward estimator](regular_reference_ward_moments.md).
Let \(K\) be its reduced skew contraction on the active-site space;
each entire active site contributes an even number of indices.
All bounds below hold pointwise even if the original Pfaffian is zero.

## A trace-norm cut estimate with no inverse

For a complex skew contraction \(B\) of even size write
\(\mathcal C(B)=\operatorname{Pf}(B)B^{-1}\) with the polynomial
extension at singular \(B\). Skew unitary congruence to two-dimensional
singular blocks gives \(\|\mathcal C(B)\|\le1\). For two such
contractions \(B_0,B_1\) in the same space and arbitrary source columns
\[
 \left|u^T\bigl(\mathcal C(B_1)-\mathcal C(B_0)\bigr)v\right|
 \le \tfrac12 \|B_1-B_0\|_1\,
    \sqrt{\|u\|^2\|v\|^2-|u^\dagger v|^2}.
 \tag{1}
\]
Here the norm on matrices is nuclear. To prove it, choose a unitary
\(W\) taking the first two coordinate vectors to an orthonormal
Hermitian basis adapted to the span of \(u,v\). In the transformed
skew matrix \(W^\dagger B\overline W\) the pairing reduces, up to
a determinant phase of modulus one and the two-dimensional wedge
coefficient, to one cofactor entry. This entry is the Pfaffian of
the complementary principal compression, up to sign. The nuclear
norm of the compressed difference is at most \(\|B_1-B_0\|_1\).
Along their convex segment the compressions are skew contractions.
The polynomial derivative
\(D\operatorname{Pf}(M)[L]=\tfrac12\operatorname{Tr}(\mathcal C(M)L)\)
and trace duality prove (1). The derivative is zero for empty
compression; the formula is valid through every singularity.

Partition the complete active sites into \(A\) and \(B\), and put
\(K^0=K_{AA}\oplus K_{BB}\). This is again a contraction, and
\(P_A\mathcal C(K^0)P_B=0\): deleting one row/column in each block
leaves odd block sizes. With \(u=J^TA_*^{-1}r_1^T\) and
\(v=J^TA_*^{-1}r_2^T\), keeping their original ordered rows, this yields
\[
 |u^T\mathcal C(K)v|
 \le \|u\|\,\|v\|\,\|K_{AB}\|_1+
       \|u_A\|\|v_A\|+\|u_B\|\|v_B\|.
 \tag{2}
\]
The identity \(\|K-K^0\|_1=2\|K_{AB}\|_1\) is independent of the
complex phases. This estimates the actual saturated numerator,
not a divided Green function.

## Geometric consequence for either original AP clock

Let \(R\ge1\) and take periodic four-dimensional stencil distance.
Suppose the two collections of active sites within distance strictly
less than \(R\) of the two gluino source slices lie in disjoint
components of the graph on active sites with joins at distance
strictly less than \(R\). Take \(A\) as the union of components
touching the first collection. Then there are no joins across
the cut; \(A\) has distance at least \(R\) from the second slice
and \(B\) has distance at least \(R\) from the first slice.
If either collection is empty the same choice, possibly empty,
still works. Both AP arc directions are included in the periodic
distances; a collar on just one arc need not satisfy this condition.

The regular inverse at fixed \(d_0\) has off-diagonal block kernel
norm bounded by \(C_{d_0}e^{-a_{d_0}\operatorname{dist}}\).
Uniform polynomial shell counts and Schur's test then give
\[
 \|u_B\|+\|v_A\|\le C_{d_0}e^{-a'_{d_0}R}(\|r_1\|+\|r_2\|),\qquad
 \|K_{AB}\|_1\le C_{d_0}|S|e^{-a'_{d_0}R}.
\]
For the second bound the onsite part of \(K\) has no off-diagonal
block, and its rank is at most the fixed internal dimension times
the number of active sites \(|S|\). The row norms are bounded in
the original spatially averaged convention. Returning to the
complete degree-two estimator, including its regular direct term,
gives on this event
\[
 \left|\frac{p_{12}}{|p_*|}\right|
 \le C_{d_0}\left(e^{-a'_{d_0}(t-1)}
                   +(1+|S|)e^{-a'_{d_0}R}\right).
 \tag{3}
\]
The field need not be regular in its physical Pfaffian. In
particular, any non-small row at fixed negative mass requires a
chain of \(\log N\)-near active sites spanning the original
macroscopic separation, for a sufficiently large coefficient in
\(R=C_{d_0,M}\log N\) and a specified polynomial size \(N^{-M}\).
The condition applies separately to each lag/translated pair before
taking the required averages; it can be applied jointly only by
actually controlling the corresponding chain events.

The available global active fraction \(O(\beta^{-2})\) does not
prove that these chains are unlikely. A small fraction can form a
single spanning path, and radius \(\log N\) uses many more lattice
sites than a fixed mask cell. No transfer of this conditional
suppression to a nonzero signed mean, to tuned masses with \(d\to0\),
or to a Ward sign is asserted. The next probabilistic target is
an active-set linking bound under the actual regular-reference
measure, not smaller individual Pfaffian pivot denominators.
