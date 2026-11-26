# A parity bound on the angular entropy in the Wilson mass estimate

In the [correlated forest trial](correlated_forest_mass.md), the per-site tangent determinant contribution $\tfrac12\log56$ can be replaced by
$$
\inf_{h\ge0}2^{-h}\log a_h,\qquad a_0=8,\quad a_{h+1}=a_h^2-8 .
$$
In particular depth two gives $\tfrac14\log3128$. At the inverse-coupling mass coefficient $u=4777/10000$, the optimized forest exponent is strictly negative at depth two and strictly positive with the earlier constant. Thus the bare and funded source estimates hold throughout the closed range $m\ge-4777/(10000\beta)$ at large cutoff. Under the existing nonzero-translation and four-supercharge hypotheses a nonpositive physical mass trajectory must satisfy
$$
\liminf_{N\to\infty}\frac{-m_N}{g_N^2}>\frac{4777}{40000},
\qquad g_N^2=4/\beta .
$$
The strict inequality follows from the strict forest rate and continuity in $u$. [Source estimates](funded_separated_sources.md) · [Necessary physical condition](../signed_window/necessary_mass_for_supercharges.md)

**Complete the tangent planes.** On the high-amplitude witness set $S$ of the original open Neumann rectangle of volume $v$, the real symmetric block adjacency $A$ has edge blocks $P_i^T R_{ij}P_j$ between its two-dimensional tangent planes. The singular values of each such block are $1,|n_i\cdot R_{ij}n_j|$: the two planes in three dimensions share a line and the cosine of their other principal angle is the absolute cosine between their normals. The trace norm of the difference to a nearest orthogonal map is $1-|n_i\cdot R_{ij}n_j|\le|n_i-R_{ij}n_j|^2/2$. The sum over retained edges is $O(v/\beta)$ by the witness energy bound.

Fix a pinching depth $h$ and a positive $\tau$ first. Pad the complement of $S$ with isolated two-dimensional sites. Complete its missing edges by arbitrary orthogonal maps. At high-site deficit $\alpha v$ this changes the adjacency by trace norm $O(\alpha v+v/\beta)$. For fixed $h$, trim the outer layers to side lengths divisible by $2^{h+1}$ and impose periodic boundaries on the remaining rectangle; use isolated sites in the trimmed part. This costs trace norm $O(2^h v/B)$ for original side lengths between $B$ and $2B$. Both endpoints of the comparison have operator norms at most eight, and their straight interpolation does as well. For $a=8+\tau$, differentiating $\log\det(aI-A)$ along this interpolation bounds its change by the trace norm difference divided by $\tau$. Each isolated tangent site contributes $2\log a$. The resulting errors in the normalized determinant vanish after $\alpha\downarrow0$, $\beta,B\to\infty$ at fixed $h,\tau$. This comparison places no condition on the plaquette flux of the completed bonds.

**Parity compression.** On the completed periodic rectangle let $A$ now denote the nearest-neighbor adjacency with its real orthogonal links. The checkerboard transformation sends $A$ to $-A$. Therefore
$$
\log\det(aI-A)=\tfrac12\log\det(a^2I-A^2).
$$
Separate the vertices according to the parity of **each** of their four coordinates. The determinant of the positive definite matrix $a^2 I-A^2$ is bounded above by the product of its sixteen principal block determinants by the Hadamard–Fischer inequality. In each block the eight backtracking walks contribute $8I$. A walk using two distinct coordinate directions leaves the block. The other walks are axial double steps with transport the ordered product of their two orthogonal links. Thus each principal block is exactly $(a^2-8)I-A'$, where $A'$ is again an orthogonal-link nearest-neighbor adjacency on a torus of half the side lengths. The reverse edge has the transpose transport. [Integer stencil replay](check_dyadic_forest.py)

Iterate this argument $h$ times, starting from $a_0(\tau)=8+\tau$ and taking $a_{i+1}(\tau)=a_i(\tau)^2-8$. At the last level Hadamard's diagonal bound gives $\log\det(a_h I-A^{(h)})\le \dim(A^{(h)})\log a_h$. The sum of these dimensions over the residue classes is the original dimension. Consequently the normalized upper bound is $2^{-h}\log a_h(\tau)$. For each fixed $h$ take the witness limits first and $\tau\downarrow0$ next; then take the infimum over $h$. This only requires finite depth at any fixed strict mass margin.

**Sign of the rate.** If $s$ is this upper entropy, the same forest integration as in the correlated trial gives the limiting upper exponent
$$
2\lambda u+s+3\log\!\frac3{3+4\lambda}.
$$
For $0<u<2$ put $x=2/u$. At the minimum $\lambda=3(x-1)/4$ the exponent equals $3(1-1/x)+s-3\log x$. The endpoint is therefore $2/x$ for the unique root $x>2$ of $\log x-s/3=1-1/x$. For the stated rational witness $x=20000/4777$, the comparisons are
$$
e^{6(1-1/x)}>x^6/56,\qquad
e^{12(1-1/x)}<x^{12}/3128 .
$$
The rational checker sums terms through degree 40. At positive argument $t<42$ it bounds the remaining tail by $t^{41}/[41!(1-t/42)]$. These strict inequalities leave a positive margin for the original finite-rectangle errors and for choosing the auxiliary mass larger than $u$. [Exact rate replay](check_dyadic_forest.py)
