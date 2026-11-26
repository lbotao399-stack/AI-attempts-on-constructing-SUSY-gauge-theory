# An exact second-step reduction to the embedded final sites

On each intermediate $3^4$ cell retain its center. For the orthogonal projection $P$ onto the other 80 sites per cell, with every spin and adjoint color present, the original second lift satisfies on the range of $P$
$$
 \operatorname{Re}(PL_2P)\ >\ I/4608,\qquad |m|\le1/2592 .
$$
This estimate holds pointwise in both gauge fields on every torus admitting two ratio-three blocks. Thus all possible zeros and the oriented Pfaffian sign of the joint two-level Majorana matrix reduce by exact elimination to a matrix with twelve components per final site. [Source matrices, equations (3)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md) · [Exact integer certificate](certify_anchor_complement.py) · [Independent AI scope review](anchor_complement_review.md)

## Shortest-path variance on an anchor cell

Use the first block $Q_1$, fine spinor $x$, intermediate spinor $y$, Wilson kinetic form $W$ and residual norm $B=\|Q_1x-\sqrt3 y\|$ of the [one-class estimate](gauge_orbit_mean.md). In the path variance on a fine three-cell $C$, telescope its endpoint spinor to its root. In the Hilbert space of uniformly chosen endpoints and conditional shortest paths, use the triangle inequality over the four path depths before applying Cauchy–Schwarz. At each depth, the total number of endpoint visits with the site normalization 81 restored is respectively $80,72,48,16$. The numbers of equivalent directed edges at those depths are $8,48,96,64$. Every endpoint chooses its path with its inverse-factorial weight. Signed coordinate permutations therefore give per-edge coefficients $10,3/2,1/2,1/4$. The corresponding path increments have squared norms at most these coefficients times the respective sums of squared bond differences. Cauchy–Schwarz over depths yields
$$
 \|x_C\|^2-\|(Q_1x)_C\|^2
 \le 2(10+3/2+1/2+1/4)W_C=(49/2)W_C .
$$

Let $A$ denote the union of the central fine $3^4$ cells in the $9^4$ boxes. If $Py=y$, the anchor component of $Q_1x-\sqrt3y$ is exactly that of $Q_1x$. Use one twenty-fifth of its squared norm and the preceding variance bound. Writing $W_A$ for the sum of kinetic energies internal to the anchor cells gives
$$
 W+B^2\ge W-(49/50)W_A+\|x_A\|^2/25 .
$$
Every retained kinetic coefficient is positive. Replace each transported difference by the scalar difference of pointwise spinor norms and discard the bonds between distinct nine-cells. The thermal seam causes no change to this reverse triangle inequality.

## The 6,561 integer inequalities

In one box $[-4,4]^4$ use the scalar Neumann graph Laplacian with edge conductance $1/100$ inside $[-1,1]^4$ and $1/2$ on every other internal bond. Its quadratic form is the sum of conductance times squared difference on undirected edges. Add potential $1/25$ on $[-1,1]^4$ and call the resulting real symmetric matrix $H$. The positive integer vector $v$ in the certificate has 70 values, one for each sorted tuple of four absolute coordinates. Direct integer evaluation on the entire box gives
$$
 \min_x\{2160(100H v)_x-100v_x\}=4{,}839{,}420 .
$$
For any scalar $f$, substitute $f_x=v_x(f_x/v_x)$ in the edge form. Subtracting the diagonal form with entries $(Hv)_x/v_x$ leaves the sum on internal edges of conductance times $v_xv_y|f_x/v_x-f_y/v_y|^2$. It follows that $H>I/2160$ on every scalar field. Summing over boxes proves $W+B^2\ge\|x\|^2/2160$. Consequently
$$
 W+B^2+m\|x\|^2\ge(W+B^2)/6,\qquad
 \sqrt3\|y\|\le\|x\|+B\le(\sqrt{2160}+1)\sqrt{W+B^2}.
$$
Since $2160<47^2$, the first expression exceeds $\|y\|^2/4608$ for $y\ne0$. Add $\|Q_2y\|^2$ and substitute $x=\sqrt3 L_1^{-1}Q_1^\dagger y$ in the exact joint quadratic form. The first Schur row vanishes, giving the claimed inequality for the compression of $L_2$.

## Pfaffian, retained sources and locality

Eliminate the fine field with $L_1$, then eliminate the noncentral intermediate fields with $PL_2P$ restricted to their space. Both steps are unit-determinant triangular congruences on the charged antisymmetric matrices. Each eliminated Pfaffian divided by its own charge-form Pfaffian is real and positive by straight-line homotopy to the identity in the charge-compatible accretive matrices. Reordering whole twelve-component sites preserves orientation. On the complementary center space the resulting matrix is exactly
$$
 (I-P)L_2(I-P)-(I-P)L_2P(PL_2P)^{-1}PL_2(I-P).
$$
Its kernel reconstructs the full kernel: add the unique noncentral component $-(PL_2P)^{-1}PL_2(I-P)y$ to the retained center vector $y$, then recover the fine component by the first Schur equation. At most twelve times the number of final sites can be singular values of $L_2$ at or below $1/4608$. Indeed every vector in the range of $P$ has full image norm strictly above this bound times its norm, so a larger right singular subspace would intersect that range. The same min–max bound holds for low eigenvalues of the Hermitian part. For original Grassmann source rows the same two Gaussian eliminations retain the shifted rows, the eliminated inverse contractions and their contact exponentials, including at a zero of the surviving matrix.

For the joint eliminated matrix on $(x,Py)$, the bounds above give $\|x\|^2+\|y\|^2\le2928(W+B^2)$ and a Hermitian lower bound $1/17568$. Its nonzero entries join only equal or adjacent nine-cells. The source joint matrix has uniformly bounded norm by the finite Wilson stencil, the contraction bounds on both blocks and the displayed bare mass cap. For any uniform upper bound $M$ on this norm and $\alpha=1/17568$, the norm of identity minus $\alpha/M^2$ times the eliminated matrix is at most $\sqrt{1-\alpha^2/M^2}$. Its Neumann series begins at graph-distance order in each off-diagonal block. This yields exponential decay of the eliminated inverse, the induced center operator and contractions through eliminated slots. Zeros of the center operator and the signed normalization of its physical source integral remain to be controlled.
