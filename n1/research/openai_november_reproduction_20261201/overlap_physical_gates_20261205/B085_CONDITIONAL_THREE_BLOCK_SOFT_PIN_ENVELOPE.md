# Three-block regularized bordered Pfaffian envelope at soft poles

Conditional B08.5 algebra; companion to the source-dressed linked logarithm and the existing two-block repaired Schur envelope. This statement uses one verified gapped full repair (same AP seam and original gauge regulator). It places **no local Schur spectral gap** on the marked defect blocks. It provides an absolute envelope for the genuine connected raw ordered source polynomial, including singular local blocks.

## Exact dotted Pfaffian block bound

Let \(M\) be skew complex on three standard-ordered blocks of even size, with \(\|M_{ii}\|\le1\). For \(i<j\), let \(E_{ij}=M_{ij}\), put a scalar \(z_{ij}\) on both associated off-diagonal blocks, and write \(x_{ij}=\|E_{ij}\|_1\). The coefficient of degrees \(k_{ij}\) in the exact Pfaffian obeys
\[
 |[z^{\mathbf k}]\operatorname{Pf}M(z)|\le
   \prod_{i<j} e_{k_{ij}}(s(E_{ij})),
\]
where \(e_k\) is the elementary symmetric polynomial in the singular values. To prove it, regard the Pfaffian as the volume coefficient of the exponential of the skew 2-form. Each right-off-diagonal 2-form has its own SVD
\(\sum_\alpha s_\alpha u_\alpha\wedge v_\alpha\), with unit singular vectors in its two vertex spaces (conjugate the right factor from the matrix SVD as needed for the bilinear wedge). Exponentiating selects distinct \(\alpha\)'s at a pair, canceled factorial included. At a vertex each resulting term wedges the chosen unit legs from all incident pairs. Unlike the two-block SVD argument, the different edge bases need **not** be orthogonal to each other. Their wedge volume is at most one by Hadamard; if it is zero the term is zero. Otherwise an orthonormal frame of their span leaves precisely the Pfaffian of a skew compression to its orthogonal complement, times that wedge volume and a unit phase. The compressed block still has norm at most one, so the Pfaffian magnitude is at most one by its determinant square. Fixed ordering controls the actual sign but all discarded phases are used solely to bound an absolute envelope. Summing selected singular sets proves the coefficient bound.

Only tuples with even degree at each vertex survive. With three even vertex sizes, the three edge degrees must all have the same parity. Subtract the three two-block-times-single-block exact Pfaffians and add twice the fully decoupled Pfaffian (all with fixed block order and unaltered local blocks). Then the monomials retained are precisely the ones whose support connects all three vertices. The absolute connected remainder at \(z_{ij}=1\) is at most
\[
 \prod_{e}\sinh x_e+
 \sum_{\text{edge pairs }e,f \text{ spanning a tree}}
       (\cosh x_e-1)(\cosh x_f-1)\cosh x_g ,
\]
where \(g\) is the remaining edge. Indeed \(e_k(s)\le x^k/k!\); odd tuples require a triangle, and even tuples require at least two distinct edges represented at least twice. Even tuples containing all three edges are allowed to be counted three times in this upper bound. The leading terms pay a triangle or a doubled tree, including unequal gaps and a vanishing direct-defect connector. No quotient by a possibly zero local Pfaffian is formed.

## Exact conditional attachment to the ordered source

Let \(A_0=C D_0\) denote the original convention's skew matrix on a genuinely repaired full AP history. On the target field explicitly assume a verified representation of the perturbation as \(U B U^{\mathsf T}\), with \(B=B_1\oplus B_2\) invertible skew on the chosen nonzero update ranges and \(U=(U_1,U_2)\). A local link change in the literal overlap sign is not automatically supported or low rank in this sense; neither this representation with two separated supports nor any geometric decay of its connectors is claimed for an arbitrary literal overlap link pair. (A rank-changing field can use its actual nonzero ranges separately; do not count a rank-zero mode as invertible.) Let \(V\) comprise a fixed ordered even family of Grassmann pin columns. Form the exact skew augmentation in block order
\[
 \begin{pmatrix}
 A_0&U&V\\ -U^{\mathsf T}&B^{-1}&0\\ -V^{\mathsf T}&0&0
 \end{pmatrix}.
\]
Eliminating \(B^{-1}\) by a triangular congruence gives the physical bordered cofactor with \(A_0+UBU^{\mathsf T}\) and the unchanged pins \(V\), multiplied by \(\operatorname{Pf}(B^{-1})\). Moving the even update block past the even pin block gives no permutation sign. Eliminating the **full** \(A_0\) instead gives \(\operatorname{Pf}(A_0)\) and a three-block skew matrix \(M\): its defect blocks are \(B_i^{-1}+U_i^{\mathsf T}A_0^{-1}U_i\), pin block is \(V^{\mathsf T}A_0^{-1}V\), and crosses are \(U_i^{\mathsf T}A_0^{-1}U_j\) and \(U_i^{\mathsf T}A_0^{-1}V\). The exact exterior derivative/Berezin pin convention fixes the overall ordered coefficient sign. Neither elimination replaces Pfaffians by absolute weights.

For each \(M_{ii}\) choose a unitary skew Takagi basis of magnitude pairs \(\sigma_{\alpha}\) and perform the skew congruence by \((\sigma_\alpha+\eta_i)^{-1/2}\) on both vectors of each pair, \(\eta_i>0\). The pin block can be treated identically, even if singular or zero. This gives local norm at most one and cross nuclear norms at most \(\|E_{ij}\|_1/\sqrt{\eta_i\eta_j}\), with known unit phases and real modulus scale \(\Pi_i=\prod_{\text{pairs }\alpha}(\sigma_\alpha+\eta_i)\). Multiply the connected estimate by \(\prod_i\Pi_i\) and the unchanged absolute reference ratio \(|\operatorname{Pf}(A_0)/\operatorname{Pf}(B^{-1})|\) to get the absolute bound in original marked units. When the repair's full inverse decays across the three supports, the actual cross norms inherit it. If the source consists of widely separated pins, treating all pins as one vertex may be too coarse; retain its actual support and do not claim separate decay across it. Coincident pins are kept in their exact order; a nonlinear source coefficient can be handled termwise by its actual ordered Grassmann expansion, rather than replacing it by a product of separately normalized marks.

This controls a truly connected raw multi-defect marked remainder through local soft poles, not a normalized conditional current ratio. Does not show that a typical fixed-heavy configuration admits the required repair or that soft-center exceptional volume is negligible. Absolute values in the bound do not license unsigned replacement of the original AP Pfaffian.


Exact zero-local-block fixtures show both leading types are necessary. For a triangle of three two-dimensional blocks, take one rank-one bridge per pair and choose the two incident unit legs at each vertex on distinct local axes; the sole perfect matching has magnitude \(x_{12}x_{23}x_{13}\). For a doubled tree, take a four-dimensional center with two distinct axes for each of two rank-two bridges to two-dimensional leaves, zero leaf-to-leaf bridge and all local blocks zero. The sole matching has magnitude \(s_{12,1}s_{12,2}s_{13,1}s_{13,2}\). The examples are exact skew-algebra controls, not physical native sign fixtures.
