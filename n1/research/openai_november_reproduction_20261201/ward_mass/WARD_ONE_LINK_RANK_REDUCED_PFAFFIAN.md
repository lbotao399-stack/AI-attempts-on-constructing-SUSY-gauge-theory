# Local Pfaffian extraction without dividing by a target Pfaffian

A single original adjoint hopping link acts on the two 12-component Majorana endpoints, with the original AP sign in its block. Write its variation \(M=M_0+J W J^\top\), \(W\) skew, with \(J\) the \(r=24\) endpoint embedding. If \(M_0\) is invertible set \(Q=J^\top M_0^{-1}J\). Exact skew Schur elimination gives
\[
 \operatorname{Pf}M=\operatorname{Pf}M_0(-1)^{r/2}
 \operatorname{Pf}\begin{pmatrix}Q&I_r\\-I_r&W\end{pmatrix}.
\]
This formula uses one base factorization and 24 selected solves; each new angle uses a 48-row Pfaffian. It works when the target is singular, including \(W=0\). Ordered two-source coefficients use an augmented skew matrix with two source pins and a zero source-source block; include both appended coordinates in the changing subspace if the link also changes the pins. Pad the embedding to even size if necessary. Use the correct original Grassmann coefficient sign for the augmentation. A nonseparable total source is not a single pair of arbitrary pins.

A singular base is also allowed. Under an oriented congruence reduce \(M_0\) to \(\operatorname{diag}(A,0_k)\), \(J=(J_f,J_z)^T\), with \(A\) nonsingular skew. Eliminate \(A\) in the exact bordered array
\[
 \begin{pmatrix}M_0&J&0\\-J^\top&0&I_r\\0&-I_r&W\end{pmatrix}.
\]
The auxiliary two-block Pfaffian is \((-1)^{r/2}\) and its Schur complement is \(M\). Thus compute \((-1)^{r/2}\operatorname{Pf}A\) times the Pfaffian of
\[
 \begin{pmatrix}
 0_k&J_z&0\\
 -J_z^\top&J_f^\top A^{-1}J_f&I_r\\
 0&-I_r&W
 \end{pmatrix}
\]
and undo the congruence determinant. The reduced size is \(k+2r\); if \(k>r\) the polynomial is identically zero by rank. The scheme passed 105 exact signed fixture comparisons against direct recursive Pfaffians, including base and target zeros.

At \(N=36\), storing the original dense inverse at eight bytes per entry is about \(3.25\) PB. Sparse selected solves need their own fill/precision analysis and rigorous pivot certification. This is an exact per-link reduction, not an executed full production measurement or a mixing theorem.
