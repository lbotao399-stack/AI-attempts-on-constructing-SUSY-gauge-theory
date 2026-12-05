# Sparse exact fifth-link adjoint-minor average

This implements the algebraic no-axis-repetition option in WARD_NATIVE_NONFLAT_EXTERIOR_SUFFICIENCY. Keep the native fifth link at clock 3, with the prior extra-link polynomial and exact source-origin audit. After eliminating the 24-dimensional original block, put \(G=\mathrm{diag}(R-I,R^{-1}-I)\) for its two oriented color factors. In one fixed original spectator reconstruction point and one marked-source cubature point the bordered correction reads
\[
 B_G=\begin{pmatrix}I+XG&y\\ HG&\gamma\end{pmatrix}.
\]
Its coefficients $X,y,H,\gamma$ are extracted before changing the fifth quaternion, in the original AP/sign convention. This identity does not by itself certify any particular code path extracting those coefficients.

Expand in the six \(G\)-carrying columns while retaining the untouched identity columns. For a selected set \(S\) of columns, deleting their unselected identity rows and columns carries positive cofactor sign; Cauchy–Binet on the selected product gives the exact formula
\[
 \mathbb E\det B_G=
 \sum_{S,K:\ |S|=|K|}\!
  \mathbb E \det G_{K,S}\,
  \det\begin{pmatrix}X_{S,K}&y_S\\ H_K&\gamma\end{pmatrix}.
\]
Each $K,S$ has separately equal cardinality in both orientation blocks, otherwise the corresponding minor is zero. In a given block size three is zero (\(R-I\) has rank at most two), so this leaves \((1+9+9)^2=361\) candidates. Only 97 may be nonzero under the axis average (exact zero masks follow from parity and the Kronecker contractions below). For the vacuum, omit the last row and column from the bordered coefficient. In particular no inverse of \(I+XG\) is needed, and a generic single determinant of \(\mathbb E G\) does not give the same answer.

Write \(x=|v|^2=1-b^2\), the quaternion being \((b,v)\). The entries of first minors are combinations of \(2v_i v_j\), \(-2x\delta_{ij}\), and \(\pm2b \epsilon_{i k j}v_k\) with the native orientation sign. Second minors are signed complementary entries \(4v_i v_j\), third minors zero. In multiplying one minor from each orientation, the axis expectation uses only the ordinary second and fourth spherical moments and kills odd component powers. At fixed \(x\) the result is an explicit degree-two polynomial in \(x\), since any surviving \(b^2x\) becomes \(x-x^2\). At the *actual* independent fifth radial pure-Wilson law, the same table is evaluated entirely using \(1,E_W x,E_W x^2\), retaining all complete Pfaffian effects via the minors. A frozen radius uses \(1,x,x^2\) and the same table. For many original readers with the same \(X\), the weighted expansion of \(D(X)=E\det(I+XG)\) and its first matrix derivatives can be reused: \((\partial_{X_{ij}}D)=(E[G\,\operatorname{adj}(I+XG)])_{ji}\). Thus each original readout is \(\gamma D-H\,E[G\,\operatorname{adj}(I+XG)]\,y\), with no further sampling or inversion of a fifth-link block.

The exact verifier compares the 361 moment entries and 72 independent bordered determinants to direct exact axis-by-radius quaternion quadrature, 433 comparisons over one prime. Radial moments in that check use a two-node rational comparison law; actual Wilson moments come from the directed radial Gaussian construction. This is a reduction of the original quantum conditional raw coefficients, not a new normalization or a claim of physical nonflat numerical signs.
