# Independent review of the Wilson patch Pfaffians and their signed normalization

OpenAI Codex AI scope review of the calculation on the funded October Wilson lattices. At fixed gauge field the outside Berezin integral selects a principal skew matrix in the original coordinate basis, with its orientation sign and the common unit-modulus charge normalization. For side at least four the eight nearest-neighbor blocks occupy distinct sites. In each axis the positive and negative spin projectors have sum one and orthogonal ranges, including after applying the common unitary charge matrix to both. Thus the squared norm of every full row is $z^2+4$, where $z=4+m$. Restricting columns decreases it. A complexified product of $k$ ordered left rotations has adjoint operator norm at most $\exp[2t(1+d)^P\sum|\operatorname{Im}z_j|]$, also for a reversed link. Hadamard on the determinant of the $2q$-coordinate block, followed by its square root, raises this factor to $q$. Cauchy's formula has no $k!$ since the $k$ complex variables each occur with derivative order one. The minimizing common radius quoted in the paper gives $[2\mathrm e qt(1+d)^P]^k$. The parity count of the attaining sublattice is $[(2B+1)^4+1]/2$. Each spatial wrap outside that interval separates the two endpoint layers by at least two bonds under the stated side condition. Every retained site therefore contributes precisely $z^6$.

For the entire coordinate sum put $A=CD_W(m)$ and $V$ equal to the total number of sites. With the original unit coordinate wedge norm,
$$
 \omega=\sum_{i<j}A_{ij}e^i\wedge e^j,qquad
 \frac{1}{q!}\omega^{\wedge q}
  =\sum_{|I|=2q}\operatorname{Pf}(A_I)e^I.
$$
In a unitary congruence normal form the $6V$ skew blocks have amplitudes $\sigma_j$, each counted twice by the singular values. Thus the squared norm of this $2q$-form is the elementary symmetric polynomial of order $q$ in the $\sigma_j^2$, while $\sum_j\sigma_j^2=\operatorname{Tr}(A^*A)/2=6V(z^2+4)$. Maclaurin's inequality followed by Cauchy–Schwarz gives
$$
 \sum_{|I|=2q}|\operatorname{Pf}(A_I)|
 \le\binom{12V}{2q}^{1/2}\binom{6V}{q}^{1/2}(z^2+4)^{q/2}.
$$
This includes singular matrices and both endpoints. On summing through $q=V$ the $5^{-2q}$ and $5^{-q}$ weights supply the factor $(6/5)^{9V}$ and the removed maximum $[5^{3/2}\sqrt{z^2+4}]^V$ exactly as stated.

In the original thermal transfer the periodic spatial comparison determinant has each spatial momentum factor $(z-u)^6$, where $u$ is the sum of the three momentum cosines. Its twist is periodic even when the original spatial spin seam is twisted. The additional singlet polynomial in the lower trace bound is at least one. For the normalized periodic momentum average $\overline u=0$ by geometric-series cancellation. The chord bound $\overline{\log(z-u)}\ge\tfrac12\log[(z-3)(z+3)]$ therefore yields the stated denominator for $z>3$. Its exponent is $3V$, including the temporal trace power. I checked the final strict inequality at $z_\pm=4\pm1/2592$ by rational arithmetic:
$$
 (6/5)^{18}\,125\,(z_+^2+4)/(z_-^2-9)^6
 =\frac{186826934461933652926790030124355062547183711897232867328}
 {329313205538683538575005822649027858018509515655517578125}
 <(19/25)^2.
$$
After division by the actual signed partition, the pointwise bound is relative to the pure bare probability; conditional Jensen and summation give the stated almost-everywhere bound at every subsequent positive gauge push. [Source normalization and transfer minorization](wilson_majorana_transfer_compression.md)

**Extension through $3V$ retained coordinates.** Every periodic spatial side has length at least four. Hence each cosine has mean zero and second moment $1/2$, and the independent-axis average gives $\overline{u^2}=3/2$. For $z>3$ the scalar log series converges uniformly on $|u|\le3$. For its tail starting at degree three use $|u|^n/n\le u^2 3^{n-2}/3$. This yields
$$
 \overline{\log(z-u)}
 \ge\log z-\frac{3}{4z^2}-\frac{3}{2z^2(z-3)} .
$$
Using $e^{-s}\ge1-s$ gives a positive lower bound for the geometric mean throughout the indicated mass interval,
$$
 D(z)=z-\frac{3}{4z}-\frac{3}{2z(z-3)}
 \ge D(z_-)=\frac{239289875999}{69623445024}.
$$
Here $D$ increases for $z>3$. Consequently $Z_m/Z_{\rm g}\ge D(z_-)^{6V}$ and the summation can be carried through $q=\lfloor3V/2\rfloor$ with weights $3^{-2q}$ and $3^{-q}$. The weights removed under the square roots cost at most $[3^{3/2}\sqrt{z_+^2+4}]^{3V/2}$. The separate binomial totals have combined square root at most $(4/3)^{9V}$. I checked the strict rational inequality
$$
 (4/3)^{36}3^9(z_+^2+4)^3 < (91/100)^4 D(z_-)^{24}.
$$
The sum of all such normalized absolute coefficient densities is therefore below $(91/100)^V$. Their complementary physical source degree is at least $9V$, interpreted with the original even parity. The lower-degree hierarchy and the unsaturated vacuum still require their own estimates.
