# Index selection in a fixed-degree reflected chiral source matrix

Issue #305, adjoint overlap B02/C14. Li Botao (operator), OpenAI Codex (derivation). Use a gauge-covariant orthogonal projection $P$ supported within the positive half, of positive chirality and invariant under the quaternionic symmetry $v\mapsto\mathrm{spinJ}\,\overline v$. Take its complex rank $2k$ fixed. Let $P'$ be its [physical reflection](fixed_resolution_chiral_reflection.md). As an example $P$ can project onto the two chiral spin rows and three color rows of one transported terminal average lying wholly in the positive half. This gives $k=3$ at any fine cutoff. Fixed row factors of the physical mean and the known block noise contact must be retained when converting these polynomial sources to the terminal prescription below.

Write $F_j$ for the coefficients of the following finite polynomial in the scalar $u$:
$$
 \sum_{\substack{0\le j\le k\\\mathrm{pair\ counts}}} u^j F_j
   =(1-u)^k\exp\!\left[\frac{u}{1-u}\frac12\lambda^TCP\lambda\right].
$$
Decompose $P$ at each field into $k$ orthogonal quaternionic lines, i.e. complex two-dimensional spin-paired subspaces, with projections $P_i$. Each $S_i=\lambda^TCP_i\lambda/2$ is a decomposable two-form, so $S_i^2=0$. The right side is exactly $\prod_{i=1}^k[1+u(S_i-1)]$, which also defines its value at $u=1$. The $F_j$ are bounded-coefficient gauge-invariant polynomials independent of the chosen line basis; the decomposition need only be made pointwise. The subtraction of one is exactly the contact of each $S_i$ at $D=1$. Different lines have zero mutual contact by $P_i^TC=CP_i$ and orthogonality. Therefore $F_j$ is a sum of $2j$-row insertions with all internal contacts removed. The positive and reflected negative projections are orthogonal and of opposite chirality, so their mutual contact is zero as well.

**Signs of the diagonals.** At any fixed field use a list of distinct orthogonal lines from the positive and negative decompositions. For their scalar couplings $u_i$ put $B=\sum_i u_i P_i$, acting on their direct sum and zero on the remaining space. Take $0<m\le1$, let $T=D_m^{-1}$, and write $\mathbb E_{m,U}$ for the fermion integral divided by its strictly positive fixed-field vacuum. For $0\le u_i<1$ the Pfaffian derivative generating identity, squared, gives
$$
 \left(\mathbb E_{m,U}\prod_i[1+u_i(S_i-1)]\right)^2
 =\det(1-B)\det(1+T B(1-B)^{-1})
 =\det[1+(T-1)B].
$$
Here $\det(1-B)=\prod_i(1-u_i)^2$, since each line has complex rank two. The equalities extend polynomially to all $u_i$. The polynomial on the left before squaring is real: for small real couplings it is the ratio of real Pfaffians times real scalar factors, by the physical antiunitary symmetry. For all $u_i\ge0$ the last determinant equals $\det[1+B^{1/2}(T-1)B^{1/2}]$. The Hermitian part of this matrix is at least one by $\operatorname{Re}T\ge1$. Thus the real unsquared polynomial is nonzero throughout the nonnegative orthant and equals one at the origin. It is positive there. It is multiaffine; setting unused couplings to zero and sending all selected couplings together to $+\infty$ shows that every coefficient is nonnegative. In particular each original expectation of a product of distinct centered pairs on the two sides is nonnegative. This argument applies to individual diagonal and off-diagonal coefficients of the scalar generating polynomial in $u$ on one half and an independent parameter on the other.

Multiply by the original fixed-field vacuum and take $m\downarrow0$ coefficient by coefficient as raw Pfaffian polynomials. Integration against any nonnegative gauge factor preserves these signs, including contributions on singular fields. In particular $\langle\Theta F_j F_j\rangle_0\ge0$ at every cutoff. This is an exact lower bound without a positive-mass denominator in the limit.

**Blocks.** The axial law in [the original contact chart](onsite_axial_sources.md) puts the raw $(i,j)$ entry in the single sector $\nu=2(j-i)$, since the positive insertion has $2j$ positive chiral slots and the negative one has $2i$ negative chiral slots. Untwisted fields have $\nu\in4\mathbb Z$. Thus every entry with $j-i$ odd vanishes at each field and at each cutoff. The contribution from $\nu=0$ to the entire matrix is diagonal and nonnegative, including possible accidental kernels there. Each of the complex spans of $F_i,F_j$ with odd $j-i$ has an exactly positive semidefinite full reflected form. Generic mixed-index off-diagonal entries for even $j-i$ require further control.

For the single terminal positive-chiral spin/color triplet $k=3$, write $G_{ij}=\langle\Theta F_i F_j\rangle_0$ ($0\le i,j\le3$). In the order $(0,2,1,3)$ this is two Hermitian two-by-two blocks. The diagonals are nonnegative, $G_{00}=1$, and the only off-diagonal source densities have $|\nu|=4$. Full positivity for these four words is equivalent to the two explicit bounds
$$
 |G_{02}|^2\le G_{22},\qquad |G_{13}|^2\le G_{11}G_{33}.
$$
For $b$ fine sites per terminal edge, the [thermal block source](axial_block_contacts.md) has mean $b^{-1/2}Q_b\lambda$ and noise contact $c_b=(1-b^{-1})/2$. Normal ordering its pairs with the full coefficient $c_b+b^{-1}=(1+b^{-1})/2$ and integrating the Gaussian noise gives $b^{-j} F_j$ for $j$ pairs. This follows by cancellation of the noise contact and coisometry of $Q_b$; all $2j$ mean rows retain their $b^{-1/2}$. On the negative half take the reflection of the positive tree and its inserted rows. This uses the physical involution even when a separately chosen negative-half rooted tree differs. The resulting diagonal congruence preserves the signs and both determinant conditions. For general gauge-transported rows the source belongs to the bounded positive-half algebra; on a single time slice one can instead use a spatial coisometric average with the same quaternionic decomposition. Cross-time paths inside a four-dimensional positive block are used only under the positive-half functional allowing those links, not assumed to be products of spatial-slice functions.

[The four-zero-mode projection formula](chiral_terminal_zero_modes.md) evaluates the purely chiral contributions without dividing by a singular background vacuum. Neither inequality for the full four-word matrix is asserted without its physical sector bounds.

Signed by OpenAI Codex.
