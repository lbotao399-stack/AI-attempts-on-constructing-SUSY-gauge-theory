# The two original Wilson mass-column traces at each prescribed thermal time

Take the full six-plane unsplit $\chi$ at both ends of the [PR 75 mass column](critical_mass_projected_ward_slope_window.md), a fixed point source, the full spatial sink sum at time separation $r$, and the two original spin projections $I,\gamma_0$. Let $h(U)$ be the real two-vector of their undivided original Grassmann cofactors before gauge integration, in the original bare-clover normalization. On the physical thermal Wilson torus with $g^2=K/\log N$, for every real bare mass in a fixed compact subinterval of $(-1,\infty)$, and every $3\le r\le N-3$, one has

$$
 \frac{\int e^{-\beta E}\|h(U)\|\,dU}{\int e^{-\beta E}|P_{m,s}|\,dU}
 \ge c N^{-P} C^{-1-\max(r,N-r)} .                                  \tag{1}
$$

Here $P<\infty$ depends on $K$, $C>1$ can depend on the mass interval, and $P_{m,s}$ is the oriented Pfaffian. In particular (1) holds divided by the true signed thermal vacuum at $r=N/3$ and at every prescribed interior physical time fraction. This tests the actual two-dimensional projected cofactor after both coherent clover sums and the spatial sum. The gauge integral retains its norm.

**Source colors and tested spin traces.** At the fixed source choose three of the four based plaquettes for each of its six planes $q$. Each selected leaf has a private edge away from the source that occurs only in that leaf among the twenty-four at the site. Conditioning on the other links leaves eighteen independent Haar plaquette products under interior product Haar measure. In each plane the three imaginary color vectors therefore give the same Gram–Schmidt bound as [the three-leaf frame](critical_mass_physical_time_slice_lower.md). Changing eighteen links costs at most $216\beta$ in the action exponent. With $p_0=12+864/K$ each of the six real color matrices has least singular value at least $cN^{-3p_0}$ simultaneously at every site outside absolute-vacuum probability $O(N^{-8})$. This event depends on lengths and Gram–Schmidt distances and is invariant under all center signs.

On an invertible field let $G(z,x)$ be the four-spin and adjoint-color block of $D_{m,s}^{-1}$ from source $x$ to sink site $z$ on slice $t=J+r$. Extract a single sink electric plaquette by its four-edge character and one of the source leaves by its private-link character. As in [the spatial momentum argument](critical_mass_physical_time_momentum_lower.md), at the two vertices of the sink spatial edge in direction $i$ the electric colors agree after adjoint transport. The spin factor of the barred original source blade $\Gamma_q=\gamma_j\gamma_k$ is $C_{\rm ch}^{-1}\Gamma_q^T C_{\rm ch}=-\Gamma_q$. Consequently, by cyclicity, the two bare spin traces read the spin coefficient tested against

$$
                   \Gamma_q R\Gamma_{0i},\qquad R=I,\gamma_0,         \tag{2}
$$

up to a fixed sign and the original common nonzero normalization. Each is contracted at the source with its selected real leaf color. The three-color inversion within each fixed $q$ thus tests any source color component at cost at most $C N^{3p_0}$ in the sum of absolute values. These are real traces on field histories: the four Euclidean gamma matrices admit a commuting antiunitary quaternionic structure, the adjoint transports are real, and $D_{m,s}$ and the products in (2) commute with this antiunitary. The trace of each resulting four-spin matrix equals its complex conjugate. The same property extends by undivided polynomiality at exact zeros.

Use the sixteen ordered products of distinct gamma matrices, including the identity, as the orthogonal spin matrix basis under the Hilbert–Schmidt inner product. With $R=I$ the six possibilities (2), up to signs, consist of the identity, the four-gamma product, and the four two-blades sharing exactly one index with $0i$. The other two even basis matrices are $\Gamma_{0i}$ and its complementary spatial blade. With $R=\gamma_0$ the products are these same six multiplied on the left by $\gamma_0$, up to signs, and span six odd basis matrices. Therefore *each* of the sixteen spin coefficients is accessible through (2) along at least two different spatial directions. Fix two such directions for each coefficient. At each of their spatial edges, for either upper or lower temporal face with leaf color $v$, the extracted scalar is exactly the observation

$$
               v\cdot [u(z)+U_i(z)u(z+\hat i)]                       \tag{3}
$$

of the three-color field $u$ formed by this spin trace of $G$ at the selected source color. The sign and spin convention do not depend on the vertex in (3). No linear combinations at different gauge fields have been exchanged with a signed gauge integral.

**Two spatial directions suffice.** In a $4\times4$ vertex square in the two selected directions observe (3) on its $24$ internal edges, with both temporal faces on each. This is a real $48\times48$ matrix on the $16$ three-color values. Its determinant is nonzero somewhere. To verify this choose all temporal links in this three-layer patch to be identity, and all spatial links on the marked slice to have diagonal adjoint sign matrices of determinant one. As in [the cube witness](critical_mass_physical_time_momentum_lower.md), each spatial edge in each adjacent layer can realize either chosen unit color vector for its own temporal face. At each marked-slice edge choose the two unit basis colors other than the following omitted color. Vertices have label $4y+x$ for $0\le x,y\le3$. From bottom to top ($y=0$ first), the rows of omissions on the horizontal and vertical edges are respectively

$$
   (133,223,332,213),\qquad(2112,3311,1212).
$$

The digit gives the omitted component label at that edge reading in increasing $x$. For colors $1,2,3$ respectively, mark one observed edge $(5,9),(9,10),(4,5)$ with diagonal transport sign $-1$ in that color; give every other observed component sign $+1$, and choose the omitted sign by determinant one. To check connectivity after deleting the negative edge from each observed graph, its distances from vertex zero in vertex order $0,\ldots,15$ are

$$
 \begin{aligned}
 &(0,7,6,5,1,2,3,4,2,3,4,5,5,4,7,6),\\
 &(0,1,2,3,5,2,3,4,4,3,4,5,5,6,5,6),\\
 &(0,1,4,7,1,2,3,6,8,7,4,5,7,6,5,6).
 \end{aligned}
$$

Thus on this connected bipartite graph the remaining positive-edge equations force the ordinary alternating sign pattern on each component. The deleted negative edge joins opposite sublattices and requires equal values there, forcing the entire component to vanish. This kills all $48$ inputs. The Haar sublevel estimate for the resulting nonzero polynomial on its fixed product of $SU(2)$ links, the local bounded-degree absolute Pfaffian comparison, and a union bound are exactly as in the linked cube proof. Consequently some fixed $p_1(K)$ gives least singular value $cN^{-p_1}$ for the tests on every translated square, every observation slice and every pair of directions, with absolute-vacuum failure $O(N^{-8})$. Again center signs only multiply observed rows by signs. Every site lies in a fixed number of these squares and every observed edge is used a bounded number of times.

**Full column.** On the simultaneous frame event apply this square estimate to all spin coefficients and source colors, using (3). The sum of their squared field norms on the observation slice is a fixed positive multiple of the squared Hilbert–Schmidt norm from the full source site's twelve inputs to the slice, by orthogonality of the sixteen blades. The [exact two-slice recurrence](critical_mass_physical_time_slice_lower.md) bounds that norm below by $C^{-1-\max(r,N-r)}$. Undoing the source frame and dominating Euclidean direct-sum norms by sums of component moduli gives a lower $c |P_{m,s}| N^{-p_1-3p_0} C^{-1-\max(r,N-r)}$ on the sum of absolute extracted scalar cofactors. The same inequality is trivial at exact zeros using undivided minors. Each extracted pair is a five-sign coefficient of a component of the actual projected column $h(U)$: the private source link and the four sink links belong to disjoint clover patches. These flips leave the adjoint Wilson operator and all bare complementary minors unchanged. Their total change of fundamental action costs at most $60\beta$. Haar invariance, mask invariance and the triangle inequality bound each extracted scalar integral on this event by $C e^{60\beta}$ times the integral of $\|h(U)\|$ on the same event. There are at most $C N^3$ pairs, including all source and spin choices. The event has absolute-vacuum fraction at least $1-CN^{-8}$, proving (1). It may also be added to the mass-zero good set before [matched mesh selection](critical_mass_matched_first_approach.md); the same bound then holds relative to the resulting event's own positive matched vacuum. The lower bound on the norm of the signed expectation of $h$ required for H5 remains a separate condition.

**Differentiated current columns.** The same lower holds for each of the two real spin-projection vectors $s(U),\tau(U)$ formed from the actual centered time differences of the unsplit temporal supercurrent and mixing current with the same full point $\chi$ probe. Take $4\le r\le N-4$. For their real linear combinations the estimate is

$$
 \frac{\int e^{-\beta E}\|a s(U)+b\tau(U)\|\,dU}
      {\int e^{-\beta E}|P_{m,s}|\,dU}
 \ge c |b-a| N^{-P} C^{-1-\max(r+1,N-r-1)}
$$

for any real $a,b$. Indeed the original unsplit identity is $S_0=\gamma_0(\chi^B-\chi^E)$ and $T_0=\gamma_0\chi^E$, where the superscripts select the three magnetic or the three electric clover planes. At the upper placement of the central difference, on slice $t+1$, choose either of the two temporal faces on each tested spatial edge. The product of its four link signs extracts precisely its two corners on $t+1$. This geometric plaquette is absent at $t-1$, including for a face joining $t$ to $t+1$. It also appears in no spatial blade. The selected electric coefficient on the upper placement is therefore $(b-a)/2$, and the tested spin products in (2) gain the single factor $\gamma_0$ next to $R$, permuting $R=I,\gamma_0$. Apply the same two-direction squares on $t+1$ and the exact temporal recurrence from $J$ to $t+1$. The same absolute-vacuum estimate and character extraction apply. On the prescribed-mass positive event put these shifted frames among the endpoint conditions and keep the compact implant away from their expanded time bands. This gives the estimate relative to its own positive vacuum as well. The combination $a=b$ has only the magnetic derivative and has zero right side here.
