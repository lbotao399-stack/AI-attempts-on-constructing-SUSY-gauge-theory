# Bounding the massless terminal source after many local changes of index

Issue #305, adjoint overlap C14. Input main `58fbd7b0611039cd06e0ace8ca38b06991ee76a2`. Li Botao, operator. OpenAI Codex, calculation. Use the original $N=32b$, positive physical source $T_b$, Wilson kernel $H$ and $D_m=m+(1-m)D$. A finite change of the links can create zero modes on which the original vacuum vanishes. The following estimates compare the whole outgoing source directly to the incoming vacuum. They include simultaneous changes on any subset of a fixed disjoint array of microscopic cubes.

### A one-sided bound for the compensated determinant

Put $m=1/N$, $x=m^2$, $s=x/(1-x)$, $A=D_m(U)$ and $A'=D_m(U')$ at two arbitrary admitted fields. For a singular value $y$ of $A$ set $v=y^2$. The massive spectral law gives $x\le v\le1$. At this same fine mode the three squared massive singular values are $v$, $v(1+z)$ and $v(1+2z)$, with $z=s(1-v)/v\in[0,1]$. Thus the contribution to $\log G_3$, where $G_3=p_m^3p_{\sqrt3m}/p_{\sqrt2m}^3$, is $F(y)=\tfrac14\log[v(1+2z)/(1+z)^3]$. Its derivative in $\log y$ is
$$
 \tfrac12\left[1+(z+s)\frac{1+4z}{(1+z)(1+2z)}\right].
$$
For $x\le1/6$ this lies between zero and one. The derivative in $z$ of the second term in brackets has numerator $1+s+(8-4s)z+(10-8s)z^2$ over a positive squared denominator, and at $z=1$ the full slope is $(11+5s)/12\le1$. Extend $F$ constantly above one.

Let $J=A^{-1}A'$ and let $S_+$ replace the eigenvalues of $(JJ^*)^{1/2}$ below one by one. Both $A'A'^*$ and $AA^*$ are bounded above by $AS_+^2A^*$. Order singular values decreasingly. Monotonicity first bounds the sum for $A'$ by the sum for $AS_+$; the increment from $A$ to this envelope is at most the sum of the log singular-value increments by the slope bound. That last sum is $\log\det S_+$. Since $s_i(J)\le1+s_i(J-1)$ by singular-value min–max, this proves
$$
 \log G_3(U')-\log G_3(U)\le \|A^{-1}(A'-A)\|_1 .                 \tag{1}
$$
Here $\|\cdot\|_1$ is the trace norm. No physical eigenvalue lower bound is used on either massless endpoint.

### Which local changes cost a bounded amount

Choose disjoint buffered cubes of a fixed finite lattice size, with count at most $C V$, $V=N^4$. Let $P_j$ project on all spin and color coordinates at endpoints of the bonds modified inside cube $j$. Choose a fixed finite contour $\Gamma$ isolating the positive Wilson band in the admitted gap, and write $R(z)=(z-H(U))^{-1}$. Give a cube the following price computed solely on the incoming field:
$$
 a_j^2=\int_\Gamma\|A^{-1}\mathrm{chir}\,R(z)P_j\|_{\rm HS}^2\,|dz|.
$$
For a change in a subset $I$ of the cubes, assume only that its outgoing Wilson field is still admitted. The Wilson stencil is linear in its forward and backward represented links. Consequently $H(U')-H(U)$ is a sum of marked matrices supported on the individual $P_j$ with uniformly bounded norms and ranks. Write the difference of the two positive Wilson projections by their common contour with initial resolvent on the left and outgoing resolvent on the right. The latter has uniformly bounded norm. Schatten Cauchy–Schwarz at the finite-rank middle factor followed by Cauchy–Schwarz on the contour gives
$$
 \|A^{-1}(A'-A)\|_1\le C\sum_{\substack{j\in I\\\mathrm{modified\ cubes}}}a_j,
 \qquad
 \sum_{\substack{j\\\mathrm{disjoint\ cubes}}}a_j^2
    \le C\operatorname{Tr}|A|^{-2}.                                  \tag{2}
$$
The second inequality uses the orthogonality of the $P_j$ and the contour norm. Hence if $K_t\le A_0(1+Nt)^4$ for the incoming singular-value count, the trace in (2) is at most $C_{A_0}V$ by dyadic shells. In a positive-density array at most $C_{A_0}V/L^2$ cubes have $a_j>L$. For a fixed smooth center and arbitrary $c/N$ perturbations the local column estimates in [the link-force proof](physical_patch_link_force_review.md) give $a_j\le C$ at every cube. These statements about the incoming spectrum do not presume an outgoing spectral count.

If the incoming massless least singular value is at least $d/N$, with $d>0$ fixed, then $\|D^{-1}D_m\|\le1+1/d$. The same marked-resolvent argument also bounds $\|D^{-1}(D(U')-D(U))\|_1$ by the right side of (2) times $C_d$. The exact [terminal determinant](terminal_normalization_equivalence.md) and its rank-$r$ outgoing projection $P'=Q_b(U')^*Q_b(U')$ now give
$$
 \frac{T_b(U')}{p(U)}
 =c_b^{r/2}\left|\det\big[1+D^{-1}(D(U')-D(U))+tD^{-1}P'\big]\right|^{1/2}
 \le C_{d,r}\exp\left(C_d\sum_{\substack{j\in I\\\mathrm{modified\ cubes}}}a_j\right),
 \qquad t=1/(bc_b),\quad c_b=(1-b^{-1})/2 .                         \tag{3}
$$
Indeed $t\|D^{-1}P'\|_1\le r tN/d$, uniformly bounded at the fixed terminal period, and $|\det(1+X)|\le e^{\|X\|_1}$. Thus (3) needs only the incoming gap and the selected incoming prices. In particular it includes an outgoing exact kernel or an arbitrarily small fifth gap. Under the additional incoming count and gap, (1) and $T_b(U')\le C_rG_3(U')$, $G_3(U)\le C_{A_0,d}p(U)$ also give (3).

### Summing arbitrarily many signed insertions without a multiplicity loss

Use the two compact unit-charge patterns of [the November-stencil insertion proof](local_charge_insertion.md). Fix any $0<a<2\pi^2$. Choose the original continuum cutoff instanton, then its sufficiently fine but fixed discretization, so the Wilson cost on the identity background exceeds $a$ by a fixed margin. In the normalization $E=S_W/4$ the continuum action for charge one is at least $2\pi^2$ by completing the curvature square, and the smooth Wilson sum converges to that action. Spatial reflection has the same cost. In a sufficiently clean buffered cube (all links sufficiently close to identity in its local tree frame), both patterns raise $E$ by at least $a$ by continuity, keep the gauge collar positive, and change the index by $+4$ or $-4$. The collar-weight ratio on the affected faces is bounded above by a fixed constant. Require disjoint buffered supports, so changed face sets do not overlap. Each insertion then has the same index increment with the other insertions already present: the compactly supported Wilson-sign trace difference has the same buffered truncation and uniformly small tail used in the single-template proof. The physical gauge weight costs at most $C e^{-a\beta}$ per changed cube.

For precision the insertions can be realized by Haar-preserving maps on the original links. In each buffered cube put the links of a fixed local tree at identity in a based frame. Store the site frames and the remaining links in those frames (identity frames outside the cube). These coordinates preserve product Haar by tree recursion and endpoint translations. Multiply the stated internal links in the new frame by fixed template matrices and undo the initial frame change. To obtain coordinates of the output, refix its tree to identity: its represented tree links before refixing are the fixed template tree links. Hence the additional based frame is fixed. The transformation of stored variables is a product of fixed left or right translations; it is invertible and Haar preserving.

One may make the image subsets gauge invariant by orienting the template at the root using two unchanged small Wilson loops based there, away from the changed links in each buffer. Use edge-disjoint loops with linearly independent imaginary quaternion parts. This holds almost everywhere in product Haar since independent loop holonomies have Haar laws. Gram–Schmidt followed by their cross product supplies a color frame equivariant under root conjugation, and the center ambiguity in its $SU(2)$ lift acts trivially. The preceding map with any fixed template orientation leaves these raw spectator loops unchanged. For a simple measurable orientation function of the loops, apply the fixed-orientation change of variables separately on its invariant level sets. Approximating the selected orientation by such simple functions gives Haar preservation in the limit against bounded continuous tests, since the link map is continuous in orientation. Invert by reading the same unchanged loops. The buffers can be enlarged by a fixed amount for these spectators. This procedure applies independently on disjoint cubes. It also permits initially rough representatives which become clean in their local tree frames.

For each nonempty subset $I$ and choices of signs, take the image of **all** incoming fields with massless gap $d/N$ or larger for which every selected cube is clean and has price at most a fixed $L$. Denote the union of all those images by $\mathcal U_N$ (unselected cubes are unrestricted). Measurability follows from the finite construction and the invertible measurable maps above. Use (3), the changed plaquette weights, and the original massless integral on each incoming subset. A union bound allows overlaps among the images. For some constants independent of $N$,
$$
 \frac{1}{Z_0}\int_{\mathcal U_N}T_b\,d\mu_\beta
 \le C_{d,r}\big[(1+C_{d,L}e^{-a\beta})^{C V}-1\big].            \tag{4}
$$
Both signs are included in $C_{d,L}$. On the original $1\le K_0\le2$, $\beta=4\log N/K_0$, choose $2<a<2\pi^2$. Then $Ve^{-a\beta}\le N^{4-2a}$ and (4) tends to zero. On a trajectory with $\beta/\log N\to3/\pi^2$ the same conclusion follows by choosing $4\pi^2/3<a<2\pi^2$. Both applications compare source contributions with the unmodified massless vacuum. There is no independence assumption on the physical insertions. The complement includes incoming near-zero modes, unbounded marked prices, low-action changes, and topological histories outside these template images.

Signed by OpenAI Codex. The direct massless determinant comparison was proposed by the independent reviewer phase_review. The root-frame construction and placement sum were checked in discussion with thermal_scope.
