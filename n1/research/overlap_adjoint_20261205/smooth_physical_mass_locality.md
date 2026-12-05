# A positive soft mass with quantitative locality at physical resolution

Issue #305, C14, input `b11b1bf1`. Li Botao, operator. OpenAI Codex, derivation. Use the [physical mass representation](physical_chiral_mass.md), with $M=c^{-1}W^*W$, terminal contact $c=(1+b^{-1})/2$, residual overlap $S$, and original adjoint-overlap field $D$. For $0<h\le1/2$ use the smooth spectral filter
$$
 f=h^2\,[h+(1-h)S]^{-*}[h+(1-h)S]^{-1}.
$$
In a singular slot of $S$ with squared singular value $u$ this is the scalar $h^2/[h^2+(1-h^2)u]$. It preserves every zero slot exactly and is at most $2/k^2$ on singular values at least $kh$. Use the fine mass $HfMfH$ in the original positive Majorana deformation. Its rank is at most $r$, its range lies in $\operatorname{ran}G$, and all its matrices depend smoothly on the links at each fixed cutoff. Its pairing on $\ker D$ is still exactly (5) of the physical mass theorem: $S H v=0$ for such $v$ since $Av=G^2v$, hence $fHv=Hv$. Every fine zero mode tested by the physical terminal map is retained.

On every original field the logarithmic comparison cost between $T_b$ and $c^{r/2}p(D_{HfMfH})$, understood as two multiplicative inequalities through simultaneous zeros, is at most
$$
 C_r\frac{\ell^2}{b}+\frac r2\log\!\left(1+C\frac{\ell^2}{bh}\right).     \tag{1}
$$
Indeed, in the residual positive-mass proof replace $\Pi_h$ by $f$ and compare identity plus the compressions of $K_m=S_m^{-1}-1$ and $fK_m f$, where $S_m=m+(1-m)S$. Both matrices are accretive before adding the identity. For $u>0$, $|K_m|\le u^{-1/2}$ slotwise. For $u\le h^2$ one has $1-f^2\le2u/h^2$, whereas for $u\ge h^2$ one has $1-f^2\le1$. At $u=0$ the removed term vanishes at each $m>0$. Hence the difference between the updates on $\operatorname{ran}M$ has norm at most $2\|M\|/h$. Factoring either determinant by the other and restoring the undivided mass insertion before taking $m\downarrow0$ proves (1).

### Weighted estimates on the original torus

Fix a terminal block and let $d$ be the counting graph distance to its sites, including periodic wrapping edges. Below both signs of the multiplication weight $e^{\kappa d}$ are allowed. Conjugating the nearest-neighbor Hermitian Wilson kernel by this weight changes every hop coefficient by a factor differing from one by at most $e^{|\kappa|}-1$. On fixed Wilson contours the norm of the conjugated resolvent is therefore uniformly bounded for $|\kappa|\le c_0$ by a Neumann series and the [admitted two-band gap](marked_locality.md). The resolvent identity in the contour formula then gives
$$
 \|e^{\kappa d}D e^{-\kappa d}-D\|\le C |\kappa| .
$$
The same holds for its adjoint using the opposite weight. The curvature matrices $G,G^2,B,H$ are bounded direct sums on side-$\ell$ cells. On any cell subtract its smallest value from $d$ before conjugating: the remaining oscillation is at most $4\ell$. Hence each of these four matrices changes in norm by at most $C|\kappa|\ell$ when $|\kappa|\ell\le c_0$. Since $A=D+G^2$ satisfies $\|A^{-1}\|\le28\ell^2$, choosing $|\kappa|\ell^3\le c_1$ gives
$$
 \|e^{\kappa d}A^{-1}e^{-\kappa d}\|\le56\ell^2,\qquad
 \|e^{\kappa d}A^{-1}e^{-\kappa d}-A^{-1}\|\le C|\kappa|\ell^5 .
$$
The adjoint has both bounds as well. Substituting these estimates in $S=B(1-GA^{-1}G)B$ by the product difference identity gives $\|e^{\kappa d}S e^{-\kappa d}-S\|\le C|\kappa|\ell^5$. The other factors in a term containing a changed $G$ or $B$ cost at most $C\ell^2$ altogether. For $|\kappa|\le c_2 h/\ell^5$ this bounds the change in $h+(1-h)S$ by $h/2$. Its original inverse norm is at most $1/h$ by the circle. Consequently its weighted inverse has norm at most $2/h$, for either weight and either adjoint, and the weighted filter has norm at most four.

The contribution of the chosen terminal block to the mass is the adjoint times itself of its original twelve rows in
$$
 (bc)^{-1/2} Q_b F_{\rm even} f H,\qquad
 F_{\rm even}=(\operatorname{Re}A^{-1})GB .
$$
Before multiplication by $Q_b$, the conjugated product has norm at most $C\ell^2$ by the preceding bounds. Those twelve rows of $Q_b$ are supported in their original terminal block, and their physical transport paths stay in it. Multiplication on the right by the projector onto sites at distance at least $R$ thus bounds the row norm there by
$$
 C\ell^2 b^{-1/2}\exp[-c_2 hR/\ell^5].                               \tag{2}
$$

### Dependence on the exterior gauge field

Take two admitted fields equal in one common gauge frame on the bonds in or touching the distance-$R$ neighborhood of that terminal block. Its $Q_b$ rows are equal in the two fields. The change of the entire block row, as an operator on **all** fine sites, obeys
$$
 C b^P \exp[-c_2 h(R-C\ell)/\ell^5]                                   \tag{3}
$$
for some fixed finite $P$, whenever $h\ge1/b$, $1\le\ell\le b$, and $R>C\ell$. To see this, expand the difference of the displayed row by telescoping its finite matrix product. For two invertible factors use $X^{-1}-Y^{-1}=X^{-1}(Y-X)Y^{-1}$. In this way the only primitive differences left are of $G,G^2,B,H$ or of $D,D^*$. For the cell-diagonal matrices a whole block is unchanged if its sites and the fixed local [plaquette collar defining its multiplier](local_curvature_source.md) lie inside the equality neighborhood. Every row of a nonzero primitive difference thus has distance at least $R-C\ell$. Its unweighted norm is uniformly bounded. For $D,D^*$ use the Wilson projector contour once: the integrand is a left and a right uniformly bounded resolvent with the changed Wilson stencil between. The latter has bounded norm and is supported outside distance $R-1$ on its left index. The contour has fixed length. The estimates above apply to both conjugated and unconjugated Wilson resolvents.

In each resulting term the operators between $Q_b$ and the support of a primitive difference have conjugated norms bounded by a fixed polynomial in $\ell,h^{-1}$. All factors after the difference have the corresponding unweighted bounds. Insert the distant-site projector just before the difference and use (2)'s multiplication-weight argument on the left product. This supplies the same exponential factor in every term. The number of products and inverses in the row formula is fixed independently of the cutoff. Bounding the resulting polynomial by $C b^P$ proves (3) uniformly over both exterior fields. It only requires admissibility at the two endpoints.

Take the least ternary $\ell\ge\beta^{1/4}$, $h=\ell^{11}/b$, and $R=\lceil b/\ell\rceil$. Eventually $0<h<1/2$ and $R/b\to0$. The cost in (1) is at most $C_r(\ell^2/b+\ell^{-9})$. For either (2) or (3) the exponent magnitude is at least $c\ell^5$ at large cutoff. Since $\log b\le C_{K_0}\ell^4$, both errors are at most $C_k b^{-k}$ for every fixed positive integer $k$. Thus the soft mass representing the full terminal source has quantitative locality both in its fine row endpoints and in its dependence on distant gauge links, on the original logarithmic trajectory. The positive mass in (1) keeps its exact tails and original zero-set identity. A uniform bound on its gauge integral divided by $Z_0$ remains open.
