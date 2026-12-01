# How many October axial frames pass the curvature test?

Issue 85, October pure Wilson gauge step. Li Botao, human operator. Calculation by OpenAI Codex, project input `631d2c14e08846b3c3264005c11ed463d05e5c73`. The October patch has radius $R$ and $d=2R+1$ sites per axis. Translate its coordinates to $0,\ldots,d-1$. Fix one of the 24 coordinate orders. The original fallback frame uses the ordered lattice path from a root $r$ to $x$ and the chord of the transported positive edge in the supplied unitary representation. Its eligibility threshold is $16d\,\mathrm{facesum}$ for the published choice of the axial factor. [Patch definitions](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L133-L155) · [Original existence proof](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Pick.lean)

On an internal plaquette $F$, let $s_F$ be the upper vertex coordinate in the later of its two axes, and let $U_F$ be its plaquette product. For **every** fine field, the uniform root average obeys
$$
 \frac1{d^4}\sum_{r\;\mathrm{patch\ sites}}\mathrm{axialCost}(U,(r,o))
 \le \sum_{F\;\mathrm{internal\ plaquettes}}
      \frac{2s_F(d-s_F)}{d}\,\mathrm{chord}(U_F)
 \le \frac{d^2-1}{2d}\,\mathrm{facesum}(U).                  \tag{1}
$$
Here $o$ is the fixed order. If the patch is pulled back from a torus, each lifted face is counted with precisely the multiplicity in the October definition.

Append the positive edge in direction $i$ to the ordered path from $r$ to $x$. Move this last step left through all segments later than $i$, starting with the last segment. At each interchange the old path times the inverse of the new path has transport conjugate to the square product or its inverse: the common suffix cancels, and the common prefix conjugates the two-step product times the inverse of the alternate two-step product. Both orientations have the same chord. After the interchanges the $i$-steps combine to the original ordered path to $x+e_i$, including cancellation when the $i$-segment ran backwards. The triangle inequality bounds the original edge chord by the sum over the crossed squares. Left normalization of the axial frame at the center conjugates this transported edge, preserving its chord.

For a face in axes $i,j$ with $i$ earlier than $j$, an interchange on the $j$-segment fixes every coordinate earlier than $j$ at its value in $x$ and every coordinate later than $j$ at its value in $r$. The prescribed face already fixes an internal lower $i$-coordinate, so the edge exists. In each of those three coordinates the other site is free. The two $j$-coordinates straddle the cut, in either order. Thus exactly $d^3\,2s_F(d-s_F)$ ordered root/edge pairs cross the face. Division by $d^4$ proves (1). Odd $d$ gives $s_F(d-s_F)\le(d^2-1)/4$.

**Equality.** For $i$ earlier than $j$, put a fixed group element $g$ on the $i$-links above one cut $x_j\ge s$, and put identity on all remaining links. The ordered path to $x$ has transport $g^{(x_i-r_i)\mathbf1_{r_j\ge s}}$. The only contributing axial links cross between the two classes of $j$-coordinates of $r$ and $x$. Dividing by the $(d-1)d^2$ nonidentity plaquettes gives exactly $2s(d-s)/d$ after averaging, provided $\mathrm{chord}(g)>0$. Thus the central-layer constant in (1) is attained.

**The original frame law.** At positive face sum, divide (1) by $16d\,\mathrm{facesum}$. The ineligible fraction at each order is at most $q=(d^2-1)/(32d^2)$. At zero face sum every root is eligible by (1). The full frame-tag law is uniform on the eligible root/order pairs in the fallback branch and uniform on all tags in the minimizing branch. For any two fine fields on the same patch, let $A,B$ be these two tag supports, with $|A|\ge|B|$, and let $T$ be the full set of tags. Their common probability mass is
$$
 \sum_{t\;\mathrm{frame\ tags}}\min\{\mathrm{frameMass}_1(t),\mathrm{frameMass}_2(t)\}
 = \frac{|A\cap B|}{|A|}
 \ge 1-\frac{q}{1-q}
 =\frac{30d^2+2}{31d^2+1}.                                      \tag{2}
$$
Indeed $|A\setminus B|\le q|T|$ and $|A|\ge(1-q)|T|$. This is a bound on matching tag labels. The frames evaluated at the same label still depend on the fine fields.

**At a prescribed coarse field.** In fundamental $SU(2)$ let $z=\beta\,\mathrm{penalty}\ge0$ be the October noise stiffness. Hold fixed the other site tags at values of positive conditional probability and integrate out the bond tags. For a chosen site tag, only the factors on the $b\le8$ distinct incident directed bonds depend on that tag. On each such bond the predictor masses sum to one and $0\le\mathrm{price}\le2$. After cancelling the common one-bond normalizer, every integrated bond likelihood therefore lies in $[e^{-2z},1]$. Dividing the product by its frame average shows that each posterior tag mass is at least $e^{-2bz}$ times its original frame mass. This also holds after averaging over the remaining site tags. For two prescribed fine/coarse pairs the two one-site posteriors consequently share mass at least
$$
 e^{-2bz}\frac{30d^2+2}{31d^2+1}.                                \tag{3}
$$
A coupling realizes this probability of equal frame tags by using their pointwise minimum first and then sampling the two residual laws. The bound also holds for positive mixtures over observations at each fixed fine field. It uses the degree of the chosen site for every coarse period, including a one-site torus with four directed self-loops. The signed electric and magnetic endpoint correlations in B08 require their own lower bound. [Original joint likelihood](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L35-L73) · [Independent geometric checks](axial_root_average_review.md)

The [exact path check](check_axial_root_average.py) tests every root and edge in all 24 orders at side three, including noncommuting quaternion transports and both sharp layers.
