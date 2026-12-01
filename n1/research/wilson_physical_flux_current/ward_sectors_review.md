# Static representations in time-like Ward insertions

**Independent review by OpenAI Codex.** Fix a spatially periodic, unfluxed Wilson–Majorana lattice, $N\ge8$, $\beta\ge4$, $|m|\le1/2592$. Attach a finite list of static $SU(2)$ representations to sites, with tensor product at a repeated site. Assume uniform bounds on their number and spins and a partition of the list into a bounded number of clusters. Each cluster has bounded diameter in spatial lattice graph distance, and the sum of the doubled spins in each cluster is even. All constants below may depend on these bounds. Write $T_{\rm stat}$ and $T$ for the corresponding charged and uncharged positive Gauss-projected transfers, and $Z_{\rm stat}(M), Z(M)$ for their ordinary thermal partitions at integer period $M\ge3$.

## Charge comparison at arbitrary cluster separations

At each site $v$, let $d_v$ be the sum of its static doubled spins. In each cluster, pair the vertices of odd cluster parity and choose a shortest lattice path joining each pair. If different clusters have legs at a common site, add their path chains modulo two. The resulting set of edges has odd incident degree exactly where $d_v$ is odd, and its cardinality is bounded by the number of pairs times the maximum cluster diameter. This uses lattice distances within each pair and costs no length between different clusters. Multiple legs at one site are allowed.

Choose all tiles containing any charged vertex or any path vertex, and their face-neighbor tiles, with the tiling of [the screening argument](screening.md). Let $I$ be all bonds with both endpoints in this vertex set. Every parity path is internal, every charged vertex is interior, and $|I|$ is bounded in terms of the word alone. Nonemptiness of the charged physical space can also be seen directly on the full torus: take the Fock vacuum, the mod-two path bits as edge parities, set a common sufficiently large even doubled label plus its parity on all intra-tile bonds, and use just the parity on other bonds. Every site has at least three comparable large internal legs, and the prescribed static parity makes the full sum even. The $SU(2)$ polygon rule therefore gives a singlet at each site. Positivity of the transfer on this nonzero space yields $Z_{\rm stat}(M)>0$.

First obtain the joint high-label bound in the charged space, normalized by its own partition, by including all static factors in the exterior. At an interior vertex its irreducible exterior spin now satisfies $q_v\le 2+\frac12\max_w d_w$. At a boundary vertex with a nonzero old assignment, the doubled exterior spin is still bounded by the sum of its incident internal labels. The tile polygon and the same-parity replacement are unchanged. Exterior multiplicity spaces, including all representation couplings of the static legs, are spectators in the positive trace. This gives (24) and (29) of the screening argument with word-dependent constants and arbitrary spatial seed. In particular the event $E(I)=\sum_{e\in I}u_{l_e}\le A\beta$ has probability at least $1/2$ in *either* full sector, with $u_j=\log(\lambda_0/\lambda_j)$ the original one-bond kinetic cost. The proof of this intrinsic estimate requires only a nonempty sector and bounded total site spin.

For comparing the sectors, decompose the common exterior *without any static factors*. At charged vertices $q_v\le2$; at the boundary there are no static legs and the usual old-label charge bound holds. The source invariant multiplicity is at most the product of the static representation dimensions times $\prod_{e\in I}(1+l_e)^2$. For each allowed source configuration, toggle the old parity bit on each edge in the mod-two path chain. The total parity at each site then fits the target, whether adding or removing all static legs. This is a sequence of adjacent two-endpoint parity changes; two consecutive changes cancel at every intermediate vertex. Set off-tile internal labels to the adjusted bits. In each tile add to each intra-tile bit the least even integer $H\ge 2+\max_{v\,\mathrm{in\ tile}}(q_v+d_v/2)$. At every vertex two other intra-tile legs dominate any one large leg, any individual static leg, and the exterior spin. Thus evenness and the polygon inequality guarantee a target singlet. Its kinetic cost on the bounded set $I$ is at most $C(\beta+E(I))$, by the original Bessel comparison. In particular it is bounded by $C'\beta$ for the source low-energy event.

Replicate the latter event projector in the source transfer and detach all bonds in $I$ in both transfers. Replication costs $2$ after the $M$th root and the two detachments cost $e^{C\beta}$. For fixed exterior charge tuple, the same multiplicity-space trace appears on both sides. The number of low assignments is at most $e^{A\beta/4}(\sum_{l\ge0}e^{-u_l/4})^{|I|}\le e^{C\beta}$, and each costs at most $e^{C\beta}$ in multiplicity. Compare to at least one target assignment in the same tuple as above and sum the tuple inequalities. Reversing source and target gives
$$
 e^{-C\beta}\le
 \frac{\|T_{\rm stat}\|_M}{\|T\|_M}
 =\left(\frac{Z_{\rm stat}(M)}{Z(M)}\right)^{1/M}
 \le e^{C\beta} .
$$
Letting the temporal period tend to infinity gives both bounds for the ratio of operator norms. The estimates are uniform in the diameter of the *union* of clusters and in the lattice sizes. A far-separated pair of isolated half-integer spins in separate odd clusters does not satisfy the local parity hypothesis.

## Marked Schatten estimates within a charged sector

For $S$ a nonempty spatial bond set and $R_h$ the physical projector onto $\sum_{e\in S}u_{l_e}\ge h$, one has for each fixed $0<\delta<1$,
$$
 \frac{\|T_{\rm stat}^{1/2}R_h T_{\rm stat}^{1/2}\|_M}
      {\|T_{\rm stat}\|_M}
 \le e^{-(1-\delta)h},\qquad h\ge A_\delta\beta |S|,
 \qquad M\in\{3,4,\ldots,\infty\}.
$$
Indeed the fixed-assignment energy in the charged comparison to itself has coefficient exactly $-1$. Allocate arbitrarily small fixed fractions of it to representation multiplicity, the first good boundary, the independent label sums, and the volume cost; the seed threshold increases with these fixed fractions. The argument is the [sharpened shell calculation](sharp_review.md). The change of the interior spin ceiling affects only constants, and the comparison to the *uncharged* norm costs at most the additional factor $e^{C\beta}$.

The sharp four-bond coefficient holds within each such charged sector, uniformly over the charged sites' positions and the position of the marked bond:
$$
 \lim_{l/\beta\to\infty}
 \frac{-\log(\|P_l T_{\rm stat} P_l\|_M/\|T_{\rm stat}\|_M)}
      {l\log(l/\beta)}=4 .
$$
In the two-layer Gauss proof put $D=4+\max_v d_v$. The other five edges at either endpoint each give a total at least $l-D$. Their ten distinct far endpoints require at least $b-D$ from other links if their entering label is $b$. A new edge occurs at most twice, so the combined two-layer sum is at least $l+(2l-2D)+(l-6D)=4l-8D$. Convexity of $j\log(2j/(e\beta))$ and the preceding sharpened bound give lower cost coefficient four. For the matching construction, the four edges of one elementary square have labels at most $L_0=\lceil C\beta\rceil$ with probability at least $1/2$ by the charged intrinsic tail. This cutoff suffices since $L_0/l\to0$. Detach the square while keeping all Fock and static factors in its exterior. Adding $l-j_e$ to all four doubled labels, with $j_e$ the old marked label, contains every old two-leg resultant with its multiplicity. The unchanged exterior therefore matches including its static factors. The root cost is at most $4u_{l+L_0}+C\beta+\log(2(L_0+1))$; dividing by $l\log(l/\beta)$ proves upper cost coefficient four. This proof needs no charged-sector order-$\beta$ second-moment estimate.

## Slices of an original gauge path

Suppose an exact transfer insertion supplies bounded maps between these Gauss-invariant spaces at time boundaries. For the intervening unmarked propagations let $n_i$ denote their lengths in lattice time steps, with $\sum_i n_i=M$. Rectangular Schatten Hölder (or the direct sum of the spaces) gives the product of the map norms times
$$
 \frac{\prod_i\|T_i^{n_i}\|_{M/n_i}}{Z(M)}
 =\prod_i\left[\frac{Z_i(M)}{Z(M)}\right]^{n_i/M}
 \le \exp\!\left(C\beta\sum_{i\,\mathrm{charged}}n_i\right).
$$
A zero gap costs only an identity map. A repeated high-label mark replaces one same-sector step with its charged marked Schatten estimate; at the level of a single measurement it requires the appropriate two half steps before taking Hölder. Bounded-duration time-like lines in a fixed local word therefore cost at most $e^{C_{\rm word}\beta}$, irrespective of the long neutral gaps between separate local sources. If a charged sector persists for a growing time interval, this calculation retains the duration in its exponent. The color tensors and Grassmann contact terms in the original Ward insertion must still supply the asserted transfer maps; the partition comparison alone does not identify an individual insertion with such a product.
