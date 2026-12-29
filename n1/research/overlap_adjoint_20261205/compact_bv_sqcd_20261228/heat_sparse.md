# A bound per measured link for the coupled heat integral

Use [Heat action](heat_action.md), the assumptions of [Positivity](heat_positive.md) and the normalized empty denominator on any even rectangular box. This note sharpens the estimate for widely distributed marks in [Local limit](heat_local.md). It applies also to paths with backtracking, self-intersections and winding. At a fixed link the density is measured against probability Haar. No pointwise sign is assumed for that density.

## 1. The estimate

Work first in the Fock formula (5) of Heat action. Use three sets of changes to the numerator.

1. At $s$ selected sites change the onsite integration and spin operator. Write the replacement as a finite complex measure on the scalar coordinates, with the new spin matrix inserted at the original position. One can include a list of other site matrices in specified order at arbitrary fractions of the heat evolution, retaining the evolution between them. Count the site just once. Charge the product of the operator norms integrated against the total variation of the site measure, denoted $b_x$. Use a fixed parity at each position in the list and split sums if needed. Unchanged onsite factors include the integration with $e^{-V_s}$ and the Yukawa polynomial in $iX$. A fixed scalar value uses a point mass and the actual local weight. Independent fermion and auxiliary marks reduce at their sites by (6) there. In that case use the resulting whole operator, including the contractions with the mass polynomial.
2. At $k$ distinct positive links hold the link fixed at **any** group value instead of integrating it. In addition one may delete any $h$ scalar hopping weights, at fixed or integrated links. Deletion means replacement by one, without changing the spin hopping.
3. On $f$ distinct elementary faces one may delete the plaquette weight, also leaving all other interactions unchanged.

Write $Z[D]$ for this integral with data $D$, and $Z$ for the original integral. Put
$$
 \begin{split}
  \ell &= w_0^6 z_*,\qquad
  b_0=\int e^{-V_s(\phi)}
       \left\|\exp[-X^T C(P_+\mathcal M+P_-\overline{\mathcal M})X/2]\right\|
                                                      \,d^{2n}\phi ,\\
  C &=2^r\exp(44r\max_b u_b)\max(1,b_0)\max(1,\|W\|_\infty)^6,\qquad
  A=C/\ell .
 \end{split}                                                       \tag{1}
$$
Here $r$ is the total real spin color dimension, $n$ the complex scalar dimension. The number 44 is four spin coordinates times the bound $3+8$ from the Wilson diagonal and the eight directed hops of norm at most one. These are crude finite constants, with $A\ge1$ by Positivity (2).

**Theorem.** Uniformly in the data, auxiliary times, placements and box,
$$
             \boxed{\displaystyle
             |Z[D]|/Z\ \le\ A^{s+2k+2h+4f}\prod_{x} b_x .}           \tag{2}
$$
The product runs over the changed sites. One may replace $\ell$ by $Z^{1/\mathcal V}$ for this box. Each repeated read of the same link uses the **same** variable without a new link cost.

For instance a jointly measurable function $F$ of $k$ links can multiply a fixed list of onsite markings. In (2) integrate the fixed-link estimate against $|F|$ on their product Haar space. This gives a total variation estimate and costs at most the additional factor $\|F\|_\infty$. Link-dependent site insertions are allowed when their $b_x$ bounds are uniform in the held links. Holding scalars in the same manner and integrating the estimate gives the corresponding assertion for arbitrary joint functions of these scalar and link variables. For a path transport in a unitary matrix representation a single entry of the product has norm at most one. There is no factor for summing the internal color indices. A trace can cost the dimension of its endpoint space.

## 2. The crossing estimate

Normalize the changed sites to $b_x=1$, omitting the trivial zero case. For **every** bond reflection in a coordinate direction form data $D_+$ and $D_-$ by doubling the indicated half. On sites, internal links and internal faces this copies the data by the conjugate spin reflection, conjugation of measures and the orientation changes on links. Put the AP seam on the exit by the signed coordinate change as in [Plane sections 1–3](../overlap_gram_plane_dec25.md). This does not change the site charges. The multiplicative antilinear CAR map there is norm preserving. Use the following rules on both cuts.

* Keep deleted crossing scalar weights or deleted crossing faces deleted.
* Keep integrated crossing links integrated. Keep measured crossing links measured, now at the identity in both doubled data.

Then
$$
      |Z[D]|^2\ \le\ |Z[D_+]|\,|Z[D_-]| .                          \tag{3}
$$
To see this, use the cut spaces of Positivity section 2. A deleted crossing weight uses the one-dimensional trivial slot with unit vector on each side. For all the other crossing weights use the unchanged scalar coherent, tangential gauge and ordered spin slots. The integrals over the unmeasured crossing links give a projection $P$. A fixed assignment on the remaining crossing links acts by a unitary $U$ commuting with $P$, because different link actions are factors of a product group, including the left and right actions on a common tangential slot. Thus
$$
              |\langle v,P U w\rangle|
                         \le\|P v\|\ \|P w\| .                        \tag{4}
$$
In each of the squared norms the measured links act by the identity, explaining the second rule. Using an extra Haar projection for those links in the norm would in general be unjustified.

Here is the parity detail when there are individual site operators inside the heat evolution. In a layer expansion split the layers at the specified fractions. In each gap use the ordered boundary channels of Plane, of parity one in each half for a nonidentity choice. Group all insertions at the same instant into an ordered pair of half lists with respective parities $p_j,q_j$, retaining the within-half orders. The initial permutation is a phase independent of the channel labels. If the final parity on either half is odd the corresponding term is zero by the filled expectation. The sign from moving the positive factors past later negative factors is
$$
                  (-1)^{\sum_{i<j}q_i p_j} ,
$$
where the indices now include the channel positions $(p_j,q_j)=(1,1)$ and identities $(0,0)$. There is also a phase $i$ per crossing channel. When all ordinary insertions are in reflected pairs, $p_j=q_j$ at each such position. On nonzero terms the total parity in a half is even, so the sign cancels the powers of $i$ after supplying $i^{p_j}$ at the paired insertions, just the product rule of Plane (3). These extra insertion phases are constant. Thus the doubled integral has modulus the squared norm in (4).

For unequal lists the residual phases depend only on which layers carry a channel, with absolute value one. They act diagonally on the joint boundary strings, commuting with all endpoint group actions, and can be absorbed into $U$ in (4). In particular this argument does not require every intermediate slice to have even parity. Use the same subdivision for the two doubled calculations with the extra empty insertion positions retained. Pass from the finite layers to the exact exponential in all three integrals using norm convergence at fixed volume and the integrable site bounds. This proves (3), also when two antipodal crossing links have the same endpoints at period two.

## 3. Charging the incident sites

Put one unit at each changed site, one at **each** endpoint of a fixed link or deleted scalar hop, and one at each vertex of a deleted face. Add counts at a site, giving a nonnegative integer function $m_x$ of total $m=s+2k+2h+4f$. Each doubling copies the retained half of this function **exactly**. For a crossing face the two vertices in that half are copied into the other two vertices of the same face. In particular
$$
                     m(D_+)+m(D_-)=2m(D).                           \tag{5}
$$

The absolute estimate of Positivity section 4 applies to all these data, including their reflections. The product of the evolution norms still costs at most $e^{44r\mathcal V\max u_b}$ since the time intervals sum to one. The scalar hopping factors have modulus at most one. Thus $|Z[D]|/Z\le A^\mathcal V$ on the normalized family.

For a fixed box take the supremum $\lambda$ of $\log(|Z[D]|/Z)/m(D)$ for $m>0$, ignoring zeros. Empty data give normalized value one. If $\lambda\le0$ the result follows. Otherwise take an approaching sequence with a fixed pattern of the sets being marked or deleted, possible by finiteness of the patterns. By (3) and (5), along **any fixed sequence of doublings** retaining positive mass the quotient on the new data still tends to $\lambda$. Indeed the nonnegative shortfall $\lambda m-\log(|Z[D]|/Z)$ on either doubled side is bounded by twice the old shortfall. This also avoids any compactness assumption on the scalar measures.

Start at a site of positive charge. Along one coordinate retain a half beginning at that site and containing a run of positive charges, of length up to half the circle. Reflecting doubles the run. Repeat until one can reflect a full positive half. Do this in each successive coordinate on the entire positive rectangle already produced, copying the same run across that rectangle. After finitely many steps every site has charge at least one. Thus $\lambda\le\log A$ by the extensive estimate on the resulting sequence. Restoring the $b_x$ gives (2).

## 4. Derivatives and scope

A fixed number of specified local derivatives of a measured marginal satisfies the same estimate with a constant per derivative order and a fixed enlargement of the sets. For gauge derivatives hit a plaquette by deleting its weight and including the differentiated smooth function of its four fixed links. Scalar hopping derivatives leave polynomial factors on the endpoints. On the Wilson evolution use [Local limit (6)](heat_local.md). A differentiated hop is a finite sum of products of a matrix entry of that link and two odd site operators in the specified order, with bounded coefficients. Repeated hits on the same hop still have this form. The simplex integrations cost at most their volumes. This proves the claim with the same link cost for all the original links, whatever their positions.

There is no estimate here uniform in arbitrary bare data. In particular $A$ can grow with the heat lengths and the inverse plaquette width. The [checks](check_heat_sparse.py) exercise all coordinate cuts, replication of a single incident charge, independent crossing projections, and the phases with odd interior marks.
