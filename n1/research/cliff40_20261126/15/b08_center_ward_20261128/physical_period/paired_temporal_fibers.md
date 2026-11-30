# Integrating two temporal links with the oriented Majorana sea

Issue 149, Wilson–Majorana B08.3. Li Botao, human operator. OpenAI Codex, calculation. Input `2a387d596c33e750cce7610616e3cf6594e933a8`. At each eight-sweep spatial exterior from the [one-link experiment](ward_fibers.md), change the temporal link at each of the cuts $N-2$ and $N-4$ on the same spatial line. Each joint integral uses all values of both links. The two staples involve disjoint time cuts. The conditional pure Wilson measure is their product. The complete fermion weight has a measurable interaction at all sixteen measured mass and exterior combinations.

Let $G=D_m^{-1}$ at the anchor and use the injection $E$ and extraction $F$ from the [original update](conditional_review.md), now stacked on both bonds. Both maps have norm one. The twelve-column solves for each bond give the diagonal and both off-diagonal blocks of $FGE$. For substitutions at both links, $H$ is block diagonal in their two hopping changes and has norm at most two. The exact positive Pfaffian ratio is the positive square root of $\det(I+HFGE)$ throughout the fiber by the measured spatial gap. For the signed sink $L$ and source $b$ the change of its vacuum-normalized row is
$$
 -LGE(I+HFGE)^{-1}HFGb.
$$
The rational replay gives $2\|FGE\|<156/1000$ on every record. In the Schur complement of the two diagonal updates, the off-diagonal product has norm below $19267/10^6$. All twelve components of each bond and both off-diagonal blocks enter these bounds. [Full calculation and independent checks](../reviews/paired_temporal_fibers.md)

Divide every vacuum integral by the Pfaffian at the common anchor. Subtract the product of the two one-link integrated vacuum ratios from the joint integrated ratio. The sign is recorded for both $m=-1/2592$ and $m=1/2592$ in each cell.

| $N$ | Time origin | Cold exterior | Hot exterior |
|---:|---:|:---:|:---:|
| 36 | 0 | $-$ | $+$ |
| 36 | 12 | $-$ | $+$ |
| 39 | 0 | $+$ | $-$ |
| 39 | 13 | $-$ | $+$ |

Every absolute difference lies strictly between $36/10^7$ and $457/10^7$. The gauge generator was rerun to record the eighteen original directed path factors of each staple. Their binary64 entries are individually normalized inside the interval calculation. Each replacement changes at most two copies of an adjoint rotation in the exterior algebra, giving quaternion degree at most four after restriction to the unit sphere. Five radial nodes, three axial Gauss–Legendre nodes and five azimuths therefore integrate each degree-four factor against its original Wilson staple. Interval arithmetic encloses the $75^2$ joint values and weights, including the solve residuals. An independent direct $24\times24$ determinant evaluation checks the negative-mass cold period-39 translated integral. [Cubature proof and replay](../reviews/paired_cubature_scope.md) · [Path factors](staple_paths.txt) · [Raw certificates](two_temporal_bonds.xz)

For fixed positive laws within the cold and hot two-bond fibers, write $r$ for their effective hot-to-cold odds after the vacuum has been included. Draw the two Ward histories independently. Multiplication by $(1+r)^2$ gives a numerator polynomial of degree at most two. The period-39 result at either prescribed endpoint mass is
$$
 \begin{aligned}
 \text{origin }0:&\quad P(r)/(1+r)^2>9/10^{15} &&(r\ge0),\\
 \text{origin }13:&\quad P(3)<0,\quad P(10)>0,\quad P(50)<0,\\
 &\quad D(r)/(1+r)^2>5/10^{14} &&(r\ge3).
 \end{aligned}
$$
Here $P(r),D(r)$ are the two original products multiplied by $(1+r)^2$. The translated numerator thus has exactly one simple odds root in each of $(3,10)$ and $(10,50)$. At period 36 the unique positive odds root is in $(1,2)$ at origin zero with normalized determinant above $5/10^{14}$ throughout, and in $(1,3)$ at origin twelve with normalized determinant below $-5/10^{14}$ throughout. These are different choices of exterior mixture at fixed bare mass. The unrestricted law supplies its own exterior distribution. [Exact sign-polynomial checks](paired_fibers.py)

Run the checks from this directory. The interval cubature uses python-flint 0.9.0 and 112-bit precision.

```sh
python3 -B paired_fibers.py two_temporal_bonds.xz
python3 -B check_paired_update.py
python3 -B certify_pair_cubature.py two_temporal_bonds.xz staple_paths.txt
```
