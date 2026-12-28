# The derivative character at ten odd letters

We use the [first polynomial differential](../reduced_differential_20261228/First.md) (2), Taylor coefficients as in [Rays](RAYS.md), and color invariants throughout. Derivative spin is denoted by $\ell$, with weights $-\ell,\dots,\ell$. The derivative order in $H_h^r(\delta;j)$ is $j=N-2h$. Thus the derivative weight of bidegree $(a,b)$ is $(a-b)/2$. The assertions below are in characteristic zero.

**Theorem.** At $N=28$ and $r=10$, all the classes are detected by restriction to one color axis. They are spanned by products of five jets of $S=\partial_x c\cdot\partial_y c$ and by $(b\cdot b)$ times products of five jets of $S$. Every product here contains a positive derivative of $S$. The derivative multiplicities are

| even letters $h$ | order | $\ell=0$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | total dimension |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 28 | 11 | 32 | 41 | 46 | 38 | 27 | 15 | 6 | 2 | 1592 |
| 1 | 26 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 2 | 24 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |

All other entries vanish. At $N=28,r=11$ all entries vanish as well.

## 1. Derivative multiplicities without a difference of upper bounds

By [Ten ordinary currents](TEN-ZERO.md), the pure odd central weight has dimension at most $2247-1971-58=218$. See also the [separate exterior calculation](Exterior.md). We give an integer lower bound that determines every spin. Write $c=\sum_{a+b>0}z_{ab} x^a y^b$ on a fixed unit color axis, with $z$ odd. Let $A_j$ here denote the ambient space of exterior monomials of length ten and bidegree $(14+j,14-j)$ in this scalar series. Denote by $D_j$ the span of restrictions of the products of five $S$ jets of this bidegree. Boundaries vanish on the axis, and all these products are closed by simultaneous color invariance. The spaces $D_j$ are the weights of a subrepresentation since $S$ transforms with determinant one under derivative $SL_2$.

The lowering map $F$ takes $z_{ab}$ to $(b+1)z_{a-1,b+1}$ for $a>0$ and to zero otherwise. The coefficient follows from the factorials of the Taylor basis. For $j\ge0$, $F$ injects $A_{j+1}$ into $A_j$. The multiplicity of spin $j$ in the restricted products is
$$
 \dim(D_j+F A_{j+1})-\dim A_{j+1}.
$$
Indeed a stable complement to $D$ gives $D_j\cap F A_{j+1}=F D_{j+1}$. Thus a rank lower bound for one concatenated matrix gives a multiplicity lower bound, without knowing any adjacent product rank.

The coefficient of $z_{ab}z_{cd}$ in the jet of $S$ at $(a+c-1,b+d-1)$ is $ad-bc$ for increasing indices. A negative index has zero coefficient. To compute a row, pair the ten indices in all perfect matchings. Take the exterior sign, multiply the five determinants and collect by the unordered multiset of jet indices. Multiply by the factorial of each multiplicity because the five even slots are labeled before collecting. For $F$ change one index and restore the exterior order with its sign. The nine cheapest distinct remaining letters have cost 20, so it suffices to enumerate individual orders through eight.

The [integer computation](spin.py) gives the following [output](spin.txt). The second numerical column is the number of independent lowering columns. The third counts products with nonzero restriction. Elimination uses only integer multiples and division by common integer factors. Every operation preserves the rational span.

| $j$ | $\dim A_j$ | $\dim A_{j+1}$ | products | combined rank | copies |
|---:|---:|---:|---:|---:|---:|
|0|358|336|3545|347|11|
|1|336|285|3424|317|32|
|2|285|214|3058|255|41|
|3|214|143|2563|189|46|
|4|143|79|1927|117|38|
|5|79|37|1327|64|27|
|6|37|13|784|28|15|
|7|13|3|377|9|6|
|8|3|0|136|2|2|

The nine lower bounds sum to 218. Each derivative representation here has integral spin, hence contributes exactly one dimension at zero weight. It follows that the bounds exhaust the cohomology, the products generate, and restriction is injective. The sum with factors $2j+1$ is 1592. The row at $j=0$ gives eleven scalars.

## 2. Two even letters at the minimum cost

At $(12,12)$ the derivative cost $24=c(10)$ forces one harmonic configuration, with ray spins $(3,1,2,1,3)$ as in [Neighbors](NEIGHBORS.md) §3. Both even indices are zero. Use the transferred dual boundary of [Ten plus one](TEN-ONE.md) §1 with two distinguished module factors instead of one. More explicitly, polarize the two even factors, let the ordinary currents act by the sum of their actions on the two labels, then restrict to symmetric tensors. The contraction still acts only on ordinary letters, and the same strictly decreasing weight proves finiteness. For each hinge include both distinguished indices.

The four ordinary adjacent rows give the necessary projections of Neighbors, since a merger onto a distinguished slot would increase its degree. They leave at most two scalar coefficients, one for each of the two summands $V_0,V_2$ of $\operatorname{Sym}^2 V_1$ on the even slots. There is a further necessary row. Move the single letter on $R=(2,1)$ onto the first distinguished index and leave the second index zero. Every hinge is unchanged. Thus no cross-ray merger can occur. Once any ordinary letter is absorbed, only the first label can have absorbed it and its index must be parallel to $R$, by the hinge at $R$. No other ordinary index on this ray is available, so the only operation is the single adjoint bracket. In polarized coordinates this is the bracket on the second ray and the first distinguished label, leaving the other factors alone. Extracting this ordered component of the symmetric output is legitimate since the two output indices are different.

This row is nonzero on any nonzero coefficient with the even pair in spin zero. On that factor the map is $u\mapsto\sum_i [u,e_i]\otimes e_i$ in an orthonormal color basis. It is injective on the single-ray vector by the trivial center of the color Lie algebra. Tensoring with the identity preserves injectivity. Hence the joint dimension is at most one. An independent [integer implementation](minimum.py) starts with 1408 coefficients of weight zero in the five spins and the symmetric pair, imposes raising, the four adjacent transvectants and this last bracket, and obtains [successive dimensions](minimum.txt) $46,30,14,4,2,1$.

To attain this bound, write $S_{ab}$ for the Taylor coefficient. Use the product
$$
        (b\cdot b)S_{03}S_{12}S_{20}S_{30}^2
$$
of bidegree $(14,10)$. Put $b=t e$ and take all odd letters along the same axis $e$. The coefficient of $t^2$ times the lexicographically ordered wedge of all nine letters of orders one to three and $z_{40}$ is 288. To see it, the last three slots must use the three letters of second index one with three of second index zero. Among the remaining four letters $S_{03}$ must pair $(0,2)$ with $(1,2)$. Then $S_{12}$ takes $(0,3),(2,0)$. The remaining pairs use $(1,0),(2,1)$ for $S_{20}$ and $(3,0),(1,1)$ and $(4,0),(0,1)$ for the two copies of $S_{30}$. The absolute coefficient is $2!\cdot2\cdot6\cdot1\cdot3\cdot4$ and ordering gives the positive sign. This proves a nonzero class.

For the spin upper bound, all nine cheapest indices are forced at this order and the one remaining index has order four. Thus the ray page is empty in weights above two. The full cohomology is derivative invariant, has at most one central copy and has a nonzero weight-two vector. It is exactly one spin two. Its span by the indicated products and injectivity of restriction follow from irreducibility.

## 3. Exhaustion

[Ten plus one](TEN-ONE.md) treats $h=1$. For $h\ge3$ at length ten, $28-2h<24$. At length eleven, $c(11)=28$ forces $h=0$, and the last rank in [Ten ordinary currents](TEN-ZERO.md) excludes it. Thus there are 219 central classes and 1597 dimensions over all weights at length ten. Axis restriction separates the two surviving even counts by the degree in $t$. This argument concerns the first differential only.
