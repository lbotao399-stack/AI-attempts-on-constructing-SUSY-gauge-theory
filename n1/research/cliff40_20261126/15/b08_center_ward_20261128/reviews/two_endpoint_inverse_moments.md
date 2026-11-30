# Full inverse moments of the sampled lift from two endpoint rotations

Issue 149, Wilson–Majorana B08/C15. Independent calculation by OpenAI Codex for Li Botao, 30 November 2026. Input `1015a85f4b7992342546e25f5847a181864a6283`. Use the original normalized outgoing gauge transition at a fixed fine input $U$. Assume the fixed patch order and cutoff hypotheses of the [sampled superbox gap](sampled_superbox_gap.md), including its closed-margin version, and $z=4\kappa\log N$ for fixed $\kappa>0$. For every $r>0$ the actual untruncated inverse satisfies
$$
 \sup_{\substack{N\ \mathrm{sufficiently\ large},\ U\\ m\ge0}}
     \mathbb E\big[\|L_2(U,V;m)^{-1}\|^r\mid U\big]<\infty .
$$
The threshold in $N$ may depend on $r$, the patch and $\kappa$. The small-singular-value estimate below holds for arbitrary tags and fine fields, independent of the predictor cutoff. The cutoff assumption is used to bound the probability of losing a fixed positive gap.

**The cell test.** In one fine nine-cell trivialize the thermal spin sign on its embedded lift. For each of its 81 intermediate sites $i$, let $T_i$ be the adjoint fine transport from the final center to its embedded fine site along a coordinate-ordered path. Define the real color matrix $S$ as $1/81$ times the sum over $i$ of its shortest-path mean of $\operatorname{Ad}(V_{0i})T_i$, where $V_{0i}$ transports from intermediate site $i$ back to the final center. Thus $\|S\|\le1$. Each color matrix acts independently on spin and preserves real and imaginary parts.

Let $d$ be the square root of twice the internal fine Wilson kinetic form, $B$ the norm of the first residual $Q_1x-\sqrt3y$ and $H=\|(Q_2(V)y)_C\|$ on this cell. For fine spinor $x_0$ at the final center, its embedded $x_i$ differs from $T_i x_0$ by at most $\sqrt{12}d\le4d$. The normalized first average differs from $9x_i$ by at most $18d$. Denote the individual first-residual norms by $b_i$, with sum at most $9B$. Subtract $9T_i x_0$ from each of the 81 input vectors $\sqrt3y_i$ before applying the actual outgoing transport. The resulting error sum is at most $9B+81(18+36)d$. Dividing by $729$ gives
$$
 \|Sx_0\|\le (\sqrt3/81)H+B/81+6d .
$$

**Only two Haar rotations are needed.** Fix an original tag and integrate out every outgoing edge exterior to the cell. Its 216 internal edges are independent translated heat weights. Select the two depth-one endpoints in the positive and negative first-axis directions. They are nonadjacent, and each is incident on seven internal edges. Introduce independent Haar gauge variables at these two vertices, identity elsewhere, and write $V_{ij}=g_iW_{ij}g_j^{-1}$. Product Haar on links is unchanged at every $g$. Conditional on all $W$, the density in each $g$ is the exponential of a real linear form in its four unit-quaternion components. Inverse coordinates are linear conjugates. Each of its seven incident edge terms has coefficient norm $z$. The two conditional variables are independent and each has tilt norm at most $7z$. A quaternion translation reduces a tilt of norm $h$ to $\exp(h\cos\theta)$. Its normalized density is bounded by $C(1+h)^{3/2}$ by the one-link cap estimate for $h\ge1$ and boundedness on $0\le h\le1$. Thus the conditional density of the pair is at most $C(1+z)^3$ relative to product Haar. [Original tagged edge law and cap calculation](sampled_superbox_gap.md)

The internal gauge factors telescope on each shortest path. Only the two selected endpoint terms change, and they have a single shortest path each. Under the comparison Haar, the two full color transports in those terms are independent Haar rotations $R,T$ of $SO(3)$, including their fixed left and right factors. With all other terms combined in the real matrix $D$, we have $81S=D+R+T$. This reduction is conditional on arbitrary $W$, the fine field and the actual tag.

For every fixed real $3\times3$ matrix $D$ and scalar $s$, the Haar identity
$$
 \int_{SO(3)}\det(D+sR)\,dR=\det D+s^3
$$
follows by expansion in columns. The linear term has zero mean since the entries of $R$ have zero mean. The quadratic term also has zero mean since $\operatorname{cof}R=R$. The normalized Haar measure in this integral has total mass one. Two successive applications give $\mathbb E\det(D+R+T)=\det D+2$. Taking $T=R$ gives $\mathbb E\det(D+2R)=\det D+8$. Since these values differ by six, for every $D$ there exist $R,T$ with $|\det(D+R+T)|\ge3$.

The determinant is affine in the entries of each of $R,T$ separately on $SO(3)$. Indeed any term with two columns from a common rotation contracts its cofactor, which equals that rotation, and its three-column determinant equals one. After both reductions it is a linear combination of a constant, single entries and products of one entry of each rotation. Writing the rotations as adjoints of unit quaternions $u,v$, homogenize in each variable to degree two. This gives a real polynomial $F$ in eight coordinates of total degree four, whose value on unit pairs is $\det(D+R+T)$. At a suitable unit pair its absolute value is at least three, uniformly in $D$.

**A volume estimate for the determinant.** The ball of Euclidean radius three in eight dimensions contains the product annulus $1\le|u|,|v|\le2$. The ratio of the annulus volume to the ball volume is
$$
 \frac{[(2^4-1)\pi^2/2]^2}{3^8\pi^4/24}=\frac{50}{243}.
$$
The radial directions of a uniform point of this product annulus are independent uniform unit quaternions. If $|\det(D+R+T)|<81^3 t$ on Haar fraction $h$ of the angular pairs, homogeneity gives $|F|<16\cdot81^3t$ on a fraction $\delta=(50/243)h$ of the ball.

Draw rays from a unit pair where $|F|\ge3$. In a ray interval of length $l$ the polar density is proportional to $s^7$. A subset of relative unweighted length $a$ has at most fraction $8a$ of its weighted measure, by bounding its density by $l^7$. Thus on some ray the polynomial sublevel set has relative length at least $\delta/16$ when $\delta>0$. In any subset of an interval of relative length $a>0$, one can choose five points with all mutual distances at least $al/10$, by successively removing intervals of length at most $2al/10$. Lagrange interpolation at ray parameter zero bounds the absolute value at the chosen unit pair by $5(10/a)^4$ times the supremum over these five points. Therefore $h\le C t^{1/4}$ for an absolute constant independent of $D$. As $\|S\|\le1$, the least-singular-value event $\sigma_{\min}(S)<t$ implies $|\det(81S)|<81^3t$. Restoring the two tilted site variables and integrating $W$ yields
$$
 \mathbb P\big(\sigma_{\min}(S)<t\mid U,\mathrm{tag}\big)
 \le C(1+z)^3t^{1/4},\qquad 0<t\le1 .
$$

**Global tail.** Partition the torus in final-cell units into rectangles of side lengths from $A$ to $2A$, with $A$ fixed for the moment exponent. The tests $S$ of different cells use disjoint internal outgoing bonds and are independent conditional on $U$ and the tag. If one cell has $\sigma_{\min}(S)\ge t$ in a rectangle, its center obeys the cell estimate with $t\|x_0\|$ on the left. A monotone fine path inside this rectangle to any fine site has length at most $72A$. In this paragraph take $d$ from the whole rectangle. With $M=(18A)^2$, the square root of its largest possible fine volume, use $\|x\|\le M(\|x_0\|+\sqrt{72A}\,d)$ and $\sqrt3\|y\|\le\|x\|+B$. Cauchy–Schwarz therefore gives, for $0<t\le1$, a massless joint lower coefficient $c_A t^2$ if every rectangle has a passing cell, where one can take
$$
 c_A=\frac{3}{4\left[3M^2/81^2+(1+M/81)^2+
                  2 M^2(6+\lceil\sqrt{72A}\rceil)^2\right]}.
$$
Only the internal fine kinetic edges of the disjoint rectangles are used. For $m\ge0$ the bare correction is nonnegative and the deterministic first lift $L_1$ is invertible. Its original Schur substitution gives $\lambda=\sigma_{\min}(L_2)\ge c_A t^2$. The union bound and the tag marginal now give
$$
 \mathbb P(\lambda<c_At^2\mid U)\le N^4
       [C(1+z)^3 t^{1/4}]^{A^4}.
$$
In particular the singular event has probability zero for each finite volume in this regime. At large $N$ choose $A$ with $A^4/8>r+4$. For $0<s\le N^{-1}<c_A$, set $t=\sqrt{s/c_A}$. Integration against $r s^{-r-1}\,ds$ on this interval yields at most
$$
 C_{A,r}(1+z)^{3A^4}N^{4+r-A^4/8}.
$$
This tends to zero since $z=4\kappa\log N$. On the interval $N^{-1}<s\le g$, the separate fixed-threshold high-probability bound for the sampled matrix, taken with $p>r$, bounds the same integral by $N^{r-p}$. That complement bound applies to every $m\ge0$ since the mass term is positive; shrinking $g$ by a fixed factor handles either convention at the upper endpoint. Finally the integral above $g$ is at most $g^{-r}$. This proves the full inverse-moment assertion. [Bound for the fixed threshold](sampled_superbox_gap.md)

At a negative mass the same conclusion is not proved over all fine fields. When the fine Wilson Hermitian form has the positive massive floor $hI$, completing the first square gives $\operatorname{Re}L_2\ge3hI/(1+h)$ for every outgoing field. In particular $h\ge c/\beta$ bounds its inverse by $(1+\beta/c)/3$ pointwise. Negative-mass fine fields outside such an event require another estimate. [Deterministic Schur estimate](../physical_period/neumann_second_lift.md)
