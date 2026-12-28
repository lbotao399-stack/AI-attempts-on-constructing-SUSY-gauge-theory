# An exact neighboring-ray test and the minimal ten-odd sector

Use [Rays](RAYS.md) with its Taylor coefficient conventions. We prove
$$
 H_2^{10}(\delta;24)^{SL_2(\text{derivatives})}=0 .               \tag{Z1}
$$
The scalar in this equation is taken after color invariants. The proof first sets the variation of the even jets aside by a filtration that preserves derivative rotations. The main local test applies to arbitrary color spin on a ray.

## 1. Which transitions are forced

Take the finite dual at fixed derivative pair, even count and odd count, so the differential becomes a boundary. Give the even letters weight their total derivative order. The boundary never decreases this weight. At equal weight we have the homology boundary of the positive two-variable Lie algebra
$$
 \mathfrak{sl}_2\otimes (x,y)\mathbb C[x,y]
$$
with even factors as spectators. Indeed the transpose of the odd differential merges two odd letters by their color bracket and adds indices. The transpose of a term varying an even jet adds a positive odd index to that even letter. This first filtration preserves both rotation groups. Within its equal-weight differential take only the odd variables for now.

Write the boundary as $d_0+b$, with $d_0$ the mergers on a single ray. On each fixed derivative pair this first part has an orthogonal contraction to the tensor product of the ray harmonic spaces of Rays §1. Denote projection and inclusion by $P,I$, and put
$$
 a=d_0^*(d_0d_0^*+d_0^*d_0)^{-1}
$$
off the harmonic space and zero there. This operator preserves the total index on each ray, since the Laplacian is a sum of ray Laplacians, and the adjoint splits within a ray. Every merger in $b$ strictly lowers the sum of Euclidean norms. Thus the finite complex on the harmonic spaces has the transferred boundary
$$
                      D=P b(1+a b)^{-1}I .                         \tag{Z2}
$$
For clarity, if $J=(1+ab)^{-1}I$, use $d_0 a+a d_0=1-IP$ and $d_0 b=-b(d_0+b)$ to obtain
$(1+ab)(d_0+b)J=I P b J$. This gives the chain identity and $D^2=0$ since $P J=1$. The leading map of $J$ for the norm filtration is the inclusion of harmonics. It is a homology isomorphism on the associated complexes, so $J$ is a quasi-isomorphism by finite filtration. This also proves that a closed vector with nonzero harmonic component at its highest norm is nontrivial whenever the next higher odd degree has no harmonic configurations anywhere. For example the comparison with $J$ can then be performed by descending subtraction, preserving this leading component.

Each term of (Z2) decreases weakly every hinge weight
$$
                    \sum_A |\det(R,A)|
$$
for a fixed ray $R$. Splits within rays preserve all these weights. The decrease at a merger is strict exactly when the two inputs are strictly on opposite sides of $R$.

Suppose two consecutive occupied rays $P_0,Q_0$ have primitive determinant of absolute value one and respective occupancies $p,1$, with $p\ge1$. Consider the row in which their occupancies change to $p-1,0$, with a new single letter at
$$
                            pP_0+Q_0                              \tag{Z3}
$$
and all other rays unchanged. For these two configurations hinge weights agree at and outside the closed cone between the rays. A merger in (Z2) with either input strictly outside the cone would strictly decrease one of these common weights, by taking a ray between its inputs still outside the cone. Hence every merger lies inside that cone, including its boundary. Exterior factors on spectator rays start harmonic and stay untouched, since on the subspace with harmonic spectators the inverse Laplacian and adjoint in $a$ reduce to those on the cone. After fixing the exterior ordering, (Z2) on this block is therefore the local cone map tensored with the identity, up to a common sign. This argument uses one and the same contraction for all pairs.

## 2. A roots-of-unity detector for every spin

In the cone use the two rays as integral coordinates. Write $X_i$ for the color space at $iP_0$, $i\ge1$, and $Y_n$ at $nP_0+Q_0$, $n\ge0$. Total second coordinate is one and total first coordinate is $T_p=p(p+1)/2$. At odd count $p+1$ there is precisely one harmonic configuration, of color type $V_p\otimes V_1$. At odd count $p$ the only one is $V_{p-1}\otimes V_1$ with mixed letter $Y_p$. This uses the triangular cost of the pure ray. In particular the only possible common spin that could map is not predetermined by this count. We claim that the local map is injective on the single spin-$p$ summand.

Choose color vectors $+,0,-$ of weights $1,0,-1$ with $[0,+]=+$. Take the weight-$p$ vector
$$
          A=X_1^+\wedge\cdots\wedge X_p^+\wedge Y_0^0 .
$$
If its transferred image were zero, $J A$ would be an actual cycle. Every nonidentity term of $J$ increases the mixed first coordinate, since the nonray mergers involve the unique mixed letter, and the ray homotopy cannot split it. Thus its corrections have $Y_n$ with $n>0$. A weight-$p$ correction must have exactly one zero weight and all other weights positive. The zero cannot be mixed, since the $p$ distinct pure positive letters alone would cost $T_p$. Writing the unique zero as $X_m^0$ gives $1\le m<p$ since the other pure letters cost at least $T_{p-1}$.

Evaluate the weight-$p$, length-$p$ boundary on
$$
 X_{i_1}^+\wedge\cdots\wedge X_{i_{p-1}}^+\wedge Y_n^+
       \longmapsto \det(\zeta_a^{i_b})_{a,b=1}^{p-1}\,1^n ,
$$
where $\zeta_a$ are all nonidentity $p$-th roots of unity. Move the unique zero letter of a correction to the front. Its boundary is, up to sign, the derivation adding $m$ to each of the other indices in turn. On the determinant the sum of the pure terms multiplies the value by $\sum_a\zeta_a^m$, by expansion in permutations. The mixed term multiplies it by one. The total is zero, including any coincident pure indices by alternation. The boundary of $A$, however, evaluates to the determinant with exponents $1,\ldots,p$ on **all** the $p$-th roots of unity, up to sign. This follows by expansion in its last row. It is nonzero by the Vandermonde formula, also for $p=1$.

The transfer is color equivariant and the target has no spin $p+1$. Weight $p$ in the domain can belong only to spins $p+1,p$. Consequently the spin-$p$ arrow is nonzero and injective. For any given input configuration having no other contributing columns to that row, its coefficient in a cycle must therefore have zero projection on spin $p$ for this pair. There is no assertion that arbitrary configurations always have such private rows.

## 3. The central configuration and its remaining cycles

At $r=10,j=24$, all even jets have order zero on the ray page by the derivative minimum. Thus in the filtration by even order their positive-order terms have zero homology at this count. The even constants are $\operatorname{Sym}^2 V_1=V_0\oplus V_2$. It suffices to prove that the purely odd homology has no derivative scalar of color spin zero or two. At the central derivative pair $(12,12)$, all nine distinct odd indices of orders one through three are forced and the last index is $(2,2)$. The ordered ray spins are
$$
    (3,1,2,1,3)\quad\text{on}\quad
    ((1,0),(2,1),(1,1),(1,2),(0,1)).
$$
There is no other column and no length-eleven ray configuration. Each consecutive pair qualifies for §2, reversing its orientation when needed. Its four target rows are distinct. In the tensor product the spin-zero and spin-two multiplicities after imposing these necessary equations are both at most one.

Here are details of the small integer test for that last statement. In $V_s=\operatorname{Sym}^{2s}\mathbb C^2$ number monomials by their exponent $u$ of the second variable. Color raising lowers $u$ by one with coefficient $u$. For $V_s\otimes V_1\to V_s$ use the first transvectant divided by two. It replaces $(u,v)$ by $u+v-1$ with coefficient $sv-u$, and is a nonzero equivariant map. Impose raising and the four equations in this order, first and second rays, third and second, third and fourth, fifth and fourth. Over the prime $1000003$ the column counts and upper bounds on joint nullity including raising are

| weight | columns | raising alone | one | two | three | four |
|---:|---:|---:|---:|---:|---:|---:|
|0|249|9|6|3|1|1|
|2|215|37|24|11|3|1|

Integer minors certify these upper bounds over characteristic zero. See the standalone [matrix test](ray_colors.py) and [receipt](ray_colors.txt). Neither the table nor the proof requires equality of rational and modular ranks.

For a common color vector $v$ take the wedge of the ten **distinct** indicated currents, each of color $v$. It is a cycle by $[v,v]=0$. The harmonic projection on its configuration is the tensor product of the symmetric traceless projections of $v^{\otimes s}$ at the occupied ray spins, by Rays §1. Its spin-zero and spin-two components as a symmetric polynomial of degree ten in $v$ are both nonzero. Indeed partition the spins into two groups each summing to five and pair their factors with the corresponding powers of the null vectors $(1,i,0)$ and $(1,-i,0)$. On the real unit sphere this gives $(1-v_3^2)^5$. Its mean is positive and its pairing with $3v_3^2-1$ is nonzero, since the mean of $v_3^2$ for this density is $1/13$ by integration by parts. The relevant color summands $V_0,V_2$ in $\operatorname{Sym}^{10}V_1$ have multiplicity one. Therefore each maps injectively into homology by §1, using the absence of length-eleven ray configurations. They exhaust the two upper bounds.

Finally the derivative raising operator $x\partial_y$ on the dual currents acts on the same wedge. Its action on the nine lower letters vanishes by repetition. It replaces $(2,2)$ by $(3,1)$ with coefficient two. The new spins in some order are $(3,3,1,1,1,1)$, again partitionable into sums five and five. The same nonzero harmonic projection argument proves that both color summands still inject in this neighboring derivative weight. Thus derivative raising is injective on the two relevant central summands in homology. In particular there is no derivative scalar. This establishes (Z1) by the rotation-equivariant even-order filtration and finite duality. It uses no subtraction of bounds from two different derivative pairs.
