# Many separated insertions with a bound at their scaling dimension

## 1. Statement

We need a bound exponential in the **number of fields**, with a base controlled as their supports shrink. A bound at each fixed length with a length-dependent constant is insufficient. We prove a refinement of [Operators Proposition 1](../overlap_schedule_operators_dec26.md) for the simple groups under [Positive products](simple_positive.md). We use [Local columns](simple_columns.md), including the growing-order choice there, [the connected norm](../overlap_division_connected_dec24.md) (1)–(3), [Products](../overlap_schedule_products_dec26.md) (6)–(7) and [Short](../overlap_schedule_short_distance_dec26.md) Lemma 1 at the parent revision of Start. We only require a volume-uniform vacuum deficit here. No symmetry under boosts or real-time field bound is used.

Fix $\Delta\ge 3$, $\eta>0$, constants $c,C_0>0$ and $0<\epsilon<1$. Use fields of tops $3\le w_i\le\Delta$, of coordinate norm at most one in the fixed bases, tested on
$$
                      f_i((x-z_i)/\epsilon),                         \tag{1}
$$
with $f_i$ in the unit ball of $C^J$ in a fixed ball of radius $C_0$. Here $J$ is fixed **independently of the length of the list**, for instance $2\lceil\Delta\rceil+10$ in derivative-compatible coordinates. Use periodizations on the torus. We can take $\epsilon$ below a fixed small threshold. A derivative of order $k$ in a field is included in $w_i$ and can be taken on the test, at cost $\epsilon^{-k}$. There is no $\epsilon^{-4}$ in (1).

Assume the supports have pairwise distance at least $c\epsilon$. Suppose on balls of radius $r\le1$ the number of centers is at most
$$
         C_0(1+r/\epsilon)^b,\qquad 0\le b\le4,\qquad d_b=(b-3)_+ .  \tag{2}
$$
We may increase the fixed constant to allow the displacement of centers within supports. With no packing hypothesis take $b=4$, choosing one point of each nonempty support as center up to a bounded enlargement of shapes. In particular a reflected column of time translates with spacing $\epsilon$ and spatial radius $O(\epsilon)$, in each cell of side $1/2$, obeys (2) with $b=1$. For $r>1$ admit the additional factor $C(1+r)^4$, which follows by covering by small balls also in periodic distance.

Use the single fields of Products with their whole singleton scalar removed, before the translation correction in Positive products section 5. At a selected period $D$,
$$
   \left|\omega_D\left(\prod_{i=1}^n O_i\right)\right|
        \le e^{C D^4}\prod_{i=1}^n
                           C\epsilon^{4-w_i-d_b-\eta}.               \tag{3}
$$
The constant in (3) does not depend on $n,D,\epsilon$. There is **no** $d_b$ loss for $b\le3$ with the pre-ratio choice in section 2. The $b\le2$ conclusion in particular only needs the ordinary $29/10$ total-norm decay of Short. By section 5 the corresponding one-cell bound holds on four-space centered fields without the volume factor. The proof works for the interacting estimates in this directory, including $SU(2)$. It is not a statement about positivity of each cutoff.

## 2. Choices of powers and norms

Write $H_s=M_{0,s}=a_0/a_s$ in this note only, $R=L_{s+1}$, $j=J_{s+1}$. For the full range of $b$ use the pre-ratio choice of Local columns section 5 also for the linear cost $C_j$ at weight three with output cover exponent three. Explicitly we can require $1+C_j\le R^{1/j}$ eventually, since the constant of Columns (2) for these numerical costs is fixed before choosing the ratio. This changes no physical observable or mark on a fixed array. It is a condition on the selection of the sequence of ratios. In particular for every $\delta>0$
$$
    \prod_{s=l}^{q-1}(1+C_{J_{s+1}}) L_{s+1}^{-3}
                  \le C_\delta M_{l,q}^{-3+\delta}.                \tag{4}
$$
The finitely many early levels contribute one fixed constant. When $b\le2$, the exponent $-29/10$ on the right works throughout the proof instead, by the ordinary ratio condition, increasing the ratio for the extra unit of cover as in Columns. Polynomial costs $p_s$, $R$, $C_j$, $b_s$ and all products of fixed powers of these cost at most $C_\nu H_s^\nu$ for each $\nu>0$. Here $b_s$ is the cover radius parameter of the integration, distinct from $b$.

Take $0<\delta<1/100$ and $0<\zeta<\delta/100$, so small that
$20\delta+3\zeta(\Delta+3)<\eta$. Take $q$ first with $H_q\ge\epsilon^{-1-\zeta}$ and put $Q=H_q$. Then
$$
 \epsilon^{-1-\zeta}\le Q\le C_\zeta\epsilon^{-1-2\zeta}.             \tag{5}
$$
Indeed the last ratio is a subpower of $H_{q-1}$. We take $\epsilon$ sufficiently small that $q$ is above all the needed singleton references. Use the actual numerical arrays evaluated on the tests, including the support of each read, keeping the sums over sets **inside** the supremum over roots. For a family of radii $r_i$ a set $I$ has radius $\prod_{i\in I}r_i$. Use the positive absolute majorants with cover exponent two unless another exponent is specified. Nonnegative upper bounds in these norms include all parities and the sign changes of reflected words. Only singleton terms are projected or subtracted in the recursion. For distinct labels there is no coincident support on which to evaluate a Taylor subtraction, and there is no bare joint mark in the exponent. This remains true at the starting stencil for sufficiently large depth at each fixed list and $\epsilon$.

We record two facts about numerical costs.

1. On the linear map, after summing output and input roots, the factor is $C_jR^{-3}$, also for the extracted scalar. In fact each input root has one parent. The weight-three gain applies before counting children, by Local columns (1) and [Columns](../overlap_schedule_columns_dec26.md) (2) with the lowest weight. The norm applies to a regular entry after scalar extraction at its own level, or to its exceptional part with the paid flag. No lower positive reading has to vanish. One may use the same bound with a fixed number of spare output cover units. In the supremum norm the factor is instead $C_j R$.
2. For an input of norm $h$ and a subarray of norm $t$ carrying a specified label, the nonlinear output carrying that label is bounded in the supremum norm by
$$
        \sum_{k\ge2} k\,p_s^{k-1}t h^{k-1}\le C p_s h t
                    \qquad (p_s h\le1/4).                           \tag{6}
$$
Indeed it must use that subarray once. In the absolute polarized bound of Connected (3), choose its one occurrence before summing the other $k-1$ inputs. The $1/k!$ is retained. Products (7) uses exactly this geometric bound on numerical arrays. The same proof works with fixed spare output cover units by the preselected reserves of the step. It includes the scalar. The constants for colors and slot operations are per occurrence, absorbed in $p_s$. No norm of tensor tests of increasing differential order and no $n!$ occurs here. At an early level of fixed $J_s$ the external variables are square zero and the inputs are already evaluated, so one needs no inverse for $n$ labels there.

## 3. Finer than the separation

For $s\ge q$ take temporary radii
$$
                    r_{i,s}=r_* H_s^{4-w_i-4\delta},
                        \qquad 0<r_*\le1 .                           \tag{7}
$$
An increasing radius is allowed for a low-dimensional singleton. Its unweighted entry has bound $C H_s^{w_i-4+\delta}$ in the one-label norm by Products (6). For this application $\rho_s=b_s^2a_s\le C\epsilon$ by (5) and the subpower estimate, so the one-label test norm is bounded. For an input derivative of order $k$, use $w_i-k$ on the column and $\epsilon^{-k}\le C H_s^k$ on the test. This proves the same bound. A root at cover size $m$ can read a point of the support within $C(1+m)b_s a_s$. At most $C(1+m)^4$ different labels can occur there by separation. A spare cover unit pays this factor. Thus the one-label sum with (7) has supremum norm at most $C r_* H_s^{-3\delta}$, also with the extra output reserve needed below.

For an entry with $l\ge2$ labels the cover size is bounded below by
$$
        c'(l-1)\epsilon H_s/b_s\ge c''(l-1)H_s^\theta,\qquad
                       \theta=\zeta/(2+2\zeta)>0.                   \tag{8}
$$
A connected traversal has to visit the $l$ supports whose pairwise distances are at least $c\epsilon$, and a ball of the cover has diameter $O(b_s a_s)$. This proves the first inequality as in Positive products (5). For the second use $\epsilon\ge H_s^{-1/(1+\zeta)}$. The change from input radii $r_{i,s+1}$ to output radii $r_{i,s}$ costs at most $H_{s+1}^{(\Delta+1)l}$. The same upper bound applies if extracting **directly** at the smaller fixed radii
$$
                       r_i=Q^{-4\delta-d_b}r_{i,q}.                 \tag{9}
$$
The exponential paid by one cover unit in (8) absorbs these powers, $1+C_jR$, and a fixed constant. This holds uniformly when $Q$ is large since $l\le2(l-1)$. The one-label bound and (6) without the designation then give a mixed sum at most $C r_* e^{-c_1 H_s^\theta}$ by downward induction from zero, also with one extra unit at the output. To see the induction, $p_s$ times the incoming sum is below $1/4$ for large $Q$, and the linear plus nonlinear bound before the change of radii is at most $C(1+C_j R)r_*$. Use (8) on this bound. This also handles direct extraction of all the multi-label scalars at (9). Their total cost above and including step $q$ is at most $C D^4$ since there are $D^4a_s^{-4}$ sites and $\sum_s H_s^4 e^{-c_1 H_s^\theta}<\infty$. Singleton scalars were removed.

At and below $q$ use (9). Define $T_s(i)$ to be the sum **over all roots** of the costs for sets containing $i$, with output cover exponent three, and $T_s=\sup_i T_s(i)$. Changing the temporary radius at $q$ contributes at least one factor $Q^{-4\delta-d_b}$. For a fixed label $i$ only $C(1+Q\epsilon+(1+m)b_q)^4$ roots at cover $m$ can occur. The estimates above can be used at exponent four before summing these roots, by the same fixed reserves. Since $Q\epsilon\le C Q^{2\zeta}$ and $b_q\le C_\zeta Q^\zeta$, we have
$$
                       T_q\le C r_* Q^{-5\delta-d_b}.                \tag{10}
$$
Using the norm of a single set in place of the sum over sets containing $i$ would fail to prove this statement.

## 4. Coarser than the separation

Let $h_s$ denote the full supremum norm with cover exponent two and fixed radii (9). For $s\le q$,
$$
               h_s\le C(1+b_s)^8 M_{s,q}^{b}\, T_s .                \tag{11}
$$
Indeed split the contributions at a root according to cover size $m$. For a set to contribute there, any one designated label in it must be within $C(\epsilon+(1+m)b_sa_s)$ of the root. There are at most $C(1+m)^8(1+b_s)^8 M_{s,q}^{b}$ such labels by (2), including for radii larger than one. Here $a_s/\epsilon\le C Q/H_s$. Sum the corresponding $T_s(i)$, allowing overcounting, and take the sum in $m$ with the spare $e^{-m}$.

For $s<q$ let $B_s(i)$ denote the corresponding total of newly extracted scalar costs with label $i$, after omitting the singleton subtraction. By the linear estimate, then (6) with $t\le T_{s+1}(i)$,
$$
     T_s(i)+ B_s(i)
        \le \left(C_jR^{-3}+C(1+\epsilon H_s+b_s)^4 p_s h_{s+1}\right)T_{s+1}(i)
                         \qquad(p_s h_{s+1}\le1/4).                 \tag{12}
$$
To pass from the supremum norm in (6) to this total, take the output at exponent four. At cover $m$ the number of roots that can read $i$ is at most $C(1+\epsilon H_s+(1+m)b_s)^4$. One unit of cover pays for the sum in $m$. The factor $\epsilon H_s$ can be large even below $q$, so by (5) we use
$$
     T_s(i)+ B_s(i)
        \le \left(C_jR^{-3}+C(1+b_s)^4 Q^{8\zeta}p_s h_{s+1}\right)
                                                        T_{s+1}(i). \tag{13}
$$
The linear term does not pay this factor. For that term both ends already sum roots.

Inductively the nonlinear coefficient in (13) is at most $R^{-3}$. In fact whenever this holds at all finer steps below $q$, (4) and (10) give
$$
     T_{s+1}\le C_\delta r_* Q^{-5\delta-d_b}
                               M_{s+1,q}^{-3+\delta}.
$$
Putting this into (11) and using $M_{s+1,q}^{b-3+\delta}\le Q^{d_b+\delta}$ bounds
$h_{s+1}$ by $C_\delta r_*(1+b_{s+1})^8 Q^{-4\delta}$. The factors $R^3p_s(1+b_s)^4(1+b_{s+1})^8$ cost at most $C_\delta Q^\delta$ for all $s<q$. This gives both required smallness conditions, uniformly as $Q$ increases. The alternative exponent $-29/10$ in (4) gives the same conclusion for $b\le2$.

Consequently the sum of $B_s(i)$ over $s<q$ is bounded by a constant for each label, since the ratios are at least three. The sum of all these scalar costs is at most $Cn$. The full array at level zero has bounded norm by (11), so as in Positive products (6) the absolute coefficient at the specified labels is bounded by
$$
              e^{CD^4+Cn}\prod_i r_i^{-1}.                           \tag{14}
$$
Here the base density, marked arrays at level zero, final contraction and vacuum division cost $e^{CD^4}$ in total. The estimate uses the same initial ratio and vacuum condition as Positive products. For $r_i^{-1}=r_*^{-1} Q^{w_i-4+8\delta+d_b}$ use (5), its lower bound when this exponent is negative, and the choices of powers. This gives (3) after the fixed-period limit.

## 5. Removing the volume factor

Tile the box by cells of side $1/2$ at the available reflection planes, as in Positive products sections 3–4. Each cell carries a word of fields, with internal separation $c\epsilon$ and margin $c\epsilon$ to the faces. Suppose inside the cell (2) holds, with a different $\epsilon,b,\Delta$ allowed from cell to cell. The reflected filling of any one cell has separation at least $c\epsilon$ and still satisfies (2) up to a fixed factor, since a ball of radius one meets only a bounded number of cells. Reflection preserves the spaces of each bounded top in the initial labels, including the possible derivative coordinates. The cost of reflection is bounded per insertion. For a filled cell $c'$ containing the index set $I_{c'}$, (3) gives after taking the $1/(2D)^4$ power
$$
             e^{C/16}\prod_{i\in I_{c'}}
                        C\epsilon^{4-w_i-d_b-\eta}.                 \tag{15}
$$
Empty cells give one. The chessboard inequality proved in Positive products gives the product of these bounds. This first applies to the fields with the original singleton scalar removed. In particular their single-label means have the bound with $b=0$, by filling with only that label. Centering individual fields thus gives (15) after a per-field cost, by expanding over subsets. A further change of the singleton scalar cancels identically upon centering.

This argument uses the reflected words at fixed physical period, with the cutoff already removed. We can pass to four-space and use translation invariance of the centered separated functions to place the grid at an arbitrary offset. A chosen fixed finite number of other occupied cells of arbitrary fixed geometry and finite tops can always use their own constants by the same argument, provided their supports have positive internal separation and margin. These constants enter only for those cells. This gives the needed independence of the length of an arbitrarily long column. It also explains why the full four-dimensional packing loss $d_4=1$ of (3) is unnecessary for the operator estimates.

[Finite tests](check_simple_sparse.py) check the power inequalities, norm conversion and the dependence on the area occupied by an insertion. The many-label recursion itself requires the conditional inputs specified above.
