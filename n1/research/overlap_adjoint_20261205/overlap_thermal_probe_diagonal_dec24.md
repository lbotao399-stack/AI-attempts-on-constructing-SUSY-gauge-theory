# A mean-square estimate on the original fields before integrating the links

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the physical law](overlap_thermal_probe_target_dec24.md)
and [products (1)](overlap_thermal_probe_products_dec24.md)
through **9646a52e5225390a126bf358b893cec7bea73d84**.

## 1. The retained diagonal for arbitrary bounded arrays

Use one or two width-$b$ cells of a common ternary grid, equal
or disjoint. Take $k$ a power of three dividing $b$ and $u=b/k$
with $u\ge 4L$, $L=\lceil\beta\ell^2\rceil$. Let $M=k^4$.
Use a path column $v$ with site data $b^{-2} f(x)$ in the first
cell, and $w$ with $b^{-2}h(x)$ in the second, as in the target.
The site norms of $f,h$ are at most one. Take any one of the
contractions $Y$ of products (1) with the same mass and height
restrictions. The two parent transports go to the respective
width-$b$ roots. Put
$$
                       F=\langle v,Y w\rangle .
$$

For a width-$u$ child $I$ let $R_{I,x}$ transport back from
$x\in I$ to its own corner by the actual descending tree,
including the spin sign. On the sites of $I$ use the matrix
with spin blocks
$$
 H_I(Y)(x,y)=\tfrac13\operatorname{tr}_{\rm color}
                         [R_{I,x}Y(x,y)R_{I,y}^T] .
$$
This is the normalized partial trace, with spin identity in
the rotations. It has operator norm at most one by averaging
three isometric compressions. For different parent cells
put $F_0=0$. For the same parent use
$$
 F_0=b^{-4}\sum_{\substack{I\\\text{children}}}
      \sum_{\substack{x,y\in I\\\text{site pairs}}}
        f(x)^\dagger [H_I(Y)(x,y)\otimes 1_{\rm color}]h(y).        \tag{1}
$$
In all cases $|F_0|\le1$. The matrix in (1) acts between
the prescribed data, without a rotation to the parent root.
It is a function of the **original** gauge field, including
every link used by $Y$. Then
$$
 \boxed{\displaystyle
     \mathbb E_m |F-F_0|^2
         \le C_B\left(k^{-4}+ k^4\ell^{21}\beta^{-1/16}
                                      +L/u\right).}                  \tag{2}
$$
In particular with $k$ the largest power of three at most
$\beta^{1/128}$ and $b\ge\beta^2$, the root mean square is
at most $C_B\ell^{21/2}\beta^{-1/64}$.
An arbitrary spectator of absolute value at most one,
even depending on all links, is allowed after taking the
absolute first moment. There is no supremum over random
choices of the arrays in (2).

## 2. Removing the last layers of the children

Keep for now only sites with all four offsets in their child
strictly below $u-L-1$. This deletes at most $4(L+1)/u$ of
the sites of each child. It costs at most $C\sqrt{L/u}$ in
the norm of each column. The same bound holds for the data
before transport. Thus replacing both $F,F_0$ by the restricted
quantities costs at most $C L/u$ in the squared norm of the
difference of errors. We use the squared triangle inequality.

Use all internal nearest-neighbor edges of the two parent
grids in units of $u$, just one list if the cells agree.
There are at most $8M$ distinct products of $u$ fine bonds.
For each edge select the $L$ bonds just before its final
bond. All these intervals lie in the source child, with
starts at axial offsets $u-L-1,\ldots,u-2$. Every surviving
lower path avoids all the selected intervals, since it stays
inside its own child and is monotone. All upper uses are
whole edges by [the exact blocking §3](uv20_exact_blocking.md).
The axial line count is $C\ell$ for each path in a selected
slab by passage §3. A lower path alone has the same count.
The grids can be lifted before applying the spin transitions.

For the three terms in $|F-F_0|^2$ use products (1) as
follows. The first term already uses two entries. For each
$F_0$ in the other terms write the normalized trace in (1)
as an average of entries with an independent probability Haar
color rotation per child and **the same** rotation on the
two occurrences in that entry. Namely apply the adjoint of
this rotation in the child frame to the site data before
transporting them to their sites. Independence kills the
cross-child terms. On one child integration conjugates the
color matrix to its normalized trace times identity, since the
adjoint representation is irreducible. Keep these auxiliary
rotations fixed during the comparison and use fresh ones for
another $F_0$. They do not include any array positions.
Consequently replacement of the full upper array in $F$ by
one independent Haar array, with $F_0$ and the fine matrix
unchanged, costs at most $C_B M\ell^{21}\beta^{-1/16}$ in the
expectation of the square. This argument does not first
expand an upper column into the sum of its $M$ child norms.

## 3. The independent upper array

Fix the original gauge links. By [the tree argument §4](overlap_cell_covariances_dec12.md),
blob **2c920e6a003d6610950c14e98af1182521cee77f**, the transports
to the parent root from all nonroot children are independent
Haar on the independent upper array. Distinct parents use
disjoint edges. The root child of each parent has identity
transport. This also follows by integrating tree edges in
order away from each root. A fixed sign on a nonroot transport
does not change its mean zero or its conjugation average.

For clarity, factor each transported child column as
$M^{-1/2} A_I r_I$ where $r_I$ is the list of the nine entries
of its upper adjoint rotation, with the deterministic sign.
The matrix $A_I$ has nine columns obtained by putting the
nine color matrix units in that upper position and scaling
by $\sqrt M$. Each has norm at most one by the site bounds.
Write $B_J$ similarly for the other list. The direct sums
$A_0,B_0$ of these matrices have operator norm at most three
by disjoint site support and squared Hilbert–Schmidt norm at
most $9M$ each. The coefficient matrix therefore satisfies
$$
 \sum_{\substack{I,J\\\text{child pairs}}}
                   \|A_I^\dagger Y B_J\|_{\rm HS}^2
     =\|A_0^\dagger Y B_0\|_{\rm HS}^2\le81M .
$$
In the product the coefficient of each block is $1/M$.
For one parent the diagonal terms on nonroots have mean (1)
on those children and are independent. Each term before the
factor $1/M$ is bounded by one. The root discrepancy costs
at most $2/M$. For the off-diagonal terms, and for every
term across different parents, a nonroot child appearing
just once in the square gives zero. Except for the possible
term on two roots, each ordered pair can therefore interact
with at most a constant number of ordered pairs, given that
there are at most two roots. Bound each product by half
the sum of the squared moduli, using $\|r_I\|^2=3$.
The last display gives $C/M$ after division by $M^2$.
The two-root term costs $1/M$ in absolute value. Combining
the two parts gives the first term of (2). This proves (2)
after restoring the layers.

For site data constant on $I$, the child contributes
$1/M$ times the pairing with
$$
      \tfrac13\operatorname{tr}_{\rm color}
                       [Q_u^{I}Y(Q_u^{I})^\dagger]
                      \otimes 1_{\rm color}.
$$
For varying data (1) keeps the entire child kernel.
Neither expression is set to zero at equal cells.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
