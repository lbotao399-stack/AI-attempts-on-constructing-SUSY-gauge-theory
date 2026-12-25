# Selecting a region by the exact single-Majorana minors

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2 and D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Input [simultaneous moments (1)](overlap_charged_slabs_dec25.md)
at **1b467fb221357156bc38909e280f0c22ad337a97**.
Fix the physical period. Work under the original probability
$d\mathbb P_0=p_0\,d\mu/\mathcal Z$ on invertible fields.
Exact kernel sectors are treated separately as in
[measures §1](overlap_charged_measures_dec25.md).
For this calculation let $R$ be the Hermitian matrix
$$
               R=\mathrm i\,\frac{a^4\|C_{N,0}\|}{h^2}K ,
               \qquad K=D^{-1}-1 ,
$$
with the charged block norm throughout. The scalar
factor is exactly measures (1). For a plus coordinate
line $u$ and a minus coordinate line $v$, use
$$
              b(u,v)=\|R(u,v)\|_{\rm HS}^2/2 ,
$$
where $R(u,v)$ is the two-by-two block. Write
$r(u,v)$ for the distance of the underlying sites.
The value $b$ is the square of the quaternionic
modulus of the block of $-\mathrm iR$.

## 1. The cost of off-diagonal permutations

Let $S_1,\ldots,S_k$ be the separated regions
of simultaneous moments. A line belongs to a
region when its site does. Take $k\ge2$. At a
fixed field define
$$
 Z=\sum_{\substack{i\ne j\\\mathrm{ordered\ region\ pairs}}}
         \sum_{\substack{u\in S_i,\ v\in S_j\\
                         \mathrm{plus,\ minus\ lines}}} b(u,v).
$$
Thus $\mathbb E_0 Z\le C_{d,k,S}$ by measures
(2)–(3) on separated regions. For any sets
$E_j$ of ordered line pairs within $S_j$ write
$$
      X_j=\sum_{\substack{(u,v)\in E_j\\
                           \mathrm{line\ pairs}}} b(u,v).
$$
One may restrict the pair jointly, for example
by its distance. On a choice of one pair from
each $E_j$ form the $2k$ square complex matrix
with two-by-two blocks $(-\mathrm iR)(u_i,v_j)$.
Denote it by $B$. We claim
$$
 \boxed{\displaystyle
     \prod_{j=1}^k (X_j-c_k Z)_+
       \le 2
          \sum_{\substack{(u_j,v_j)\in E_j\ \forall j\\
                         \mathrm{line\ tuples}}}\det_{\mathbb C} B ,
                 \qquad c_k=2(2k)! .}                              \tag{1}
$$
Here the positive part is $\max(t,0)$.
The determinant on the right is nonnegative
by quaternionic pairing. Times $p_0$ it is
exactly the coefficient of the ordered complete
positive probes at the selected lines, before
the color sums. Indeed move all plus pairs before
all minus pairs, with no sign. The source-order
Pfaffian has only the off-diagonal contraction
block. For $2k$ rows per side its sign on the
determinant is $(-1)^{k(2k-1)}$, canceled by
the $k$ minus signs of the complete pairs.
The $C^{-1}$ on the columns acts separately
on each two-coordinate line with determinant
one. The $2k$ powers of the scalar multiplying
$K$ are precisely the $2k$ insertion factors.
This also follows directly from
[square §2](overlap_division_square_dec24.md).

For (1) suppose every $X_j>c_k Z$, the only
case to check. The part of the determinant
permuting coordinates only within diagonal
blocks sums to $\prod_j X_j$. Any other
coordinate permutation gives a degree-two
bipartite multigraph on the $k$ row lines
and $k$ column lines. Each component is an
even cycle, allowing two parallel edges.
Coloring successive edges alternately splits
it into two line permutations $\pi,\rho$,
at least one nonidentity. Each matrix entry
has modulus at most $\sqrt{b(u_i,v_j)}$.
Cauchy–Schwarz on the tuple sum bounds this
permutation's absolute cost by the geometric
mean of the two expressions
$$
      \sum_{\substack{(u_j,v_j)\in E_j\ \forall j\\
                         \mathrm{line\ tuples}}}
                     \prod_{i=1}^k b(u_i,v_{\pi(i)})
       \le \prod_{\substack{i:\pi(i)=i\\\mathrm{fixed\ lines}}} X_i
                  \prod_{\substack{i:\pi(i)\ne i\\
                                   \mathrm{moved\ lines}}} Z
$$
and its counterpart for $\rho$. Keep all
fixed-line restrictions and drop the joint
restrictions on moved lines. The remaining
sum factors because each row and column
occurs once. At least two lines move in a
nonidentity permutation. Thus the geometric
mean is at most $\prod_j X_j/c_k$, also when
$Z=0$. The fewer than $(2k)!$ such terms
cost at most half of the leading sum. This
proves (1), including arbitrary link-dependent
choices of the pair sets.

## 2. Removal in the order of decreasing distance

Fix $p>2$. Within **each** region list the
pairs in decreasing order of $r(u,v)^p$,
breaking ties in a prescribed order. Out of
the masses $b(u,v)$ remove a total $c_k Z$,
or everything if there is less, starting at
the first pair. At most one mass needs to be
split. Write $b'_j$ for the remaining masses
and put
$$
                  Y_j=\sum_{\substack{u,v\in S_j\\
                                \mathrm{plus,\ minus\ lines}}}
                               r(u,v)^p b'_j(u,v).
$$
For $E_j(t)=\{(u,v)\text{ in }S_j:r(u,v)^p>t\}$
the remaining mass on $E_j(t)$ equals
$(X_j(t)-c_k Z)_+$. Thus the layer integral of
this last expression from zero to $(d/2)^p$
is exactly $Y_j$. Integrate (1) over $k$
**independent** layer variables. The right
side becomes twice the sum of determinants
with weight $\prod_j r(u_j,v_j)^p$.
After vacuum integration it is bounded by
twice the left side of simultaneous moments
(1), since all omitted singular contributions
are nonnegative. Consequently
$$
                   \mathbb E_0\prod_{j=1}^k Y_j
                                 \le C_{d,k,S,p}.                    \tag{2}
$$

Select a region $S_*$ with smallest $Y_j$,
taking the first in case of ties. Use $Y=Y_*$
there. In its plus-to-minus block multiply
each pair by $\sqrt{b'_*/b}$ for $b>0$,
leaving zero blocks zero. Take adjoints on
the other block and leave all other entries
unaltered. Call the resulting Hermitian matrix
$R'$. Since $(\sqrt b-\sqrt{b'})^2\le b-b'$,
$$
 \boxed{\begin{aligned}
       \|R-R'\|_{\rm HS}^2&\le 4c_k Z,\qquad
                 \mathbb E_0 Y^k\le C_{d,k,S,p},\\
       \sum_{\substack{x,y\in S_*\\\mathrm{ordered\ sites}}}
                  r(x,y)^p\|R'(x,y)\|_{\rm HS}^2&=4Y .
 \end{aligned}}                                                     \tag{3}
$$
Here sites are in physical coordinates and all
spin and color components of each site block
are included. Each orientation contributes
twice the sum of quaternionic squared moduli.

This is an estimate with an auxiliary matrix
for use in functional calculus. $R'$ need
not be an inverse, a local action, or a
gauge-covariant prescription on individual
color lines. The actual probe and gauge
probability are unchanged. In particular
(3) uses no moment of $Z$ above the first.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
