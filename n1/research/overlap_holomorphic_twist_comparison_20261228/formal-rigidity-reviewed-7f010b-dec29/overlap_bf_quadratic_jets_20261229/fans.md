# Pure BF fans and products of quadratic operators

Here $d(h)=d_0+\sum_{n\ge1}h^n d_n$ uses [our component conventions](quadratic.md).
We use the graph formulas of [LLC v2](README.md) and work formally. The
explicit reduction to pure BF and the Taylor formulas below are also
specifications for the programs. The normalization for the LLC action
on these letters is $-g\,d(h)$ with $h=\hbar g/(32\pi^2)$. The marked
product uses the same $h$ without the outside $-g$.

## 1. The gauge-only fiber

Use (2.3), (2.5), (3.36), (3.59)–(3.62) and (8.1). In one auxiliary odd
coordinate set
$$
 C=c+\theta b,\qquad
 \delta_A(\theta)=\theta\partial^L_{c^A}-\partial_{b^A},\qquad
 \int d\theta\,\theta=1 .
$$
Indeed $\delta_A(\theta)C^B(\theta')=\delta_A^B(\theta-\theta')$,
$-\int d\theta\,\delta_v\delta_w$ is the sum of the two positive
$b,c$ edge contractions and
$-g\int d\theta\, f_{ABC}C^A C^B C^C/3!=-g f_{ABC} b^A c^B c^C/2$.
Thus the fiber contraction used in the derivations of (8.3), (6.31)
and (6.33) is available directly in the pure theory. Each vertex has
one odd integral, each edge one odd delta, and each superfield derivative
is even. The signs for moving the odd measures and evaluating delta
functions are unchanged from a block of three odd variables with unit
top integral. In a fan, equality of the parameters along the path
leaves one independent odd coordinate. In the two-vertex marked fan
there are two independent coordinates. The scalar kernels require no
field-content change. Replace the cubic coefficient $i$ of (2.6) by
$-g$ before expanding. This reasoning starts with the pure propagator
and vertex, so it introduces no internal matter loop.

For a fixed ordered list of $n+1$ active input colors, put
$$
 L^{DE}_{A_1\ldots A_{n+1}}=
 f_{A_1 D R_1}\Big(\prod_{j=2}^{n} f_{A_j R_{j-1}R_j}\Big)
 f_{A_{n+1} R_n E}.
$$
The zero-order convention is $f_{A_1DE}$. For $n\ge1$ the scalar
prefactor of (8.3) divided by $-g h^n$ after restoring $\hbar^n$ is
$1/2$, from path reversal. The endpoint product is
$cc+\theta(bc-cb)$ in the indicated color order. The $n+1$ derivatives
supply $(-1)^{n+1}$ and, after taking out this sign, a minus for a
single active ghost. Hence the coefficient in our $d_n$ is
$$
 \tfrac12(-1)^{n+1} L^{DE}
 \begin{cases}
 b^D c^E-c^D b^E & \text{all active inputs even},\\
 -c^D c^E & \text{one active ghost},\\
 0 & \text{otherwise}.
 \end{cases}                                                  \tag{1}
$$
Take the odd left-derivative sign for moving that ghost past earlier
odd letters. Output the two letters first and append untouched letters
in order. Sum all injections, including multiplicities for equal even
jets. For $n=0$ (1) is just the tree action. For $n=1$ the chain is
$-K$ of the pair table. The two path orders combine by the symmetry
of the triangle, recovering both signs. For any $n$, the endpoint
operator is the $n$th power of
$D_{1,1}D_{2,2}-D_{1,2}D_{2,1}$, where the first subscript is the
endpoint. This increases each holomorphic derivative count by $n$.
A nonzero $d_n$ changes length by $1-n$ and removes $n$ even letters
in net. These counts bound every coefficient tested in $d(h)^2$.

## 2. A positive recursion for arbitrary displaced spokes

For $n\ge1$ use $u_j=r_{2j-1}, v_j=r_{2j}$ in LLC (5.1), (5.5), (5.26).
All pairs run on the unit square except the last, which runs on the
unit two-simplex. The density is
$$
 v_n^{n-1}\prod_{i=1}^{n-1}u_i^{n-i}v_i(1-v_i)^{i-1}.
$$
Let $z_i$ be the shifts on the $n+1$ spokes and $Y_1=z_1$,
$Y_{i+1}=(1-v_i)Y_i+v_i z_{i+1}$ for $i<n$. The two endpoint positions
relative to the insertion are
$$
 X=\sum_{j=1}^n(1-u_j)\Big(\prod_{k<j}u_k\Big)Y_j+
        \Big(\prod_{k\le n}u_k\Big) z_{n+1},
 \qquad Z=v_nY_n+(1-v_n)z_{n+1}.
$$
An ordinary derivative at input $i$ can hit either endpoint. Allocate its
two-component order by the ordinary binomial formula, with total numbers
$a_i,b_i$ on $X,Z$ respectively. Their weight before the wedge derivatives
is the integral of $\prod_i X_i^{a_i}Z_i^{b_i}$ against the displayed
density, where $X_i,Z_i$ are the coefficients of $z_i$. This uses the
cancellation of the $-1/2$ in the shift exponential with the convention
for displaced differentiation, LLC (2.1),(2.13).

For $i\le n$ put $v_0=1$, $H_n=1-u_n$,
$H_i=1-u_i+u_i(1-v_i)H_{i+1}$. Directly from the shifts,
$$
 X_i=v_{i-1}\Big(\prod_{k<i}u_k\Big)H_i,\qquad
 Z_i=v_{i-1}v_n\prod_{k=i}^{n-1}(1-v_k).
$$
Also $X_{n+1}=\prod_{k\le n}u_k$ and $Z_{n+1}=1-v_n$.
Start with one coefficient at state $m=0$. For each $i<n$ expand
$H_i^{a_i+m}$ and let $k$ count the terms carrying $H_{i+1}$. Thus a
coefficient at $m$ contributes to state $k$ by the positive factor
$$
 \binom{a_i+m}k
 B\Big(n-i+\sum_{j>i}a_j+k,\ a_i+m-k\Big)
 B\Big(1+a_{i+1}+b_{i+1},\ i-1+\sum_{j\le i} b_j+k\Big)
$$
for $0\le k\le a_i+m$, with
$B(x,y)=x!y!/(x+y+1)!$. These are the two independent interval
integrals. At $i=n$ integrate against the [triangle moment](quadratic.md)
$$
 M\Big(a_n+m,\ a_{n+1},\ n-1+\sum_{j\le n}b_j,\ b_{n+1}\Big).
$$
This gives the coefficient without cancellations between expansions of
the displacement polynomials. At zero shift orders the result is
$1/[(n!)^3(n+1)]$, agreeing with (5.6).

## 3. Marked product on two quadratic slots

Write $A\star B=AB+hP_1(A,B)+h^2P_2(A,B)+\cdots$. For two color-invariant
quadratics the term of order $n$ has length $4-n$, the same ghost count
as the input and $n$ fewer $b$'s by (6.28)–(6.30). At three loops the
single adjoint output is forbidden by the lack of an invariant vector.
At four loops no field survives, so the positive-degree momentum kernel
vanishes, including all its shift derivatives. Indeed (6.28),(6.29) and
linear current reconstruction have degree $2n$ in surviving momenta
before input jet extraction, which can only increase that degree. Larger
orders have negative length. Thus through two loops is the **whole** marked
product here.

At first order choose one active letter from $A$, one from $B$, colors
$Y,Z$ and shifts $z,w$. With $(s,t)$ on the triangle, the new letter $X$
is at $s z+(1-s)w$, the remainder of $A$ at $t(w-z)$ and that of $B$ at
zero. Apply one wedge between the new letter and the remainder of $A$.
The coefficient is $-f_{XYZ}$. Indeed the $\theta$ coefficient of
$C^X\delta_Y A\,\delta_Z B$ gives a $b$ for two even inputs, $c$ for
exactly one active ghost and zero for two. Use the ordinary left derivative
on that ghost, counting all of $A$ before an active ghost of $B$.
This is (6.31) in the pure fiber. For input multi-indices $\alpha,\beta$
and allocations $i,j$ hitting the new letter, multiply the binomials by
$$
 (-1)^{|\alpha-i|}
 M(|j|,|i|,|\alpha-i|+|\beta-j|,0).
$$

At second order take both orders $a,b$ of the first pair and $c,d$ of the
second, with their graded permutation signs. Use the same letters in color
subscripts for their color labels and $z_a,\ldots,z_d$ for their shifts.
Write $s,u,t,v=r_1,r_2,r_3,r_4$ respectively. In each term apply **two**
wedges between the surviving positions $X,Y$. Use ordinary derivative
allocation as in §2. The following formulas expand LLC (6.33).

* **Marked fan.** The colors are $f_{xac}f_{ybd}$. The surviving letters
  come from the pairs $(a,c)$ and $(b,d)$ respectively with the same parity
  rule as for $P_1$. Include $(-1)^{|b||c|}$ for grouping them. Put
  $L=u(z_c-z_a)+v(z_d-z_b)$. The two shifts are
  $$
    X=s z_a+(1-s)z_c+sL,\qquad Y=t z_b+(1-t)z_d+tL .
  $$
  Integrate with $-st(1-u-v)/2$ on the $u,v$ simplex and two unit intervals.
  All of $A$ is used. The two wedge factors reduce to
  $(p\wedge t q)(q\wedge s p)=-st(p\wedge q)^2$.
* **Asymmetric term with two active letters in $A$.** The two derivatives
  of the remainder of $A$ give zero. This vanishes also for shifted inputs.
* **Asymmetric term with two active letters in $B$.** The color factor is
  $f_{xcr}f_{rad}$. The active triple $(a,c,d)$ yields $b^x$ if all are
  even, $c^x$ if one is odd and zero otherwise. The second surviving letter
  is the original $b$ in position two of the first ordered pair, including
  its own parity and derivative order. Move it past $c,d$ with sign
  $(-1)^{|b|(|c|+|d|)}$. Now
  $$
  X=[1-su-s(1-u)t]z_c+st z_a+su(1-t)z_d,\quad
  Y=z_b+v[(1-u)z_c-z_a+u z_d] .
  $$
  Integrate with $-suv$ on the $t,v$ simplex and two unit intervals.

For the signs, in the first term of (6.33) the two cubic factors change
$i^2$ to $(-g)^2$, and
$\int d\theta_1d\theta_2\,\theta_1\theta_2=-1$ cancels the relative sign.
In the last term the three functional derivatives contribute an additional
minus with the convention of §1. Moving a single active ghost into either
block gives the graded signs above. For monomial $s^au^bt^cv^d$ the two
integrals with the overall minus removed are
$$
 \frac{b!d!}{2(a+2)(c+2)(b+d+3)!},\qquad
 \frac{c!(d+1)!}{(a+2)(b+2)(c+d+3)!}.
$$

## 4. A complete product and two uniqueness statements

For $O=b^a b^a$ put
$$
 \Omega=f_{abc}b^a(D_1b^b)(D_2b^c),\qquad
 H=\sum_a\big[(D_1D_2b^a)^2-(D_1^2b^a)(D_2^2b^a)\big].
$$
Then in these loop units the **exact marked polynomial** is
$$
 \boxed{\, O\star O=O^2-4h\Omega+h^2H\,} .                       \tag{2}
$$
At first order the four choices give
$-2f_{abc}\epsilon^{ij}(D_i b^a)(D_j b^b)b^c=-4\Omega$ including
the simplex area. At second order each of the two surviving diagrams
has four choices and yields $2\delta$ from the color contraction.
The double wedge gives $-2H$ before those multiplicities. The two
integral coefficients are $-1/48,-1/24$, giving $H/3,2H/3$.
In particular omitting the asymmetric term changes the answer.

There is a second way to constrain the calculation, independent of
displacement integration. Assume the product has the stated length,
ghost count, derivative degrees, color invariance and dotted
$\mathrm{SL}_2$ covariance, and satisfies the LLC graded Leibniz law.
The symmetry here is purely that of the formal BF symbols.

* On any two derivatives of $O$, $P_1$ is forced by $d_0,d_1$ and the
  ordinary product. Indeed tree closure of the inputs gives
  $$
    d_0P_1(A,B)=d_1(A)B+A d_1(B)-d_1(AB).
  $$
  The difference of two answers would be a tree-closed invariant cubic
  with no ghosts, impossible by [the jet kernel](curvature_jets.md).
* On **all** tree-closed quadratic inputs, $P_2$ is forced once the
  first-order product is fixed there and $d_0,d_1,d_2$ are given.
  The order-two Leibniz law gives
  $$
    d_0 P_2(A,B)=P_1(d_1 A,B)+(-1)^{|A|}P_1(A,d_1 B)
                       -d_1P_1(A,B)-d_2(AB).
  $$
  Here $d_1$ preserves the tree-closed pair space and $d_2$ annihilates
  each pair. A difference is a map to tree-closed quadratics.
  Fix total input derivative count $N$ including derivatives in $c_i$.
  All input irreducibles have highest weight at most $N$ because each
  derivative carries one dotted fundamental index. The output count is
  $N+4$. By [the classification](quadratic.md), possible closed $bb$
  outputs have highest weight $N+4$, closed $bc$ outputs are in
  $\operatorname{Sym}^{N+3}\otimes\operatorname{Sym}^1$ with highest
  weights $N+4,N+2$, and closed $cc$ outputs have highest weight $N+2$.
  Thus no equivariant difference exists. Requiring the identities only
  in one dotted component would miss this restriction.

These are uniqueness results inside the stipulated graded scheme. They
do not imply that a general physical contact functional satisfies those
gradings, or determine its lower-derivative mixings.

## 5. Checks with independent failure cases

The [executable](check_bf.py) compares the shifted kernel with the
ordinary translation recurrence and separately compares active-subset fan
sums with the tree and pair algorithms. It constructs an invariant basis
at each jet multiset of weight at most five, using
$\operatorname{wt}(b_\alpha)=1+|\alpha|$ and
$\operatorname{wt}(c_\alpha)=|\alpha|$ for relative letters.
At each type of multiplicity $k$, the weight character is that of
$\operatorname{Sym}^k$ or $\bigwedge^k$ of weights $-1,0,1$ for the even
or odd spin-one representation. Convolving these characters gives the
invariant multiplicity as weight zero minus weight one. The program checks
that the actual sparse color contractions reach that rank, including all
exterior signs. Thus exhaustion of this finite input sector does not
depend on assuming independent trace words. Dimensions at weights zero
through five are $1,0,4,22,66,208$.

For each basis vector and three additional six-letter words it evaluates
every coefficient of $d(h)^2$, without truncating intermediate jets.
On the invariant $O^2$, $d_1^2$ alone has 72 nonzero monomials and
$d_0d_2$ cancels them. The coefficient of
$b^1(D_2b^1)(D_1c^2)(D_1D_2c^2)$ in $d_1^2(O^2)$ is $10/3$ in one-based
color indexing. Thus the two-letter square test alone could not certify
the higher action.

For 240 ordered pairs of the four generators with at most two additional
derivatives in total, the checker compares every possible coefficient in
the marked Leibniz equation
$$
 d(h)(A\star B)=d(h)A\star B+(-1)^{|A|}A\star d(h)B.
$$
On these inputs orders one through three are the only possible nontrivial
ones. It also checks both translation directions on both corrections and
tests the first-order identity on additional noninvariant absolute inputs.
The finite replay is distinct from the imported graph theorem.
