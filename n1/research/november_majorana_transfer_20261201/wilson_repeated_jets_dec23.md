# Local products of covariant gluino differences

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
D03 and the E14, E15 translation comparison. Input main
**fbb8e74b971acbcf3f4457bfbcd1b295072eddb4**, map 1.9.0.
Use [the November shift identity and signed mass interval](wilson_repeated_target_dec23.md)
and [the transported contact](wilson_repeated_translation_dec23.md)
at **49878d15459a9fd96f89e7a670ea62ab4885b5f7**.
Output in [November Majorana transfer](./).

## 1. The question and the fields

[Local products (1)](wilson_local_products_dec23.md) treats
undifferentiated fields. Applying one covariant difference to a
gluino has two effects. It costs a power of the spacing and
moves an equation partner off the common path. An invariant
vertex tensor can no longer remove the separate color transports.
Calculate the resulting distributions for arbitrary fixed
derivative orders. In particular test whether projecting each
equation independently gives the right joint answer.

Keep the physical weights, all spin and color entries, the
complete thermal signed integral with $Z_1$, the original
quadratic equation correction, all ordinary, equation, clover,
current and singlet spectators of local products, and the
time-last paths. Use a bounded measurable test on any fixed
finite list of the observed grid products. Restricting the
conclusion to these terminal tests permits the use of a second
moment in the vacuum. There is no restriction on the orders
of the smooth spacetime tests except the norm bound below.

At any fixed number of additional invariant vertices take a
finite tensor $T$ on $q$ ordered adjoint spinor slots, with
no curvature at such a vertex. In each slot use the original
thermal shift $T_\mu$ of the Wilson increment. A slot of
order $r$ has a fixed ordered product of $r$ factors
$T_\mu-1$ or $1-T_\mu^\dagger$ on $\lambda$ at the vertex.
The empty product is the original gluino. Include a factor
$a^{-r}$ per slot. Thus with $h$ the total order at this
vertex the site factor is
$$
                          a^{4-3q/2-h}.                            \tag{1}
$$
Keep all words at each vertex, including those involving
different directions in different orders. All statements
concern labelled products with the indicated derivative orders
and their linear tensor combinations. They make no reduction
modulo the continuum field equations. For the empty orders
use the earlier field family. Products with shifted slots can
use any fixed number of slots. Antisymmetry is imposed among
identical fields.

An oriented ordered path occurring in one row has offset $d$
from the vertex $x$ to the slot site $y=x+d$. Its matrix acts
from $y$ to $x$. Keep the coefficients from expanding the
ordered differences, including all signs. No factor $a^{-r}$
is put into this matrix. One can also use a row of order one
from [the displacement and bracket calculation](wilson_repeated_profiles_dec23.md)
with smooth profiles, under the specific additional rule there.
The following prescription and estimate apply in particular
with only the unmodified ordered difference words.

## 2. Local operations at the original positions

Let $Q$ be the total number of gluino slots including ordinary
rows and excluding equations, $k$ the equation count, $d'$ the
number of independent positions and $H$ the sum of all $h$.
Use the skew polynomial $P_L$ of
[the physical replacement (1)–(3)](wilson_current_products_polynomial_dec23.md)
with its two actual endpoint matrices on a chosen pair.
On $H$ in the notation of local products (3) use the letter
$G'$ instead, to avoid confusion with the total order.

**Field pairs.** Use the full subset formula (3) of local
products. Vertices are the original positions, even when the
two slot sites have different shifts. A loop sets the subset
operator to zero. On every nontrivial loop-free component use
the earlier rule with the following integer:
$$
             j=3e+2z+
               \sum_{i\ {\rm component\ vertices}}h_i-4(t-1).
                                                                    \tag{2}
$$
Here $t,e,z$ count vertices, edges with multiplicity and singlet
vertices, including the new ones. At $j<0$ keep identity. At
$j\ge0$ subtract the total Taylor polynomial through degree
$j$ in the displacements from the centroid, keeping the equation
arguments independent. Unused vertices have identity. Include
the order of **every** slot of a vertex in the component, also
one that an equation might meet. No edge touches an equation.
All differential factors and powers in (1) are counted once.

**Fully matched differentiated vertex.** This second operation
is on an assignment of distinct equations to **all** its slots.
Each mixed coefficient has its original equation-first sign
and matrix $+C^{-1}$, composed with the actual shifted row
at the slot, the delta fixing $y$, and the equation transport
$R_y$. In indices, the equation spin label $\alpha$ and
output spin label $\delta$ give
$(C^{-1})_{\alpha\eta}K_\delta{}^\eta(x,y)$ for the spin
part of a term of the matrix $K$ from $y$ to $x$.
Color matrices are read in the same order from the slot
to the vertex, so the matrix taking the external color into
the tensor is $K(x,y)R_y^T$ with the spin contraction understood.

At a slot with $r>0$ let $Y$ be the corresponding equation
argument and $X=ax$. At $Y=X+ad$ use
$$
  \Phi(\ldots,Y,\ldots)-
  \sum_{\substack{0\le l<r\\{\rm Taylor\ orders}}}
     \frac{a^l}{l!}
     \left.\frac{d^l}{du^l}
       \Phi(\ldots,X+u d,\ldots)\right|_{u=0}.                     \tag{3}
$$
Apply (3) independently on all positive orders holding $X$
fixed, and identify undifferentiated equation arguments with
$X$. This is the **independent-path prescription**. All
transports in it are the original ones, including on the
subtracted Taylor terms.

We also compare the following **common transport** at these
fully assigned vertices. If all slot sites and the anchor are
in one cell, replace each $R_y^T$ in the mixed contact by
$$
                       T(x,y)^T R_x^T,                              \tag{4}
$$
where $T(x,y)$ is the fixed coordinate-ordered shortest return
transport as in the derivative contact, with the spin sign.
The common outer frame cancels from $T$ by invariance after
this substitution. Equivalently use the short transports alone
in contracting the tensor with the equation colors, in their
common corner frame. No long path is needed in the added term.
Do this at vertices with $h>0$ only. At a crossing of cell
faces retain the independent prescription. All sample sites
of a compact test can avoid the temporal seam. Gauge covariance
at a crossing uses the unaltered external frames. The two rules
do not change a pure undifferentiated product.

Here is an explicit finite implementation. Start with the
original word, with the quadratic equation correction. Choose
any collection of differentiated vertices and disjoint complete
assignments there. For each chosen vertex insert the difference
between its prescribed full mixed operation and its original
full mixed operation. Thus each term of the difference uses
the **same** assignment. Bring the assigned pairs to the front
with their exterior sign and remove them. Use the original
equation correction on the remaining equation rows and the
field subset formula on the remaining gluinos. Include the empty
choices. Keep all original position labels for test operations.
Within a term the chosen vertices do not belong to field edges,
and the two kinds of operations commute. Internal pairs,
including those between different shifts at one vertex, are
the individual field subtractions.

For a complete equation assignment and a final residual pairing
$G$, summation over the field subsets gives the component
operator for $G$, since
$$
  \sum_{G'\subseteq G\ {\rm edge\ subsets}}
    \sum_{F\subseteq G'\ {\rm edge\ subsets}}
       (-1)^{|G'|-|F|}R_F=R_G .                                    \tag{5}
$$
On each fully assigned differentiated vertex the sum over
the two choices gives the prescribed mixed operation. Every
other vertex keeps its original mixed coefficients. The signs
in (5) are separate from the exterior sign: moving one whole
ordered pair past another is even. The exact equation
derivative and the quadratic correction give precisely the
remaining assignments, including where the vacuum vanishes.
The replacement used for (5) concerns only residual gluinos.

All new mixed operations are supported where the assigned
equation sites lie within a fixed number of steps of the
vertex. The only extra paths of (4) before outer cancellation
are in this same neighborhood. Field edges have range at
most $2L+2H$, with $L=\lceil\beta^{7/2}\rceil$. Their connected
unions have diameter at most $Q(2L+2H)$ in fine steps. The
formula factors on separated groups. To stage collisions use
the operator of partial operations on any allowed edge and
full-assignment list, keeping the original labels. Its nonidentity
terms lower the remaining odd degree by at least two. Its
inverse is the finite alternating sum through
$\lfloor(Q+k)/2\rfloor$ in its difference from identity.
Use the new operator times the old inverse on enlarging a list.
Adjacent inverses cancel on every nested chain. A change
contains a new edge or a new full assignment, since it is
the difference of operators times the old inverse. Internal
operations on disjoint unaffected groups cancel. This proves
order consistency without commuting jets on a shared argument.

## 3. Uniform reduction on the original physical measure

Use a joint smooth compact test with
$M=64(d'+Q+H+1)$ derivatives and use terminal sup norm.
The result below is uniform on the unit balls at fixed supports,
orders and tensors, throughout the signed interval. Constants
$C,D$ are independent of mass and cutoff. Every contribution
with an unmatched gluino after the subset sum is bounded by
$$
                         C a\beta^D .                              \tag{6}
$$
Every fully assigned differentiated vertex has an effective
$a^4$ weight with bounded test coefficients. Its leading rule
is (3) with the factor $a^{-r}$ included and replaced by
$$
                 \frac1{r!}
                   \left.\frac{d^r}{du^r}
                      \Phi(\ldots,X+ud,\ldots)\right|_{u=0}.        \tag{7}
$$
Take this derivative before any identifications. For $r=0$
it is evaluation. Use the finite tensor expectations calculated
in [the path calculation](wilson_repeated_frames_dec23.md).
The error of the resulting distribution is $o(1)$.

Indeed apply the undivided mixed identities first, and then
the signed polynomial estimate cited in §2. All site positions,
the negative powers in (1), and the finite sums of pair and
test operations cost at most a fixed polynomial in $N$.
Hence the replacement error is smaller than every fixed power
of $1/N$. At a nontrivial residual component after (5) let
$w$ count the actual curvature decorations. Position counting
along a spanning tree and the site weights, including the
assigned equations, give at most
$$
          C\beta^D a^{4(t-1)-3e-2w-\sum_{i\ {\rm vertices}}h_i}
                        = C\beta^D a^{-j+2(z-w)} .
$$
This includes ordinary pairs at $j=-1$. For $j\ge0$ the
remainder supplies $j+1$ powers up to a polynomial in $\beta$,
since every component diameter in physical units is at most
$Q a(2L+2H)$. Thus one power is saved in all cases. A loop
has vanished by (5). At any fully assigned differentiated
vertex the independent (3) supplies exactly $h$ powers
by successive Taylor remainders in separate variables.
The extra derivative for (7) gives an $O(a)$ error on each
fixed stencil. All color and path matrices at these positions
are bounded.

At each remaining fully assigned, undifferentiated vertex
remove the identical transports by the tensor invariance.
A decorated one leaves a transported clover with its own
$a^2/g$ weight. Sum these and the explicit clovers with the
joint test **first**, at fixed values of all other positions.
Their squared modulus has uniformly bounded expectation
by the clover limit with twice their number, as in
[the absolute-vacuum argument §4](wilson_repeated_translation_dec23.md).
For the absolute vacuum divided by $Z_1$ the difference
from the signed moment is negligible on these polynomially
bounded words. Thus Cauchy–Schwarz pays the bounded terminal
test and the remaining polynomial factors at fixed placements.
This justifies the count even when some clovers meet the
selected paths. The sum of the needed field remainder orders
is at most $3Q+3d'+H$, (3) and its leading expansion cost at
most $H+1$ more, and doubling the clover list needs at most
$16d'+32$ further derivatives by the cited rule. Identifying
arguments uses the chain rule. This proves (6) and (7).

The ordered difference words and the comparison of color
tensors are ultraviolet contact statements. No assertion
of a propagating derivative field, a critical mass or a
physical translation generator follows.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
