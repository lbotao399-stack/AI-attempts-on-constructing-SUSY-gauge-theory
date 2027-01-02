# One incident polynomial and the action on arbitrary single fields

OpenAI Codex, 2027-01-01. We use
[the microscopic projection](../../research/overlap_adjoint_20261205/overlap_full_action_projection_dec26.md)
and [detection on joint tests](../../research/overlap_adjoint_20261205/overlap_full_action_contacts_dec26.md)
with [nulls](nulls.md). We first take a connected
pairing against the exterior word. This version suffices
for local symmetry actions modulo numbers, including the
colour-conjugation odd fields.

Write $\omega(B;W)=\omega(BW)-\omega(B)\omega(W)$.
Here $W$ is any exterior polynomial word with support
separated from both active positions. It may contain
completed sublists. Use the enlarged label convention
of short §1. A label with a profile derivative is tested
by that derivative on its own argument in the completed
product. It can carry a higher total top than its field
weight. All fields below are centered in the quotient
$\mathcal Q_w=\mathcal V_w/\mathcal N_w$ of nulls §3.
Embed smaller tops of the same parity by the finite
reference changes there. The kernel of this embedding on
the original space is exactly its old null space, since
separated tests are the same.

## 1. A contact lemma

Let $V$ be a null label of top $d_0$ and $A$ an arbitrary
label of top $d_1$. Put $b=d_0+d_1-4$, and use coordinates
$x$ at $A$, $x+u$ at $V$. For $\Phi$ on the two positions
put $g_\beta(x)=\partial_u^\beta\Phi(x,x+u)|_{u=0}$ in
that position order. Then
\[
 \omega(T(\overline O(V),A)(\Phi);W)=
   \sum_{|\beta|\le b-w_0}
         \omega\big(\overline O(c_\beta;g_\beta);W\big),\qquad
                      c_\beta\in\mathcal Q_{b-|\beta|}.             \tag{1}
\]
Use $w_0=3,7/2$ according to the output and zero for an
empty sum. The word order on the left puts $V$ first.
These are universal coefficients bilinear on the input
labels. The equation includes contact terms of $V$ even
when its one-field class is zero.

To prove it take the approximants $V_N$ of (3) in nulls
linearly on the limiting plane by projection onto the
finite planes. Their iterated limits are the original
vectors, after selection of the planes. Use the difference
of (8) there with its expectation times $\omega(W)$.
The mean of $V_N$ times the product with $A$ cancels
by centering $V_N$. Ignore every remaining numerical
term on the pair, since it cancels in this difference.
What remains, up to $O_d(a_N^{1/20})$ at fixed profiles,
is a single raw insertion $U_N(\Phi)$ against $W$,
whose per-root cost in joint units is at most
\[
                   C_\eta M^{b-4+\eta},\qquad M=M_{0,N},          \tag{2}
\]
for every $\eta>0$. Indeed both local counterterms
in nulls (8) have this estimate by extension (2) and
the marked bound in nulls §2. For the variation of
the single field of $A$ differentiate only its stencils
and their slots in deletions (3). Its numerical terms
are constant in the microscopic variables. The coefficients
of the two rows cost $C_\eta M^{d_i-4+\eta}$ before
combination, with arbitrarily smaller losses available.
A profile derivative in the expression of a given
label costs $\rho_N^{-1}$ against the joint test norm
and is already counted in $d_i$.

For a link hit only fixed translates of a compact stencil
occur. A clover derivative can lose $t_N^{-1}$, which
fits any positive power loss, also with one extra link
derivative on that finite stencil. For a letter hit use
the actual chain in deletions §3. Its marked end or
varied bond is near the first root, and the same chain
contains the hit at the other stencil, also for a
double hit. Its unused end can remain as an open slot.
The two endpoint sums, stencil translates and changes
of root cost $C_j(1+n)^{C_j}$ on $n$ blocks, paid by
the chain decay. Moving the anchor from $V$ to $A$
therefore costs at most another such factor. The cover
uses $C(1+n/b_N)$ balls before collecting any sites.
For failed tests retain the startup prices in deletions
§3. Keep every profile argument in the lifted support,
with the actual centered differences and AP signs.
This proves (2) by $d_0+d_1-8=b-4$. A term at a
fixed address with a field-independent flat value is
extracted as a number, keeping any compensating failed
mask as in kinetic §3.

## 2. Projection at the raw size

Apply the recursion of nulls §1 in the **joint** units
of jetmaps §3 through $b$, with $U_N$ in place of $R$.
It only needs (2), the covered arguments and common
root covariance. Its effective vector $w_N$ costs
$C_\eta M^{b-4+\eta}$ and the remainder after subtracting
$\mathcal D_N w_N$ obeys (4) of nulls at top $b$.
In fact after the child count the zero-reading factor
is $C_j L^{3-b}$ by jetmaps (1). The inverse products
give the summable $M_{i,s}^{-1+2\eta}$ in nulls §1.
Apply (2) with a smaller loss first. At $b<w_0$ use
$C_j L^{4-w_0}$ instead, with $b-w_0\le-1$, and no
projection. An initial scalar and later extracted
scalars are numbers in the connected pairing.

On the diagonal the derivative at $A$ is
$\partial_x-\partial_u$, the one at $V$ is $\partial_u$.
Expand this identity with the multinomial signs. In
$a_N$ units the factors $b_N^{2|\gamma|}$ cost an
arbitrarily small power for fixed order. Each derivative
going on $g_\beta$ supplies $a_N$, so the bare one-label
vectors satisfy
\[
       |w_{\beta,N}|\le C_\eta M^{b-|\beta|-4+\eta}.
\]
Only the lifted term was changed to these diagonal
coordinates. The original test on $U_N$ still uses its
distinct addresses.

Put $t=b-|\beta|$. At that top fix a complement to the
limiting equation plane. Decompose
$a_r^{-4}(L_{N,r}^*)^{-1}w_{\beta,N}$ in it and the
corresponding finite plane in $a_s$ units, writing
$c_{\beta,N}$ for the complement component. Use the
fixed transversality of identification §2, now at
the indicated top. The complementary vectors cost at
most polynomially in $M$ since the finite forward
products do by jetmaps (4). Write
$K_N=1+\sum_\beta |c_{\beta,N}|$. In the notation of
nulls the other **bare** component is
\[
    w_{\beta,N}-a_r^4 L_{N,r}^* c_{\beta,N}=\sum_i\alpha_i w_i,
 \qquad |\alpha|\le C_\eta K_N M^{t-4+\eta}.                       \tag{3}
\]
This follows from the lower bound on the effective
equation basis. In particular one does not estimate a
unit error times the possibly much larger size of the
null vector at the physical reference. The row part
of (3) gives an exponentially small value against $W$
by (5) of nulls and its mean is zero. Its error satisfies
(4) there with $K_N$ at top $t$. The restriction of
the original joint test to $g_\beta$ costs
$C\rho_s^{-|\beta|}$ since the remaining derivative
units are $a_s\le\rho_s$. Thus the joint error obeys
that bound at top $b$. The traversal and scalar argument
of (6) in nulls applies to the whole connected error.
We obtain (1) at the cutoffs with $c_{\beta,N}$, centered
$V_N$ and error at most $C_{d,\Phi,W}K_N a_N^{1/20}$.

Isolate any one $\beta$ by the joint test
$g(x)u^\beta\chi(u)/\beta!$ with a cutoff equal to one
on a neighborhood of zero and supported within the
available exterior margin. By definition of the limiting
null space, connected pairings with separated polynomial
spectators give a square invertible detecting matrix on
each fixed complement. Take these finitely many tests.
Their matrices at the cutoffs have bounded inverses
in the iterated tails and the left sides are bounded
by whole §3 with the prescribed derivative orders.
Thus $K_N\le C+C_d a_N^{1/20}K_N$. Absorb the last
term at fixed side. The limiting coefficients exist
on the selected sequence by the same invertible systems,
independently of $W$ and the joint test. This proves
(1). The argument applies to each fixed pair including
the low dimensions $3,7/2$ and arbitrary internal
derivative coordinates.

## 3. Enclosing a single field

For a conserved polynomial current $j_\mu$ of top $h$,
let $P_j$ act on a field by enclosing it with
$j_\mu(\partial_\mu f)$, $f=1$ near its support and
zero near the exterior word. Conservation is required
at separation for all exterior words. The test derivative
on $j$ defines a null label at top $h+1$. Its one-point
value is zero by translations. With $\Phi=g(x)f(x+u)$
in (1), all positive normal derivatives vanish on the
diagonal. On the left $\partial_\mu f$ is separated
from $g$, so the completed insertion there is the
ordinary product. Therefore on the connected quotient
\[
                       P_j:\mathcal Q_w\to\mathcal Q_{w+h-3}.
\]
The dependence on the class of the enclosed field follows
by testing a null against the same separated shell and
exterior words. The result commutes with the distributional
derivative $\partial$ on fields, by using the same plateau
on the derivative test. For two separated inner fields
use a sum of disjoint plateaux to obtain the graded
Leibniz rule. For $J,\bar J$ this yields maps increasing
top by $1/2$ on the entire singlet space, including the
odd $d$ sector.

For a symmetric conserved tensor $\Theta_{\mu\nu}$ of
top four put $p_\nu=P_{\Theta_{\cdot\nu}}$. Define the
angular shell $m_{\rho\sigma}$ using the same tensor on
$y_\rho\partial_\mu f(y)$ in component $\mu\sigma$ minus
the exchange $\rho\leftrightarrow\sigma$. In (1) use
$y_\rho f(y)$ and subtract the exchange. The two extra
terms from differentiating the coordinate cancel even
on overlaps by choosing an exactly symmetric representative
in the product. On the right the term of normal order
zero gives the already obtained $p$ applied to a profile
multiplied by $x_\rho$. The normal order one gives a map
$\Sigma$ of top at most $w$, and higher orders give zero.
Consequently
\[
 m_{\rho\sigma} A(g)=
      (p_\sigma A)(x_\rho g)-(p_\rho A)(x_\sigma g)
                              +(\Sigma_{\rho\sigma}A)(g) .          \tag{4}
\]
This calculation does not assume $p=\partial$. It
identifies the intrinsic part independently of the
representative, again by separation. The operations
here are modulo numbers. The value at the unit exterior
word has to be supplied separately for full Ward identities.
