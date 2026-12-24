# The generated regular terms after the common gauge integration

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16, C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [components (1)–(4)](overlap_occupied_components_dec24.md)
through **fa2b833611a37247a51379f6e3cc72d2ca247005**,
[mixed (1)–(5)](overlap_occupied_mixed_dec24.md) and
[November §§14–15, pp. 167–189](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
We use the rooted scalar convention in mixed §2 throughout
construction of the stationary history. Average the
transformed Gram expressions for the periodic coefficient
construction. For the physical calculation transform
the seam along with the field and pull back, inserting
the time sign on each resulting path as in stationary
§5. This gives the same full trace by the intertwiner
of stationary §2 between the two seam choices. It uses
no exchange of axes on one fixed thermal mesh.

## 1. Estimate

Set the wave and the incoming regular interaction to zero.
Allow all incoming exceptional coefficients as in components
(1). Take out the gauge and occupied reference scalars,
and retain at output the actual action with coupling
$\beta+u_{g,s}+u_{f,s}$, the prescribed loop row and
the reference $v_s$. Before the further normalization of
this integral the remaining regular family has norm at most
$$
       C_{L,h}\big\{g^2(1+b)^j+g^3(1+b+S_y)^j\big\}
                              =o(w(x)/L)                            \tag{1}
$$
for a fixed integer $j$. The exceptional hit remains
$C_L e^{-c_L S_y^2}$ allowing rate decrease. These are
the norms of components §1 including its complex range,
with the finite support reserves specified there.
In particular $g^2$ terms with external fermions use
no positive power of $S_y$ in (1). Indeed
$$
   w(x)/g^2=\sqrt{y/x}\,S_x,\qquad
   (1+b)^j/S_x\longrightarrow0,\qquad
   g(1+b+S_y)^j\longrightarrow0.
$$

The grade-three bound of components already has the
second size in (1). In its (4) separate all terms
without the occupied exponent. For the two purely
gauge orders use (14.4), Lemma 14.1 and the conversion
through (15.6), with signs reversed for the positive
logarithm. Here the curvature, metric, Haar and
block-noise rows are **exactly** those of the Wilson
history in stationary §1. The affine square, windows,
tree probabilities and the no-hole profiles have not
changed. There are no inherited vertices in these two
orders. The loop radius is bounded by screening §5.
The proof before (15.6) uses only these rows:
the output cubic and quartic prescription has the
input factor $\beta$, the loop is unscaled and the
base shift is $u_{g,s}$ of Theorem 9.1. Its finite
mesh error is exponentially small in the output side.
Retain the degree-zero terms of power $\beta^{-1}$
for now; their norm is at most
$C_L g^2(1+b)^j$ by the count following (14.3).
The remaining bound in (15.6) with incoming size zero
is at most $pg^3$, since
$g^{-j}e^{-c_L b}$ and
$g^{-j}e^{-c_L S_y^2/(1+b)^j}$ tend to zero for
every fixed $j$. The base shift is made on the actual
clipped rows as following (15.10). Its signed attachments
on the failed tests have hit at most $C_L(1+b)^j t'$,
and replacing $\beta$ by $\beta+u_{g,s}$ on the
classical correction paths adds at most $C_L(t')^3$
on their good indicators. The $u_{f,s}$ compensation
in the occupied exponent already includes all three
parts of the unit classical action.

For the complex parameter in this use of §§14–15,
the profile removal uses the absolute marginal of
components §2 on bounded covers, and the unprofiled
moments pair with $C/\beta$ in the physical
displacements. The coefficients after splitting
off the indicated powers of $\beta$ in (14.3)–(14.5)
are the same real tensors as on the positive axis.
The translation comparison, exterior lift, path
identities and (15.4)–(15.5) therefore apply to
each coefficient unchanged. The estimates of the
remainders and the mask changes use $|\beta|$
in the interval of comparability in components (1).
This uses no complexified gauge field measure.

## 2. Local moments with an occupied vertex

Write $W_1,W_2$ for the occupied terms of degrees one
and two in mixed (1), now on the short no-hole lists
of components §3. Use $R_3$ for the positive-action
classical cubic in the sum of (14.3), without its
coupling. The cut residual square is included with
the order assignment there. Before removal of the
outer profiles the additional part of components (4) is
$$
 \mathbb E(W_1+W_2)
       -\beta\operatorname{Cov}(W_1,R_3)
       +\tfrac12\operatorname{Cov}(W_1,W_1),                        \tag{2}
$$
with each sum over its actual singleton or overlapping
pair labels. A covariance uses the single joint law
for the product and the two marginal laws for the
product of means, including the tree tags. Formula
(2) has at most four exterior slots per term.

Remove only the profiles of these polynomials. On
their complements at least one argument has
$|Z_i|\ge c_L S_y$ by the slack in $r_{\rm out}$
and (10.20), also through derivatives by reducing
the constant. The number of arguments and root
positions per hit is polynomial in $1+b$ at fixed
$L$, after the absolutely summed kernel labels.
Moments of a fixed degree of $|Z|$ cost such a
polynomial by the marginal gap. Thus (12.4) and
the differentiated marginal bound give at most
$g^{-C}p e^{-c_L S_y^2/(1+b)^C}$ for the error.
Keep this error on its old support and indicator.

For an occupied singleton keep its root; for a
mixed or occupied pair use the first occupied root.
The coupling power $r$ after $j_0$ Gaussian pairs
is $q_0-j_0$ where the original coupling is
$\beta^{q_0}$. If $\nu$ is the number of field
arguments, at least $\nu-2j_0$ vanish at zero
coarse potential. In particular the list is
$$
\begin{array}{c|c|c|c}
 \text{term}&(q_0,\nu)&j_0&
       (r,\text{minimum degree})\\ \hline
 W_1&(0,1)&0&(0,1)\\
 W_2,\ W_1 W_1&(0,2)&0,1&(0,2),\ (-1,0)\\
 \beta W_1 R_3&(1,4)&0,1,2&(1,4),\ (0,2),\ (-1,0).
\end{array}
$$
The same accounting covers moments computed in
separate marginals. In every row $\nu-2q_0\ge1$.
The bound before cancellations on the old domain
is $C_{L,h}(1+b)^C |\beta|^r(t')^{\nu-2j_0}$,
including six derivatives, by (10.20) and the
axial path bounds. This is at most $pg$.

At each first root enlarge the indicators to a
single lifted rectangle of radius $C_L b$
containing all these terms, their tested supports
and the path changes below. In particular the
second root of an overlapping pair is within
$C_L b$. Choose the same rectangle shape at
every translate and large enough for all axis
images. This uses bounded cover at fixed $L$.
The old-indicator differences cost $pg$ in
the hit test by the previous bound. They
attach to flags by components §5. On this common
domain perform the change to one coarse axial
gauge based at the root, rotating the external
slots too. Retain its inverse transports to
put the final exterior coefficient at the actual
sites. Any signed slot paths in the rectangle
have the same lift between prescribed endpoints.
The rotations preserve the valuation, and
through the required orders differentiation of
the paths costs a fixed polynomial in $1+b$.
The same procedure for each product of means
uses the very same final frames as its joint
moment.

For each $r$ keep only degrees through $2+2r$
in the common coarse logarithms. A higher
Taylor remainder has bound
$$
 C_{L,h}(1+b)^C |\beta|^r
                  ((1+b)^C t')^{3+2r}\le pg^3.                     \tag{3}
$$
Each positive normalized derivative of a logarithm
costs $C_L(1+b)^C t'$. A remainder of degree
$k$ therefore keeps $k$ such powers after up
to six derivatives, by differentiating the
germ first and using Taylor to order $k-i$
when $i<k$ arguments are differentiated.
For the gauge mean, covariance, cut rows
and chart compositions this uses (11.8) and
§14, and for occupied terms it uses the finite
polynomial jets with the path bounds in components
§3. The inverse axial transports of the final
slots may stay exact. The $r=-1$ pieces through
degree zero already have bound
$C_{L,h}g^2(1+b)^C$, with these transports.
Keep them as regular terms on their own common
indicators. There is no operation turning an
exterior constant into a scalar.

## 3. Matching at one occupied root

It remains to compare $(r,n)=(0,1),(0,2),(1,4)$,
where $n$ is the common field degree. We need
the comparison **before** summing over the
first root. Put
$$
  \epsilon_b=C_L(1+b)^C e^{-c_L b}.
$$
The power can be increased and the rate decreased
a fixed number of times. Count the occupied root,
open endpoints and any gauge indices in the
coefficient norm of (14.10). With a fixed root
this is the absolute sum over the other positions
with a positive exponential in their tree span.
If instead one endpoint or one argument is fixed,
the spare length exponent also sums the root.
This follows for the occupied tensors by marking
at most two links in the connected kernel sums
of curved transfer and stationary (4). For the
gauge tensors use the ordinary coefficient estimate
of §14.2. Of its two norms we need only the
first for the following replacements.

At fixed tags perform these replacements in the
unprofiled conditional moments.

* For each occupied root restore the omitted
  lengths in $W_1,W_2$. The lengths exceed
  $c_L b$, so their cost is at most $\epsilon_b$.
  The copied fine-link change, tree rotations
  and axis lifts use the same paths as the
  intact analytic identity. In ordinary link
  jets the degree-one and degree-two parts
  together give the raw occupied jets to order
  two: this follows by applying the chain rule
  to that identity on an open flat neighborhood.
  In particular the degree-two change of frames
  acting on a first-order coefficient is included.
  The no-hole change of the auxiliary column is
  the identity there.
* Use §14.2 for the cubic sum and the cut versus
  ideal mean through degree two, and covariance
  at flat. The raw cubic sum differs from the
  cubic of $R_{\rm int}$ by at most $\epsilon_b$
  in (14.10); the residual square has no ideal
  cubic. A Gaussian marginal has the same
  entries as the full window covariance at the
  inspected positions. Embed argument tensors by zero on
  tree indices. Use the identity completion of
  inactive blocks for inverses and covariances
  as in that section. Those blocks drop out on
  contraction against the embedded arguments.
* In a conditional covariance subtract the
  product of means **at the fixed tags**.
  Every surviving Wick contraction joins the
  two vertices. Hence one can include all
  second roots before changing to the ideal
  tensors: for disjoint read supports the cut
  conditional covariance vanishes identically.
  In the ideal term a connecting covariance
  may have arbitrary length. The difference
  is a sum of connected contractions with at
  least one of the preceding discrepancies.
  For example the $(0,2)$ mixed term attaches
  the occupied derivative to one covariance,
  then the cubic derivative to its other end
  and two mean or external rows to the cubic.
  Sum these rows inward toward the occupied
  root. The exponential of the final span is
  paid by the product along this connected
  set. With bounded arity each discrepancy
  thus costs at most $\epsilon_b$ at the root.
  There is no unrestricted sum over the
  second root after a disconnected product.

These statements apply to the coefficients in
ordinary logarithms. One may first extend the
jets by zero outside the rectangle on the finite
torus. Every window jet supported in it then
uses exactly its original variables. On returning
to the common axial chart, root paths and the
coordinate changes on the rectangle cost only
polynomials in $1+b$ at these fixed orders.
Ideal conclusions below are identities in arbitrary
ordinary torus arguments. Thus the extension
does not require a bound for an axial path
across the whole torus.

There is one further covariance, of conditional
means over the common tree law. For the first
occupied coefficient at the stated root, the
conditional mean at order one is $W_1$ applied
to the cut first response. The first two
replacements just proved compare this sum
with $W_1(a_{\rm lin},B)$ within $\epsilon_b$,
uniformly in all tags and in the absolute
coefficient sum at the root. The ideal expression
is tag independent by stationary §2, also
with the thermal signs. The actual summands
read tags only within $C_L b$ of their own
root. Include zero covariances to sum the
whole first list against each second list.
At most $C_L(1+b)^4$ second roots can contribute
and each has polynomially bounded conditional
mean. Subtract the tag-independent first
expression inside the covariance. Mixed §3
now bounds this contribution by $\epsilon_b$
after a power increase. This argument covers
the product without Gaussian pairs at $(1,4)$.
At fixed tags that product cancels exactly.
There is no replacement of individual tag
covariances by their fully summed value on
distinct indicators.

Finally group by $n-2r$, the order of the formal
substitution (14.13). In (2) the first two
orders are precisely (3) of mixed, with the
negative mixed sign and the actual quadratic
term of the affine mean. The only change of
the covariance in a mean of $W_1$ multiplies
a linear centered Gaussian and contributes
zero. Formula (5) there and the rootwise
matching of mixed §2 kill the ideal
$(0,1),(0,2)$ terms up to
$C_L e^{-c_L n_s}$. The cross contraction
supplies the difference between the affine
and stationary quadratic displacements.
The required color tadpole vanishes at fixed
tags. Thus at each occupied root the three
remaining coefficient sums cost at most
$\epsilon_b+C_L e^{-c_L n_s}$. The side
and cover conditions pay for all powers of
$1+b$ from lifting, derivatives, moments
and hits. Even after multiplication by
$|\beta|$ the result is bounded by $pg^3$.

There are finitely many support changes above.
Every correction that detects a flag has hit
at most $pg$ before the final attachment sum.
Equations (2)–(3), the $r=-1$ bound and the
pure gauge comparison give (1) and the stated
flag estimate. This proves the generated
bound for the same integral as the inherited
terms.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
