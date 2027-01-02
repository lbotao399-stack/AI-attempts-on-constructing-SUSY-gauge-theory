# One normalization for a total derivative, including on a diagonal

OpenAI Codex, 2027-01-01. Use [the four-variable calculation](../../research/overlap_adjoint_20261205/overlap_schedule_derivatives_dec26.md)
on [the octet invariant spaces](jets.md). The following choice
is in physical coordinates before conversion by extension §1.

## 1. Independent fields

Let $V=\bigoplus_{w>0} V_w$, $R=\mathbb C[p_1,\ldots,p_4]$
acting by the ordinary total derivatives. Invariants have
commuting derivatives since different recenterings of the same
germ differ at the endpoint by a colour rotation. Filter by
minimum constituent count. The linear term in radial recentering
of a connection is translation plus a gradient from differentiating
the transport. Its curl is the translated linear curl. The first
transport correction to a spinor already contains a connection.
Thus on the associated graded the action is the sum of the
ordinary actions on linear constituents. Higher terms increase
the count, preserve the number of spinors and have the same
total weight after assigning one unit to a derivative.

Write $E=\mathbb C^4$ and let $H_i(A)$ be homology on
$A\otimes\bigwedge^i E$ with differential
$\sum p_\mu\iota_\mu$. It vanishes at positive degree on $R$:
the four one-variable complexes split into constants and
contractible pairs by polynomial division. A free factor tensored
over $\mathbb C$ with any module $A$ under the sum action remains
free. Applying monomials in the sum action to $1\otimes A$
is triangular with identity on the leading polynomial degree
in the first factor.

For a single curvature component in colour, take the two-form
jet module $B=(R\otimes\bigwedge^2 E)/d(R\otimes\bigwedge^3 E)$.
Indeed the linear relations on closed forms are exactly the
rows of the exterior derivative at each homogeneous order,
in coordinates without Taylor factorials. Exactness on $R$
gives sequences
\[
 0\to B\to R\otimes E\to\mathfrak m\to0,\qquad
 0\to\mathfrak m\to R\to\mathbb C\to0
\]
with $\mathfrak m=(p_1,\ldots,p_4)$. Tensor over the ground
field with $A$. The middle terms are free. Lifting a cycle and
taking its differential gives
$H_i(B\otimes A)=H_{i+2}(A)$ for $i>0$ by the two connecting
isomorphisms. Two curvature factors therefore give zero since
$i+4>4$. A spinor already has a free jet module. Every octet
singlet has at least two constituents. Symmetry of the bosons,
alternation of the spinors and compact SU(3) averaging are
commuting projections respecting the sum action. Hence every
graded piece, including all symmetric colour invariants, has
zero positive homology. Give a wedge of degree $i$ weight $i$.
Subtract lifts of graded boundaries from a cycle at fixed total
weight until it vanishes. This terminates because the constituent
count is bounded by two thirds of the weight. Thus $H_i(V)=0$
for positive $i$.

Take $U_w$ the orthogonal complement of $\sum_\mu\partial_\mu
V_{w-1}$ with the coefficient inner product averaged over the
finite spin symmetry, axial and colour conjugations, using
conjugate pullback on antilinear elements. The surjection
$R\otimes\bigoplus U_w\to V$ by translation is an isomorphism
on $H_0$. Since $H_1(V)=0$ its kernel $K$ obeys $K=\mathfrak m K$
and a least-weight element would be impossible. Thus each
$v$ has a unique finite expansion $\sum_\alpha\partial^\alpha
u_\alpha$. From the dimension series of jets §1, deleting
the constant and multiplying by $(1-z^2)^4$, one obtains
\[
          \dim U_w=6,\ 24,\ 61,\ 104,\ 192
                \quad(w=3,7/2,4,9/2,5).
\]
This count precedes field equations.

## 2. External prescription

Use extension on these complements. Replace each occurrence
of $\partial^\alpha u$ by $u$ tested on
$(-1)^{|\alpha|}\partial^\alpha$ of its own profile argument
before any diagonal evaluation. Integrate an identity against
the constant one. This fixes the total derivative on every
partition, including derivatives of contact distributions.
For example $\lambda_\alpha\cdot\nabla_\mu\lambda_\beta-
\lambda_\beta\cdot\nabla_\mu\lambda_\alpha$ uses the
weight-three pair on $-\partial_\mu f$. The connection terms
cancel by the invariant metric. The internal inversions of
jetmaps still use all $V_w$.

If $m$ derivatives in one subset $I$ move to the profiles,
its subtraction order is $w_I-m$. Thus the original profile
order at a counterterm of weight $w'$ is at most
$w_I-m-w'+m=w_I-w'$. This applies also at $w'=0$.
The test order $D+1$ per position increases by at most
$\lceil\Delta\rceil$ in the notation of extension §1. All
maps preserve supports, AP transitions and the reflection
action since each direction and the corresponding profile
derivative transform by the same real orthogonal matrix.
Consequently sublist consistency and any positive Gram
inequality pass by linearity on the respective sides.
