# Total derivatives of all local singlets before taking any limit

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
The algebraic argument below is independent
of the estimates in §§118–120 and 126–127.
It acts on the arguments of the marked
estimates. No equations of motion are
imposed.

* [Fields (1)–(5)](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Step §1](overlap_composite_step_dec25.md)
  **00e1f47fca40616f1b903db9a731aa1e24dd7e00**.
* [Scope §§2, 7 and 8](overlap_composite_scope_dec25.md)
  **9842289a3931dfeb4e4ad8aedaa5e4eaae945f34**.
* [Columns §§1–4](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Reflections §§1–3](overlap_gram_current_dec25.md)
  **7ecbab3ee4ef257b869ea60f1e3562b8c0e60005**.
* [Plane (3)](overlap_gram_plane_dec25.md)
  **c278ff8605df25b6f17d1f8dacf7f1de356e0ef6**.
* [Physical stencils §1](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.

## 1. The issue and the claim

For elementary spinor components $\alpha,\beta$
and the invariant color pairing of Physical
stencils §1 the ordinary total derivative is
$$
 \partial_\mu(\lambda_\alpha\cdot\lambda_\beta)
    =\lambda_\alpha\cdot\nabla_\mu\lambda_\beta
        -\lambda_\beta\cdot\nabla_\mu\lambda_\alpha .               \tag{1}
$$
The two terms containing the gauge
connection cancel by invariance of the
pairing. The minus sign on the second
term is the spinor interchange. The
stencils in Step §1 for (1) and the
bilinear in weight three are fitted by
different matrices. No identity between
those independent fits will be assumed.
We give a choice within the profile
prescription that respects **all** such
derivative relations simultaneously.

Let $V$ be the direct sum of $V_w$ of
Fields (2) over positive weights, the
space of gauge-invariant polynomial
expressions in the local germs at a
point. Here and below a jet means
the list of derivatives at the point
through a finite order. Fields Lemma 1
identifies this space with the invariant
polynomials in the radial data. In
particular all identities of germs,
including the Bianchi identity, have
already been imposed. There is no
quotient by total derivatives. Translation
of a local expression defines its four
commuting total derivatives $\partial_\mu$
on $V$, each raising weight by one.
Write $R=\mathbb C[p_1,p_2,p_3,p_4]$
for the polynomial ring acting by these
derivatives, $p_\mu$ acting by $\partial_\mu$.
This use of $p_\mu$ is algebraic, with
no Fourier factors. We claim that
there are finite-dimensional subspaces
$U_w\subset V_w$, stable under the signed
permutation and reflection rules of
Fields Lemma 2, such that
$$
  V_w=\bigoplus_{\substack{\alpha\in\mathbb N^4\\
                         \mathrm{derivative\ multi\text{-}indices}\\
                         w-|\alpha|>0}}
         \partial^\alpha U_{w-|\alpha|}.                            \tag{2}
$$
The maps on each summand are injective.
In particular the only ambiguity from
commuting ordinary derivatives is
their order, already incorporated in
the multi-index. This is freeness over
$R$ with homogeneous generators. The
identity has to be excluded since all
its derivatives vanish.

## 2. A calculation with four commuting derivatives

For an $R$-module $H$ use a four dimensional
space $E$ with basis $e_\mu$ indexed by
the derivative directions. The Koszul
complex for these four operators has
terms $H\otimes_{\mathbb C}\bigwedge^i E$
and differential
$$
 d(h\otimes e_{\mu_1}\wedge\cdots\wedge e_{\mu_i})
 =\sum_{\substack{1\le j\le i\\\mathrm{wedge\ positions}}}
   (-1)^{j-1}p_{\mu_j}h\otimes
      e_{\mu_1}\wedge\cdots\wedge\widehat e_{\mu_j}
                       \wedge\cdots\wedge e_{\mu_i},
$$
where the hat omits that factor. Opposite
orders of deleting two positions cancel
since the actions commute. Denote the
kernel modulo the preceding image at
degree $i$ by $H_i(H)$, so that $H_0(H)$
is the quotient by the sum of the four
derivative images. The groups vanish
for $i>4$. On $R$ the complex is the
tensor product over $\mathbb C$ of the
four two-term complexes of multiplication
by $p_\mu$ on $\mathbb C[p_\mu]$.
Each is the direct sum, as vector spaces,
of a contractible isomorphism onto the
positive powers and the constants in
degree zero. Tensoring such a contractible
factor with any complex is contractible
by its inverse on the image, with the
tensor product signs. Thus $H_i(R)=0$
for $i>0$, $H_0(R)=\mathbb C$. The same
vanishing holds for every direct sum
of copies of $R$.

For the tensor of two jet spaces over
$\mathbb C$ use the diagonal action
$p_\mu\otimes1+1\otimes p_\mu$, the
product rule. With this action
$R\otimes_{\mathbb C}H$ is free for every
$H$. Indeed map a monomial times $h$
to the result of applying that monomial
in the diagonal action to $1\otimes h$.
This is $R$-linear from the module
with action only on the first factor.
It is triangular with identity on
the top polynomial degree in the
first factor. Inversion terminates
for each polynomial by decreasing
degree. Thus adjoining an independent
jet factor to any free factor leaves
a free module.

**One curvature.** Let $B$ denote the
space of linear coordinates of a closed
two-form jet of one color before taking
invariants. Take its derivative coordinates
without Taylor factorials. Then
$$
 B=\frac{R\otimes\bigwedge^2 E}
              {d(R\otimes\bigwedge^3 E)}
       \simeq
   \ker\!\left(d:R\otimes E\longrightarrow R\right).               \tag{3}
$$
The numerator has one generator for
each independent antisymmetric component.
The denominator says exactly
$p_\rho B_{\mu\nu}+p_\mu B_{\nu\rho}
+p_\nu B_{\rho\mu}=0$ in generator
notation, with all its derivatives.
There are no other relations. At each
homogeneous degree the allowed two-forms
are the kernel of the exterior derivative
on the polynomial coefficients, so all
linear functionals zero on them are
rows of that derivative, by finite
dimensional duality. These are the
displayed relations in derivative
coordinates. The isomorphism in (3)
uses exactness in positive degrees
just proved. Assign weight one to
each $p_\mu$ and weight $i$ to the
basis wedges of degree $i$ in this
calculation.

Let $\mathfrak m$ be the ideal of
polynomials with zero constant term
and give $\mathbb C=R/\mathfrak m$
the trivial derivative action. Equation
(3) supplies the two short exact sequences
$$
 0\longrightarrow B\longrightarrow R\otimes E
      \longrightarrow\mathfrak m\longrightarrow0,\qquad
 0\longrightarrow\mathfrak m\longrightarrow R
      \longrightarrow\mathbb C\longrightarrow0 .
$$
Tensor them over $\mathbb C$ with $H$,
with the diagonal action, preserving
exactness. The two middle terms are
free. The long exact sequences of the
complexes therefore give, for $i>0$,
$$
   H_i(B\otimes H)
        \simeq H_{i+1}(\mathfrak m\otimes H)
        \simeq H_{i+2}(H).                                         \tag{4}
$$
For the connecting map lift a cycle
in the quotient to the middle complex
and take its differential in the
subcomplex. Vanishing of the two
adjacent positive homology groups of
the middle complex gives surjectivity
and injectivity respectively. Here the
last tensor with the trivial module
is just $H$ with its original action.
In particular
$$
  H_i(B\otimes B\otimes H)
       \simeq H_{i+4}(H)=0\qquad(i>0).                             \tag{5}
$$
This uses the four spacetime directions.
It would be incorrect to assume a free
module of a **single** curvature.

## 3. Returning to nonabelian invariants

Filter $V$ by the minimum number of
constituents in Fields (2), counting
each curvature and spinor once. The
piece of filtration degree at least
$q$ contains sums of monomials having
at least $q$ such arguments. This is
a decreasing filtration and at fixed
weight $w$ it ends above $2w/3$.
It starts at two because the adjoint
triplet has no invariant linear form.

The total derivative preserves this
filtration and on its associated graded
space acts by the ordinary derivative
of each linearized constituent, with
the product rule. Here is a justification
including the recentering of the gauge.
Evaluate the polynomial at a neighboring
point by translating the germ and then
putting it in radial gauge about the
new point by transport along the radial
segments there. At every fixed Taylor
order this transport is obtained by
the iterated integrals of the connection,
with constant term the identity. Each
positive term contains at least one
connection. To first order in all fields
the change of the translated connection
is a gradient, leaving its exterior
derivative unchanged. The translated
spinor is unchanged at this order since
the first transport correction multiplies
a spinor. Thus to first order the new
closed two-form and spinor jets are
exactly the translations of the old
ones. The radial potential is recovered
from this two-form by Fields (1). Higher
terms in the new linear coordinates
have at least two constituents. On
taking the coefficient linear in the
displacement this proves the asserted
product rule modulo the next filtration
degree. It also shows that the number
of spinors is preserved. The operation
raises weight by one by ordinary
Taylor degree, since a radial transport
inserts a connection and one length.
On invariants the two orders of moving
the origin agree by evaluation of the
same germ at the endpoint. Equivalently
any residual change of frame there
is a common color rotation. Thus one
has four commuting operators, even
though ordered covariant derivatives
on an individual slot need not commute.

In the associated graded piece every
ordered tensor with a spinor factor has
a free factor, the linear jet module
of an unconstrained spinor component.
It is a copy of $R$ shifted by $3/2$.
A pure curvature tensor has at least
two factors $B$ and satisfies (5). The
finite spin and color multiplicities
give direct sums. Symmetrizing the
curvatures and antisymmetrizing the
spinors are commuting projections on the
corresponding ordered tensors, commuting
also with total translation. Taking the
constant color invariants is a further
commuting projection by averaging over
$SU(2)$. These are direct summands as
$R$-modules, hence their positive
Koszul homology vanishes too. This
applies to the full graded piece
because the radial data are independent
and constant color rotations preserve
each constituent degree.

Assigning the wedge degree as above,
the total weight in the Koszul complex
is preserved by its differential.
Filter it by the constituent count
of its coefficients. In positive
homological degree take a homogeneous
cycle. Its lowest constituent part is
a cycle in the graded complex and is
the differential of a graded element.
Lift the latter at the same weight and
subtract its full differential. The
minimum count strictly increases. This
process terminates since the count is
bounded at that weight. It proves
$$
                    H_i(V)=0\qquad(i>0).                           \tag{6}
$$
The argument is algebraic on finite
jet polynomials. No completion or
convergence of a formal series in
the number of fields is used.

In $V_w$ choose $U_w$ complementary
to the sum of the images
$\partial_\mu V_{w-1}$. This sum
is invariant under signed coordinate
permutations, with the reflected
spin and conjugation of Reflections
§1 and Plane (3). Fix one choice by
using the orthogonal complement in
the tensor coordinates of Fields (2),
with the inner product averaged over
the finite signed spin group of Fields
Lemma 2. For antilinear elements use
the conjugate pullback form. One can
do this separately for each spinor
count and chirality content, pairing
the conjugate choices under reflection.
The direct sum of these subspaces
identifies with $H_0(V)$. Apply all
polynomials in total derivatives to
these representatives. This gives
a surjection from the free module
$R\otimes_{\mathbb C}\bigoplus_w U_w$
with the action on its first factor
to $V$, by induction on weight. Let
$K$ be the kernel. The map on zeroth
homology is an isomorphism by choice
of the complements. In the exact
sequence for this kernel use (6) at
$i=1$. It gives $K/\mathfrak m K=0$.
If $K$ were nonzero it would have an
element of least homogeneous weight,
which cannot be a sum of derivatives
of lower-weight elements of $K$.
This proves (2).

For example the dimensions of the
complements at the first five weights
are determined by Fields §1:
$$
 \begin{aligned}
  \dim U_3&=6,\qquad \dim U_{7/2}=24,\\
  \dim U_4&=85-4\cdot6=61,\\
  \dim U_{9/2}&=196-4\cdot24=100,\\
  \dim U_5&=460-4\cdot61-10\cdot6=156 .
 \end{aligned}                                                     \tag{7}
$$
Here $10$ is the number of commuting
second derivatives in four variables.
These are counts of polynomial labels
before field equations, not physical
state multiplicities.

## 4. A derivative-compatible prescription on products

Apply (2) in the physical jet coordinates
before conversion to reading units.
Write $v$ uniquely as the finite sum of
$\partial^\alpha u_\alpha$ with
$u_\alpha\in U_{w-|\alpha|}$. Take the
prescribed single fields and subtracted
products on the complement labels only.
For each occurrence of $v$ in any such
product, including its contacts, use
the linear extension of
$$
    (\partial^\alpha u_\alpha,f)
          \longmapsto (u_\alpha,(-1)^{|\alpha|}\partial^\alpha f).
                                                                        \tag{8}
$$
For a joint profile the derivative in
(8) is on that argument, before any
diagonal restriction. An identity
insertion just integrates its own
profile against the constant one,
and positive total derivatives of the
identity give zero. This also holds
for periodic tests. Signs on the
antiperiodic spin profiles are
unchanged by differentiation.

The polynomial (1) must therefore be
inserted as the weight-three pair
on $-\partial_\mu f$, in **every**
coefficient. In weight four the $24$
derivatives, $40$ independent remaining
spinor bilinears with one derivative
and $21$ curvature products exhaust
the $85$ labels. Only the representatives
in the complement are independently
fitted. Formula (8) follows the
profile-derivative option of Step §1.
It does not assert equality to a
second independent fit on the derivative
subspace. In particular the formal
columns on all of $V_w$ in Columns
(4) can still be used internally for
subtractions and inversion. They are
auxiliary linear maps, not additional
external normalized copies of a
descendant.

More generally let $w_I$ be the total
dimension of the labels in $I$ minus
$4(|I|-1)$. In a term of (8) let $m$
be the sum of the derivative orders
moved to profiles in $I$. The required
subtraction degree for the new list
is $w_I-m$. Thus a participating local
term of weight $w'$ takes at most
$(w_I-m)-w'+m=w_I-w'$ derivatives
of the original profiles, also for
$w'=0$. If no such weight is allowed,
no contact term is introduced. This
argument applies separately to each
part of each partition in an exponent.
It leaves the locality of all
counterterms, the subset identities
and the factorization for separated
supports intact. It does not discard
the derivatives of contact distributions.
For example the derivative in one
argument of a full diagonal distribution
differentiates the test in that argument
before evaluation on the diagonal,
exactly as in (8).

Let $p$ bound the number of nonidentity
labels and $\Delta$ their dimensions.
With $D=\max(5,4+\lceil p\max(\Delta-4,0)\rceil)$,
an estimate on the representative
lists in the product of $C^{D+1}$
profile norms gives one on the full
list in the product of
$C^{D+1+\lceil\Delta\rceil}$ norms.
A joint seminorm through order
$(D+5)p+2$ increases at most to
$(D+5+\lceil\Delta\rceil)p+2$.
Indeed every derivative moved in
(8) increases the required test order
by one at its position, and each
fixed-weight decomposition is a
bounded finite-dimensional change
of coordinates. These losses do not
depend on depth or period.

The operations commute with taking
subsets and with graded permutations.
They intertwine reflections since
each derivative direction and the
derivative of its reflected profile
acquire the same real orthogonal
action. The spin signs are those of
the same parity. Hence a positivity
statement on all the representative
words passes to (8) by finite linear
combination on each side of the
plane. This argument only transfers
bounds and identities available for
the representative words. It proves
no field equation or Ward identity
by itself.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
