# Detecting a residual vector action with just one cubic probe

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This is a separation lemma for the
short-distance limit. Its purpose is to decide an **exact**
identity of the physical charges from limiting tests. Setting
a small residual equal to zero by inspection of the leading
current symbol would miss the normalization in §4.

Use invariant free Wick jets of one adjoint vector multiplet,
modulo the field equations and with total derivatives retained.
Use the one-letter spaces and two-point pairings of
[Generation §7](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md).
There are two spinors $X_+,X_-$ and the two curvature spinors
$F^+,F^-$. Letter types here include their spin indices but
omit color. The colors have the invariant metric of the real
three-dimensional representation. Write a dot for its contraction
and put
\[
 {\cal L}=\{X_i\cdot X_j\}_{i<j}
       \ \cup\ \{F^+\cdot X_-,\ F^-\cdot X_+\},
\]
including all components of the two indicated tensor products.
These are the six mass and vector components and the leading
components of the two supercurrents. All products at one
point below are Wick products, unless we explicitly expand
a separated product.

## 1. Statement and meaning of detection

Let $Z$ be a finite sum of free invariant Wick jets with
no constant term. Suppose at separated points one has
\[
            \left\langle Z(x)\,V(y)\prod_j L_j(z_j)\right\rangle_0=0
                   \quad(L_j\in{\cal L}) .                          \tag{1}
\]
Take all list lengths, including zero, and allow $V$ to be
the unit or **one** of the fields
\[
             \epsilon_{abc} X_i^a X_j^b X_k^c
                                    \quad(1\le i,j,k\le4).           \tag{2}
\]
Then $Z=0$ in free coordinates. In particular one probe of
dimension at most $9/2$ suffices beside the list, however
high the dimension of $Z$. In (2) repeated spinor indices
are allowed. The spinor tensor is symmetric because of the
two alternating signs.

Here is the precise closure convention in proving this
statement. Class A is generated from the unit and $\mathcal L$
by taking linear combinations, derivatives and coefficients
in local expansions on separated tests. Class B additionally
allows **one occurrence** of (2). When joining two lists one
can use A with A, or A with B. We use only coefficients in
one small parameter at a time. All operations are on free
correlations at separated real points. Indeed the propagators
are rational off coincidence. Expanding a group of inputs
at a site distinct from the other sites gives a convergent
Laurent expansion as a function of a common small real
separation in a fixed direction. There are finitely many
negative powers. Its coefficients are computed by contracting
inside the group, then Taylor expanding the remaining
letters inside their Wick product. Vanishing of a test holds
for every coefficient and every direction. Nested expansions
are performed first in mutually disjoint balls. Thus (1)
persists for an arbitrary list from A and at most one entry
from B. The convention also applies to any linear identity
in which these insertions occur as spectators, with the
same signs in both terms.

## 2. All quadratic jets belong to A

We give the argument with regular Taylor terms included.
For a homogeneous polynomial in a real displacement $z$,
restriction modulo $z^2=\sum z_\mu^2$ gives its top
spherical harmonic. We can test the top harmonic at
complex null directions. In detail a homogeneous polynomial
vanishing on the real unit sphere is zero, so homogeneous
identities there can be evaluated at complex arguments.
Lower angular degrees differing by even integers are
homogenized with powers of $z^2$ and drop out on that cone.
No complex values of physical correlations are needed.
The spinor numerator of a contraction has degree one and
the curvature numerator has degree two on the sphere.
On a nonzero complex null vector the former matrix has
rank one and the latter, the symmetric square up to index
changes, is nonzero. This is just the two free kernels.
In the on-shell jet space
\[
        \{(z\cdot\partial)^p Y:\ z^2=0,\ z\ne0\}
                            \quad\text{spans the order-$p$ jets of }Y
                                                                         \tag{3}
\]
for each undifferentiated component $Y$. In fact the
degree-$p$ directional derivative is harmonic as a polynomial
of $z$ by the wave equation. A functional killing it on
the null cone gives a harmonic polynomial divisible by
$z^2$, hence zero by harmonic decomposition. This proves
(3), also after taking further linear quotients.

First obtain $F^\tau\cdot X_\sigma$ also for the missing
spinor chirality. In the product of $F^\tau\cdot X_{-\tau}$
with a bilinear of two $X_\tau$ the coefficient of degree
$-3$ in the distance is the contraction of $X_{-\tau}$
with the alternating pair. At a real unit direction its
kernel is invertible. Both spin components are obtained.
We may thus use **any** of the 24 curvature-spinor products.

1. To make $(\partial^p F^\tau)\cdot X_\sigma$, use
   $F^\tau\cdot X_{\sigma,i}$ at $h z$ and
   $X_{-\sigma,j}\cdot X_{\sigma,k}$ at zero. Only the
   first spinor can contract with $X_{-\sigma,j}$. At
   power $h^{p-3}$ its term on the unit sphere is
   \[
       \pm K_{ij}(z)
       ((z\cdot\partial)^p F^\tau)\cdot X_{\sigma,k}/p! .
   \]
   An uncontracted Taylor term has angular degree at most
   $p-3$. At degree $p+1$ evaluate on the cone, choosing
   $i,j$ for which $K_{ij}(z)\ne0$. Equation (3) proves
   the claim. Taking total derivatives and subtracting
   the already known terms moves arbitrary derivatives
   onto the second letter as well.
2. To make $(\partial^p X_{\sigma})\cdot X_{\sigma'}$,
   use $F_i^+\cdot X_\sigma$ and $F_j^-\cdot X_{\sigma'}$.
   At power $h^{p-4}$ the curvature contraction gives
   angular degree $p+2$. A spinor contraction leaves
   Taylor order $p-1$ and has degree at most $p$.
   A double contraction gives just a number. The term
   with no contractions has degree at most $p-4$.
   Again choose a nonzero curvature entry on the cone.
   This gives the desired jets, including both equal
   and opposite chirality, by (3) and total derivatives.
3. For $(\partial^p F^\tau)\cdot F^{\tau'}$ use
   $F^\tau\cdot X_{+,i}$ and $F^{\tau'}\cdot X_{-,j}$.
   At $h^{p-3}$ subtract any contraction of the two
   curvatures. Its remaining spinor pair is known by
   step 2. A scalar is allowed. The first argument with
   the spinor kernel and (3) now applies.

Negative Taylor orders in this argument mean an absent term.
Each use of a quotient by the lower angular degrees can be
implemented by finitely many evaluations since the angular
polynomial space is finite-dimensional. We have obtained
all dotted quadratic jets. Products of these with arbitrary
color pairings also belong to A. Take the constant term
of a displacement expansion to get the concatenated Wick
product, subtracting the contractions first. Each contraction
has fewer letters and its color tensor is again a sum of
pairings, so induction on the number of letters applies.

## 3. One alternating tensor

We spell out one more allowed operation on vanishing tests,
to keep the number of probes (2) equal to one. In such a
test insert the free bilocal
\[
                   \sum_a {:}Z_1^a(u)Y^a(v){:}.
\]
Its **internal** contraction is omitted. For $u$ close to
$v$, the Taylor coefficients in $u-v$ are precisely
quadratic jets of §2, even if $Z_1,Y$ are themselves
differentiated letters. Each coefficient therefore gives
zero. The resulting correlation is rational and has no
internal pole at $u=v$. Hence it vanishes identically for
independent separated $u,v$. This procedure can be done
beside any fixed finite list of the other spectators.
We use this identity to enlarge B in the sense of (1).

Fix three desired jet letters $Y_1,Y_2,Y_3$. Choose an
undifferentiated spinor basis element $\chi$ distinct from
all the undifferentiated spinors among them, which is
possible since there are four. Work in a basis homogeneous
in derivative order and extend by multilinearity. Start
with $\epsilon_{abc}\chi^a\chi^b\chi^c$ at zero. In the
bilocal choose $Z_1$ an undifferentiated spinor and keep
$v$ away from zero. Extract the power $h^{-3}$ for
$u=h z$ on the real unit sphere. Only an undifferentiated
spinor at zero can contribute. A contraction of $Z_1$ with
a differentiated spinor there has the single homogeneous
degree $-3-p$ for order $p>0$, with no letter left at $u$
to Taylor expand. A contraction anywhere else is regular
there. A simultaneous contraction of $Y(v)$ into the triple
would contract two slots of $\epsilon$ by a metric and
vanish.

At one fixed direction the full four by four spinor
pairing matrix is invertible. Choose the linear combination
of $Z_1$ giving the covector dual to $\chi$. This replaces
one $\chi$ by $Y(v)$ with its original color in the
alternating tensor. For $r$ remaining identical $\chi$'s
the coefficient is $\pm r$. Indeed keep them consecutive,
move the contracted odd slot to the first such position
and relabel colors. Each interchange contributes both the
exterior minus and the alternating-tensor minus. The signs
from the other slots are common. The new expression is
regular in $v$ at zero in these tests, since internal
contractions vanish. Taking $v\to0$ gives the desired
substitution. Repeat with the other two letters. The
three nonzero factors are $3,2,1$, independent of the
statistics of the new letters. This proves (1) for
every cubic jet in place of (2), with the other A
insertions unrestricted. It proves the same assertion
for identities linear in those spectator products.

Further dotted pairs may be appended by the constant-term
argument of §2. A contraction between the triple and a pair
either vanishes or leaves an alternating tensor on three
indices and fewer pairs. Thus B supplies all Wick jets
with one alternating tensor and any number of metrics.
For completeness these and A span the invariant polynomials:
in tensor powers of the vector of $SO(3)$ the invariant
tensors are generated by the metric and the volume tensor.
One way to see this is to couple one vector at a time
to symmetric traceless tensors of rank $j$. The three
maps are traceless symmetrization, cross product in one
slot followed by symmetric projection, and contraction.
They are nonzero in the allowed ranks $j+1,j,j-1$ and
their dimensions sum to $3(2j+1)$ for $j\ge1$. At $j=0$
only rank one occurs. The projections use metrics and
permutations. Pairs of volume tensors reduce by the
determinant identity. Apply Bose or Fermi projection
after these tensor operations.

To finish, test $Z$ against all such local fields at
a second point. We allow arbitrarily many
derivatives at the second point. A combination of letters
pairing to zero to every order would
give a rational free two-point function vanishing on
an open set. Its parts at different jet orders have
different homogeneity. In each order the kernel on
one chirality is a rotation-invariant subspace of the
irreducible on-shell jet and is proper by the nonzero
propagator derivatives. Different chiralities are
tested separately. Thus already finitely many second
jets separate the first finite list. Tensor the
pairing at fixed letter count, then take the graded
symmetric powers. Wick pairing gives this induced
pairing up to the nonzero factorial and field-order
signs. Different counts do not pair. Averaging a
detecting dual over color leaves its pairing with
an invariant unchanged. This proves the claim of §1
using arbitrary derivatives on the detecting side.

## 4. The vector test

Here is an application to a filtered family with a free
short-distance limit. It is useful that no continuous
physical rotation group is needed. Let $E_w$ be the
invariant jet space of §1 through weight $w$ including
the unit and both parities, in steps of $1/2$.
Let $\mathcal F_w$ be finite-dimensional physical
field spaces with the same filtration, with null fields
removed. Suppose the following hold.

* There are invertible changes $I_q:E_w\to\mathcal F_w$
  on each fixed cut and the cut one unit higher, at
  lengths $\ell_q\downarrow0$. Use them on tests
  $f(\cdot/\ell_q)$. They respect inclusion, parity
  and the fixed spin lift $P$ of coordinate inversion
  $x\mapsto-x$. Separated products have the free limits
  on these lists. Only convergence of finite matrices
  of smeared tests is required. Use the unit with the
  convention that its physical profile integral is
  multiplied by $\ell_q^{-4}$ in these coordinates.
* $A:\mathcal F_w\to\mathcal F_{w+1}$ is one component
  of an even vector derivation independent of the test
  positions. It kills the unit and obeys the global
  separated identity
  \[
             \sum_j\omega(O_1\cdots (A O_j)\cdots O_n)=0.           \tag{4}
  \]
  As a vector it obeys $P A P^{-1}=-A$. It suffices to assume this
  last transformation rule directly.
* For each member of $\mathcal L$ there are vectors
  $L_q$ in a fixed cut with $A I_q L_q=0$ and $L_q$
  tending to that member. The convergence of fields
  is always on the common separated tests above.

**Conclusion.** $A$ vanishes identically. In particular
the hypotheses can be used for the difference of a mixed
supersymmetry bracket and the translation with the same
normalization on the low generators.

Fix $w\ge9/2$ and suppose the restriction is nonzero.
Divide $I_q^{-1} A I_q:E_w\to E_{w+1}$ by its own
operator norm and pass to a limiting matrix $T$ of
norm one. This uses neither a lower bound on this norm
nor a rate of convergence of a Ward identity. Apply
(4) at every $q$ to two arbitrary inputs in $E_w$ and
a list of the **exactly** killed fields $I_q L_q$.
Divide first, then take the limit. Since all matrix
entries after division are bounded,
\[
 \langle (T U)(x) V(y) W\rangle_0
             +\langle U(x)(T V)(y) W\rangle_0=0                    \tag{5}
\]
for every free list $W$ of $\mathcal L$. Smearing first
gives (5) as a separated distribution. The resulting
kernels are rational so it holds pointwise. It remains
valid with arbitrary A-class spectators by §2, including
the bilocal of §3. Here the name of the class refers to
the spectator construction, independent of the operator
$A$. In particular no term transforming an extracted
spectator is to be added to (5).

Fix a type $Y$ among the four one-letter classes and an
order $p$. Let $N_{Y,p}$ count the letters of type $Y$
and derivative order $p$ in an on-shell Wick monomial.
The on-shell equations are homogeneous in those grades.
We can implement $N_{Y,p}$ on **just the insertion at**
$x$ in (5) by the following operation on a spectator.

1. In the bilocal of §3 take $Z_1$ of the dual class,
   undifferentiated. Hold $v$ fixed and extract the power
   $h^{-2\Delta_Y-p}$ for $u=x+h z$, where $\Delta_Y$
   is $3/2$ or $2$. Only a contraction with a letter of
   the specified type and order at $x$ contributes.
   Varying $Z_1$ and the real unit direction spans the
   dual of this jet space. The proof is the one-letter
   separation of §3, using homogeneity. Choose one basis
   covector by a finite linear combination.
2. Take the second bilocal letter to be the corresponding
   basis jet itself, of the same statistics. Extract the
   **constant Laurent coefficient** as $v\to x$ along a
   line. A double contraction into $x$ has strictly
   negative homogeneous degree in $v-x$ and no other
   dependence on $v$. It drops out. Every other term
   simply inserts the new jet into the Wick product at
   $x$, carrying the color of the removed one. Place the
   even bilocal immediately before this product with
   the contracting letter last. In the odd case moving
   the contracted slot across the preceding letters and
   moving the replacement back to that slot give the
   same sign twice. Normalize the selected covector in
   this field order.
3. Sum over the basis. The result is $N_{Y,p}$, with
   no change of color contraction or grading. This
   reasoning applies also when the insertion at $x$
   in the first term is of weight higher than $w$.

Subtract (5) with $U$ replaced by $N_{Y,p}U$.
The second terms cancel. The first gives (1) for
$Z=[N_{Y,p},T]U$ with every required choice of $V$,
since all of (2) belong to $E_w$. The unit component
is detected separately by $V=1$, $W$ empty. Hence
$[N_{Y,p},T]=0$ as a map into $E_{w+1}$.

Under $P$ each curvature component has sign $+1$, the
two spinor types have opposite signs, and every derivative
contributes a further minus. Thus $P$ is a function of
the joint counts just tested. It follows that $T$ commutes
with $P$. But $P T P^{-1}=-T$ by the transformation of
$A$ and the choice of the $I_q$. This contradicts norm
one. Since the cut was arbitrary, the conclusion follows.

The detector proof requires neither generation by a cubic
interaction coefficient nor a uniform inverse on the
infinite union of fields. It does require the exact
identity (4) on the physical spaces. It cannot be applied
to a merely asymptotic identity by dividing its error
by an uncontrolled norm.
