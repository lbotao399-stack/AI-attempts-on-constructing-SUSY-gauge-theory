# A two-order criterion for the physical square

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This is a **conditional** implication
for the two remaining arrows. The scale and rank inputs are
[Long window](long-window.md), [Two scales](two-scales.md) and
[First physical lift](first-physical-lift.md). The extra hypothesis
concerns finite orders of operations on letters. It is stronger
than the norm comparison proved there. There is no hypothesis
identifying a physical coefficient with a graph integral.

## 1. Hypothesis and conclusion

Set $g=(\log M)^{-1/2}$. Write $O_*(g^a)$ for an upper
bound $g^{a-o(1)}$ on every fixed block, and use $b$ for
the number of even jets. The **loss** is total input $b$
minus output $b$, also on products. Use the physical
diagonal $D=T_{j,\rm gr}/s_j$ in the reduced coordinates
of Long window, with fixed letter conversions to the units
of [the supplied charge](quantum-q.md). Write $\delta=q_0$.
Define $h$ by the $J_i$ entry of $D$ divided by that of
$q_1$, using the same $p_i S$ convention. The latter
entry is nonzero by [Physical Lemma 6](../overlap_quantum_supercharge_rigidity_20261229/physical.md).
Then
\[
     |h|=g^{1+o(1)},\quad D^2=0,\quad D-\delta=O_*(g).              \tag{1}
\]
All these statements survive compatible near-identity
changes on the reduced grades of size $O_*(g)$ preserving
spin and ghost number. At the two $J_i$ positions there
is only the indicated copy on each side of the arrow.

For the hypothesis allow a separated product $P$ of ghost
change zero with all output grades retained. Use the two
holomorphic positions $(1,0),0$ for Taylor translation of
unselected letters. Let $P^0$ be the product of these
translations. The following tests suffice.

1. $P-P^0=O_*(g)$ and $D P-P D_\otimes=O_*(g^3)$.
   At the projection to $N=12$, on bounded scalar cycles
   at $(6,2)$, scalar projection of $P$ agrees with the
   physical graded product modulo an actual boundary
   and $O_*(g^3)$. The last agreement is only needed
   on these inputs. In particular it does not say that
   the physical chain product equals a separated product
   on all open words.
2. In loss one, $D$ has order at most two and $P$ has
   finite order before translation, up to $O_*(g^2)$.
   In losses at least two **both** operations are
   $O_*(g^2)$ and have finite order up to $O_*(g^3)$.
   Here order has exactly the meanings of
   [Relative §1](../overlap_quantum_supercharge_rigidity_20261229/relative.md)
   and [Separated §1](separated.md). Use simultaneous
   invariant kernels, with the indicated shifts and
   with opposite-spin equivariance for the charge.
   Order bounds are independent of the input words,
   and uniform over losses at least two. Coefficients of
   the approximating kernels obey the same $O_*$ bounds
   as the indicated pieces. No restriction on order is
   made on the remainders.

These tests may hold on just one cofinal sequence. All
claims in (1) and the tests are entrywise on an exhaustion.
One may equivalently work with fixed finite linear combinations
of product prescriptions with the same leading displacement
and weights adding to one. For different displacements the
separated argument must be made before averaging.

**Conclusion.** There are bounded cycles at $(6,2)$ and
a bounded physical boundary annihilator at $(12,4)$ for
which the physical square in these moving units has value
\[
                       h^2(3/4+o(1)).                              \tag{2}
\]
In particular $p\ne0$. This uses the $X$ normalization
of [Separated square](separated-square.md). Rescaling both
inputs by two multiplies (2) by four. There is no assumption
of a convergent quotient of a subpower by a subpower.
The coefficient in a fixed physical basis uses the three
line conversions of [First arrow (3)](first-arrow.md).

## 2. Working modulo a power with no choice of limiting unit

Let $\mathcal B$ be the complex algebra of $O_*(1)$ sequences,
with eventual equality understood, and set
$R=\mathcal B/g\mathcal B$. Matrix entries after dividing
by $h$ or $h^2$ below lie in $\mathcal B$, and $h/g$ is a
unit in that algebra. A zero in $R$ lifts to an error
$O_*(g)$. No implication from nonvanishing in $R$ to a
lower bound on a particular sequence is needed.

Here is why the linear algebraic results used below hold
over $R$. Each row of each kernel identity involves finitely
many coordinates. This holds for translation too, since the
output grade is fixed in a row and higher Taylor terms do
not lower it. A row forced to be zero on all complex
solutions of a homogeneous system belongs to the finite
linear span of the defining rows. Otherwise a functional
on the space of finite rows would separate it, giving a
complex solution. Also, a system with right sides in $R$
has an $R$-valued solution if every finite row relation
annihilates those sides. Extend the resulting linear map
from the row span to all finite rows. This works for
complex vector spaces of coefficients without any
finite-dimensionality restriction on $R$. To test those
relations one may apply each complex linear functional
on $R$ and use the complex theorem. For the vanishing
theorems the primitive has order bounded in terms of the
given order by descent in the symbol, so there is one
specified space of unknowns. Products of previously found
coordinates are evaluated in $R$ before solving another
linear system. All lifted kernel choices can be made on
the whole countable set of indices. Composition with a
finite-order operator preserving $N$ on the output of a
separated product still selects only finitely many
additional letters. Its coefficients are computed on
each finite output grade.


## 3. The first and second losses

Use subscripts in parentheses for losses. In $R$ put
\[
             d'=D_{(1)}/h,\qquad J=P_{(1)}/h .
\]
The loss-one equations give
\[
 [\delta,d']=0,\qquad
     \delta J-J\delta_\otimes=P^0 d'_\otimes-d' P^0 .
\]
Only zero and one losses enter the leading equations.
A negative loss must be paired with at least two and
has no leading part. Relative §4 gives $d'=a q_1+b'X'$.
Projecting the product equation to the sum of the
input grades gives the first Leibniz equation with
ordinary tree product. Thus $b'=0$ by the Cartan test
in [Rigidity Theorem 2](../overlap_quantum_supercharge_rigidity_20261229/rigidity.md).
By the $J_i$ normalization $a=1$. This proves
$D_{(1)}=h q_1+O_*(g^2)$.

For $m\ge2$ write $d''_m=D_{(m)}/h^2$ in $R$.
The loss-$m$ equations of $D^2$ give
\[
         [\delta,d''_m]=-\mathbf1_{m=2}\,q_1^2 .
\]
Indeed every omitted pair has total size $O_*(g^3)$,
including pairs with one negative loss. The higher
order part of Relative §4 gives finite-order even
$Y_m$ of loss $m$ with
\[
       d''_m=\mathbf1_{m=2} q_2+[\delta,Y_m] .
\]
This is precisely the fewer-output-letters case in
that argument. It does not require order at most three.
Only finitely many $m$ occur since every removed even
letter must be among the selected letters. Lift the
kernels and change basis by
$U=1-h^2\sum_m Y_m$, i.e. replace $D$ by $U^{-1}DU$
and $P$ by $U^{-1}P(U,U)$. The inverse exists on
every finite grade, and the lifts can preserve the
symmetries by taking the invariant part. In the new
coordinates
\[
   D_{(2)}=h^2 q_2+O_*(g^3),\qquad
   D_{(m)}=O_*(g^3)\quad(m>2).                                    \tag{3}
\]
On products these changes only add terms of finite
order before translation at the second size.
All comparisons in test 1 persist after transporting
the physical product and its boundaries.

Write $K=P_{(2)}/h^2$ in $R$ after this change. Then
$P^0+\eta J+\eta^2 K$ obeys the formal chain equations
through $\eta^2$ with $\delta+\eta q_1+\eta^2q_2$.
Indeed after division by $h^2$ the loss-two identity
in test 1 reduces to
\[
 \delta K-K\delta_\otimes =
   P^0(q_2)_\otimes-q_2 P^0+J(q_1)_\otimes-q_1 J .
\]
Terms of higher loss against negative loss have an
extra power. No bound on the number of selected letters
in a zero-loss correction was needed. By Separated §3
and §2 above this product is homotopic to the reference
one through $\eta^2$. In particular the test of
Separated square (1) gives $3/4$ as an equality in
$R$ at that order.

## 4. Physical cycles and physical boundaries

There is a potential rank error in specializing a formal
detector to the physical product. A boundary with a small
pivot can disappear from the limiting matrix. We give
the details that avoid this problem.

On $N=6$ let $H$ act by $h^b$ on the $b$-letter summand.
Across ghost numbers $b\le 3$ by $2b+r\le6$.
The only possible loss three starts at $r=0,b=3$
and ends at $b=0,r=1$, which has no invariant letter.
Consequently $HDH^{-1}=\delta+q_1+q_2+O_*(g)$
by (1), (3). The limiting operator here is the full
supplied charge at formal parameter one. All ranks
are the actual ranks by Two scales, since the formal
parameter at a nonzero value is changed by diagonal
powers and the physical equivalence holds at $N=6$.
The orthogonal projection onto the kernel is therefore
within $O_*(g)$ of its limiting value, by splitting off
a fixed nonsingular rank minor. Apply it to
$X_2+X_1+X_0$ in the scalar subspace and undo $H$,
multiplying by $h^2$. This gives an **actual** cycle $x$
with
\[
             x_b=h^{2-b}(X_b+O_*(g)),\qquad b=0,1,2 .              \tag{4}
\]
It represents a nonzero class by the same rank argument
on the image. The rescaled output estimate at $N=12$
does not follow by this argument from (3), since more
losses could enter there.

Let $V$ be the scalar component of $P(x,x)$ at $(12,4)$,
and use $V_b$ for its even-count components. Then
\[
 \begin{split}
  & DV=O_*(g^3),\qquad V_4=O_*(1),\quad V_3=O_*(g),\quad
                      V_b=O_*(g^2)\quad(b\le2),\\
  &f_2(V_2)+h f_3(V_3)+h^2 f_4(V_4)=h^2(3/4+O_*(g)).
                                                                    \tag{5}
 \end{split}
\]
For $b=4,3,2$ divide by $h^{4-b}$ and work in $R$.
Terms raising the even count enter only with excess
powers by (4). The three results are exactly the order
zero, one and two coefficients of the product in §3.
This gives (5) by the [detector](detector.md). Both
inputs are cycles, and output scalar projection commutes
with $D$. At $b<2$ higher loss is allowed to cost as
much as $O_*(g^2)$. We will not need its coefficient.

In the two upper positions $b=4,3$ at $(12,4)$
the scalar tree cohomology is zero. For $b=3$ the
letter count is odd whereas every list has even length.
For $b=4$ there are no spare derivatives, and four
odd jets of order one vanish on the single Cartan axis.
Use the supplied list generation and the finite
injection of [Localization §1](../overlap_quantum_supercharge_rigidity_20261229/localization.md).
Choose complements to $\ker\delta$ in the incoming
$b=4,3$ blocks and project their images isomorphically
back to the two tree image coordinates of the output.
On these columns the actual $D$ followed by that
projection is invertible onto those coordinates by
(1). Subtract $Dk$ using just those two incoming
complements to make **both** image coordinates
zero. We have $k_4=O_*(1)$ and $k_3=O_*(g)$ by the
off-diagonal estimate. Write $V'=V-Dk$.
Its components below three are still $O_*(g^2)$
by (3). The map from the remaining two upper
complements into the upper components of the
outgoing differential has bounded left inverse, by
the two vanishings. Since the lower components enter
that equation with a factor $O_*(g)$, the first
line of (5) gives
\[
                  V'_4,V'_3=O_*(g^3).
\]
Moreover the left side of the second line of (5)
changes only by $O_*(g^3)$ under this subtraction.
The formal row kills the supplied differential on
$k$ exactly. On $k_4$ the errors at losses $0,1,2$
are multiplied respectively by $h^2,h,1$, and on
$k_3$ those at losses $0,1$ by $h,1$. Raising
components cost an extra power. This proves
$f_2(V'_2)=h^2(3/4+O_*(g))$.

Finally the true boundary annihilator of
[Physical test §2](physical-test.md) can be taken to
be $f_2+O_*(g)$, extending $f_2$ by zero. Indeed use
independent columns of $\delta$ and then lifts of
independent list images in tree cohomology. For each
needed list the proof of Two scales (8) uses finitely
many products, translations and the two generator
ratios. The products and translations have error
$O_*(g)$ by Long window. The ratio of curvature to
current entry has that error by the two nonzero
shell coefficients of Two scales §4 and the remainder
divided by $\alpha_j$. Thus the lifted list and its
variation divided by $\alpha_j$ both have error
$O_*(g)$ from their limits, using (6) there at every
join. This is valid also after the change by $U$,
by transporting the lists. The selected columns
span the actual boundary by rank and have a limiting
nonzero minor, so the image projector has that same
error. Physical test §1 shows that $f_2$ kills the
limiting image. This justifies the improved estimate
even if the untested components in (5) divided by
$h^2$ grow subpolynomially.

Apply the annihilator to $V'$. Since $O_*(g^3)$ is
$o(|h|^2)$ this gives (2) by test 1. In particular
neither the first two primitives on the physical
chain nor a comparison on an entire rescaled
$N=12$ matrix is required as input.


## 5. Consequence if the tests hold

[Weight four §3](weight-four.md) now applies with the
actual positive $\xi$. The source $Y_{\rm sec}X$ maps
to $-\xi X^2$, and the other source there with
$\rho=-u/p$ maps to $-\xi C_4$. The two images
are independent, with no possible further arrow in
this range by Two scales (9). The surviving unit
and $S$ have different characters and $S^2=\xi$ in
the final product. The remaining work in this
argument is to establish the two tests on the
physical separated coefficients. Neither test is
a consequence of equality of diagonal ranks alone.
