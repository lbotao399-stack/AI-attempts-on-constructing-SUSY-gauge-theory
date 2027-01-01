# Simultaneous local divergence equations of arbitrary arity in four dimensions

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We solve the polynomial part of
the local contact problem once the **rigid** and **double
divergence** conditions hold. This argument does not assume
a gap or any regularity at zero momentum. It deals with a
current appearing also in other positions. At three currents
there is a potential obstruction from momentum conservation
which needs a separate check.

For the earlier solution of the polynomial equations see
[the December 31 calculation §§6–12](../actual_E09_E11_E13_source_confluence_20261231/gap-free-polynomial-contact-systems-and-actual-plateau-obstruction.md).
Here we give a separate proof using a single obstruction
group for every length and only the finite rotation group
at three stresses. The exchange sign matters even for that
smaller group.

## 1. Statement

Use the independent coordinates of [Two-point Ward](two-point-ward.md).
A position may be an ordinary source, either supercurrent
(with spinor index understood), or symmetric stress. Call
the last three types active. Use the momentum conservation
plane $\sum_{i=1}^n z_i=0$ over $\mathbb C$ with
$z_i=\mathrm i p_i$. Write $V=\mathbb C^4$, and suppress
constant multiplicity spaces. At an active position $i$ let
$L_i$ contract the first index with $z_i$ on
\[
      F_i\longrightarrow G_i,\qquad
      V\longrightarrow\mathbb C\quad\text{or}\quad
      \operatorname{Sym}^2 V\longrightarrow V                         \tag{1}
\]
for a supercurrent or stress respectively. Operators at different
positions commute. The signs from placing the odd fields in
one common order are already included in the given right sides.

Seek a single tensor polynomial $U$ with $L_i U=b_i$ for every
active $i$, where $b_i$ carries $G_i$ in place of $F_i$.
All $b_i$ have degree at most $h$ and $U$ has degree at most
$h-1$. In the application $h=1+4+\sum_i(\Delta_i-4)$,
with the assigned tops including any raised indices. When
an order is negative its polynomial is zero. Suppress lists
of odd parity, whose numbers are zero.

The following conditions are necessary.

1. At each active $i$, holding all but one of the other
   momenta independent, $b_i$ vanishes at $z_i=0$. For a
   stress the linear Taylor coefficient in $z_i$ is symmetric
   between the derivative index and the remaining vector index.
   Call these the rigid tests. The linear coefficient is
   independent of which other momentum is eliminated, upon
   coordinate identification, because the constant restriction
   is identically zero.
2. $L_j b_i=L_i b_j$ for every pair, the double divergence
   tests.

**Theorem.** For $n\ge3$ these conditions suffice, with the
usual permutation and signed-axis symmetries on the physical
lists. For at least one ordinary position, or $n\ge4$, there
is no need to use any spacetime symmetry for existence.
For the all-active triple use only proper signed axes, exchange
of the identical stresses, fermion parity and the charge and
inversion characters of [Subtraction §1](../overlap_adjoint_20261205/overlap_gap_ward_subtraction_dec27.md).
A solution with all the finite symmetries follows by averaging.
For $n=2$ use Two-point Ward §§2–6. The theorem is about one
arity of the **linear equations**, allowing arbitrary polynomial
inputs on lower lists. It does not assert that arbitrary
solutions on those lists pass the two tests at the next arity.

## 2. Independent momenta

For an active $i$ let $R_i=\mathbb C[z_i]$, a polynomial
ring in four variables, and now let $F_i,G_i$ include this
free polynomial factor. Put
\[
 K_i=\ker L_i,\qquad D_i=F_i/K_i,\qquad Q_i=G_i/L_iF_i .
\]
The one-leg formulas (1)–(3) of Two-point Ward work over any
coefficient vector space by applying them to each coefficient.
For the supercurrent $Q_i$ is the degree-zero constants.
For stress $Q_i$ is $V$ at degree zero and $\wedge^2 V$ at
degree one. A linear form $v\in V$ multiplies a constant $w$
to $v\wedge w$ under this identification and annihilates
degree one. Every degree at least two is in the image by
(3) there. Thus precisely the rigid tests say that the class
of $b_i$ in the single-leg cokernel is zero.

With an ordinary position eliminate its momentum. Choose a
linear right inverse on each image by these one-leg operations,
denoting it by $H_i$. Start with $U=0$ and for each active
position replace
\[
                       U\gets U+H_i(b_i-L_iU).
\]
The residual is in the image. Its contraction at any earlier
position vanishes by condition 2. The inverse acts only in
the new variable and indices, so it preserves those earlier
equations. At every step the total degree is as required.
This also solves any proper subset of active equations by
leaving one other position unused.

## 3. All positions active

Eliminate $z_n$ and solve the first $m=n-1$ equations by §2.
Write $P=\bigotimes_{i\le m}F_i$, $K=\bigotimes_{i\le m}K_i$,
where these tensor products are over $\mathbb C$. The common
kernel on the first $m$ positions is $K$ by taking vector
space complements to each $K_i$. Regard these spaces as
modules over $S=\mathbb C[z_n]$ with $z_n$ acting as
$-\sum_{i\le m}z_i$. The last residual $b_n-L_nU$ lies in
$K\otimes_S G_n$ by condition 2. Its image in $P\otimes_S Q_n$
vanishes by the single-leg test, which can be made in coordinates
with $z_n$ independent. Thus its only possible obstruction is
in
\[
       \ker(K\otimes_S Q_n\longrightarrow P\otimes_S Q_n)
             \simeq \operatorname{Tor}^S_1(P/K,Q_n).                \tag{2}
\]
Here $P$ is free over $S$ by a linear change of momentum
coordinates. The exact sequence with $K$ gives (2). If the
class vanishes, right exactness supplies the last correction
in $K\otimes_S F_n$. Homogeneous components can be taken
separately, so the degree of the correction is one less than
that of the residual. Changing the first solution changes
the residual by just such an image.

We give the homological calculation explicitly. For tensor
factors in independent variables with the indicated sum action,
any free factor makes the whole tensor free over $S$. Indeed
the change of variable from that factor to the negative sum
has an inverse obtained by subtracting the other multiplication
operators. On polynomials both substitutions are finite,
and the other operators commute. Equivalently choose a vector
basis of the other tensor factors and translate the variable
in the free factor by their commuting coordinates.

Filter $P/K$ by replacing successive $F_i$ by $K_i$ in $P$.
The quotients are
\[
     K_1\otimes\cdots\otimes K_{i-1}\otimes D_i
                          \otimes F_{i+1}\otimes\cdots\otimes F_m .
\]
All but the last are free over $S$. The positive Tor groups
therefore equal those for the last quotient. Each $D_i$ is a
first syzygy of $Q_i$ and each $K_i$ a second syzygy, using
the two sequences
\[
    0\to K_i\to F_i\to D_i\to0,\qquad
    0\to D_i\xrightarrow{L_i}G_i\to Q_i\to0 .                       \tag{3}
\]
Tensor over the ground field with the other factors. The
middle term is $S$-free, so each connecting isomorphism
raises the Tor index by one when replacing the first term by
the last. Hence the group in (2) equals, up to grading,
\[
   \operatorname{Tor}^S_{2m}
      (Q_1\otimes\cdots\otimes Q_m,Q_n).                             \tag{4}
\]
These Tor groups can be computed by the four-variable Koszul
complex on $Q_1\otimes\cdots\otimes Q_n$ with differential
contracting by $\sum_i z_i$, up to a common sign. Indeed
resolve the diagonal of two copies of $S$ by the differences
of their four variables. This is exact by changing to those
differences and tensoring the four one-variable resolutions.
It is split as a complex over either copy with the other
variables available. Tensoring first with a module over one
copy gives a free resolution over the other copy. Tensoring
with the remaining module gives the stated calculation.
There is no term of index above four. This proves sufficiency
for $n\ge4$.

## 4. Three currents

At $m=2$ the obstruction space (4) is
\[
   \wedge^4 V\otimes
     \{a\in Q_1\otimes Q_2\otimes Q_3:
                           (z_1+z_2+z_3)_\mu a=0\ \text{for all }\mu\}.
                                                                    \tag{5}
\]
A vector of coefficient degree $q$ in braces gives a
residual of degree $r=q+2$. To track the shift, give each
Koszul generator degree one, so (5) starts at $q+4$.
In (3) the arrow $D_i\to G_i$ adds one degree, with $D_i$
graded as a quotient of $F_i$. Passing back to (2) subtracts
one for each of the two first syzygies. The arrow
$K_i\to F_i$ and the filtration have degree zero.

The obstruction is natural under interchange of positions
one and two with their tensor factors, with no extra sign
for two stresses. Here are details of the sign, since the
filtration used above is ordered. There is an exact sequence
\[
 0\to P/K\to (D_1\otimes F_2)\oplus(F_1\otimes D_2)
                           \to D_1\otimes D_2\to0 .
\]
The arrows are the two projections and their difference.
Under interchange, the last term therefore carries **minus**
the flip. The middle terms are free and the connecting
map identifies (2) with degree-two Tor of this signed last
term. The two further connecting maps replacing $D_i$ by
$Q_i$ anticommute on exchanging their order. In the Koszul
complex, lift a cycle in $Q_1\otimes Q_2$ to $G_1\otimes G_2$
with the remaining coefficient factor understood. Its boundary
is a sum $a+b$ from $D_1\otimes G_2$ and $G_1\otimes D_2$.
The two double connections are represented by the boundaries
of $a$ and $b$ in the intersection $D_1\otimes D_2$. They
are negatives since the boundary squares to zero. Thus the
two signs cancel. The diagonal Koszul variables themselves
do not change under the flip. The residual for a symmetric
list can be obtained using a first solution averaged over
this interchange.

Parity leaves the following cases.

* Two opposite supercurrents and one stress. In (5) both
  supercurrent factors are constants. Multiplication by
  all four variables kills no nonzero constant in the stress
  factor. Thus $q=1$ and $r=3$. But inversion and charge
  require an **even** divergence polynomial for this list.
  The two-current tensor has odd inversion character, the
  stress is even and contraction adds one momentum. The
  class vanishes. Two equal chiralities are excluded by
  charge.
* Three stresses. Here $r$ must be odd, leaving $q=1,3$.
  At $q=1$ write $a=a_1+a_2+a_3$ with the wedge in the
  indicated factor. Project the annihilator equation onto
  degree one in factors $i,j$ for $i\ne j$. Fix a component
  $e_a\wedge e_b$ of the wedge in factor $i$. Multiply by a
  coordinate $e_c$ with $c\notin\{a,b\}$. The contribution
  from $a_j$ vanishes in this component, since it would
  contain $e_c$ in the first wedge. Consequently the
  remaining vector in slot $j$ of this component of $a_i$
  is killed by wedging with $e_c$. There are two different
  such axes. The intersection of their lines is zero.
  This kills every component of every $a_i$.
* At $q=3$ the coefficient belongs to
  $(\wedge^2 V)^{\otimes3}$. The determinant factor in (5)
  is trivial under proper signed permutations. An invariant
  tensor here symmetric in the first two factors is zero.
  Evaluate it as a polynomial in two identical antisymmetric
  matrices $A$ and a third $B$. In each monomial draw an
  edge for each matrix entry. Each axis must have the same
  parity of incidence by the two-axis sign flips. With
  three edges and no loops, even counts require a triangle
  and odd counts a three-edge star. For a triangle exchange
  the two endpoints of the $B$ edge. The two $A$ edges are
  exchanged with product unchanged, while $B$ changes sign.
  Correct the determinant by a sign flip, which has no
  effect for even counts. For a star exchange the leaves of
  the two $A$ edges. The index permutation fixes the
  monomial, but the determinant correction gives a minus
  because every count is odd. Each coefficient is therefore
  zero. Polarizing in $A$ proves the claim.

This exhausts (5) in the physical problem. The argument
uses the characters only on the given right sides. All
isomorphisms preserve them, and the first solution can
be averaged under the finite group.

## 5. Application to numerical Ward changes

Use the source equation $D=\partial_\xi-\partial_{X^\circ}$
of [Sector jets §1](sector-jets.md), but assume only its
local form before taking any sector jets. For fixed choices
of the already lower length numbers, move the known
$\partial_{X^\circ}u$ to the right. In the resulting length
$n$ system the unknown numbers on $n$ fields occur through
(1) only, since a field output replaces the divergence
and at least one spectator by a single field. Work in the
adapted basis, including the graded signs from bringing the
distinguished position to its place. The right sides are
polynomials by locality with the indicated degrees.
Consequently **all obstructions at this length are detected
by the two tests above on the already chosen lower data**.
Momentum dependence from diagonal replacements must use
the sum of the replaced momenta.

In particular a solution of the rigid equations alone
does not automatically pass the double divergence tests.
Nor can free transverse terms at length $n$ be set to zero
permanently without checking the next lengths. The result
reduces the simultaneous contact problem to those lower
constraints. It neither imposes a common infrared threshold
nor proves the lower constraints by assuming that the
continuum numbers can already be removed.

## 6. Reproducible check

[The finite calculation](test_np_joint.py) forms all 288
columns of the degree-one multiplication test for three
stresses. It finds full column rank modulo 1009, which
suffices over the rationals by the integral entries. On
degree three the traces of the identity and the first
flip on proper signed-axis invariants are $2$ and $-2$,
computed by the 192-element average. Thus both invariants
are alternating under that flip. The code also checks the
annihilator for two spin currents and a stress with the
passive spin indices suppressed. These are checks of (5)
and its symmetries, independent of any lattice estimates.
