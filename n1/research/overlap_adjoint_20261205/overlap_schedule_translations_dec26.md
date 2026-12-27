# Translation covariance of coincident coefficients and all coordinate reflection planes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the actual fitted sequence of Common schedule
and Limits with their stated assumptions on
§§7–16, 48 and 118–127. We extend the scalar
prescription of States §§1–2 to every coincidence
of the singlet fields.

* [Common schedule §§1–4](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Products §§1–5](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Derivatives §§1–4](overlap_schedule_derivatives_dec26.md)
  **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.
* [Reflection §§1–5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Limits §§1–5](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [States §§1–4](overlap_antiperiodic_states_dec25.md)
  **29703740ecaae04097e2ee4d223ae7b8436f0ae7**.
* [Physical trajectory §§1–4](overlap_antiperiodic_common_dec25.md)
  **7b906167516995dad0b39bbe0d74309ae5ea4eb4**.
* [Ward (10)](overlap_antiperiodic_ward_dec25.md)
  **6ef50c5fd45efc5c925354a156d48a4df93dede7**.
* [Current (1)–(3)](overlap_gram_current_dec25.md)
  **7ecbab3ee4ef257b869ea60f1e3562b8c0e60005**.
* [Words (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Plane (3)](overlap_gram_plane_dec25.md)
  **c278ff8605df25b6f17d1f8dacf7f1de356e0ef6**.
* [Hierarchy §§2–4](overlap_antiperiodic_hierarchy_dec25.md)
  **d952bce1348f10fc89a440d6ccea41c82a26e0b8**.

## 1. Which terms know the origin of the hierarchy

Use the local fields of Products with
Derivatives (8). The massless microscopic
integral, spin lifts and Ward fit of the
physical trajectory are unchanged.
Each field has its fixed orientation,
its own reference as in Products (1)–(3)
and the same prescription on any
larger list. We specify a final scalar
subtraction below. It changes neither
the nonscalar preimages nor the
measure. The result is a common
family on all these labels, with
all joint tests, for which
$$
          \overline\omega_\infty(T_v F)
                    =\overline\omega_\infty(F)
                           \quad(v\in\mathbb R^4) .                \tag{1}
$$
Here $T_v$ translates all arguments
of the physical word $F$, sending
a profile $f$ to $f(\,\cdot-v)$.
The overline on the functional
denotes the prescription of §2.
There is no disjointness restriction
in (1). The case of a measured
auxiliary variable tied to a fixed
grid will be distinguished below.

At one cutoff $N$ on a retained period
$d$, use a finite ordered list of
independent nilpotent variables of the
parities of the physical labels.
All series below are polynomials
in these variables, with the usual
sign on interchanging two odd ones.
Let $f$ denote the tuple of profiles
with its fixed vectors and label
order. Let $Z(f)$ be the source
polynomial of the physical list in
the exponent convention of Reflection
(14), integrated and divided by its
original vacuum. In particular
$Z(0)=1$. Only even monomials remain
by fermion parity. For a nonzero
coefficient the number $b_I$ of odd
labels is even, and the field-order
operator factor $\mathrm i^{b_I\bmod2}$
in (14) there is one. Scalar coefficients
can therefore be used in this algebra
with the source signs of that formula.

Let $C(f)$ be the sum of **subtracted**
scalar terms of Products §4, with the
sign that the exponent contains $-C(f)$.
It includes the whole single-label
subtraction. Its terms of positive
degree are even and are deterministic
numbers after evaluation on the profiles.
Put $Z^{\rm ns}(f)$ equal to the same
polynomial with these scalar terms
omitted from the exponent. Thus
$$
                      Z(f)= e^{-C(f)} Z^{\rm ns}(f).                \tag{2}
$$
Both constant coefficients are one.
An identity label is handled separately
as in Derivatives §4.

**Microscopic translations.** For
$v\in a_N\mathbb Z^4$ one has
$$
                    Z^{\rm ns}(T_v f)=Z^{\rm ns}(f).                \tag{3}
$$
Indeed by Products §2 the vectors in
every nonscalar part of the starting
exponent are the same at every root
in their local frames. The stencils
are unmasked translates. Each profile
or its diagonal derivative is evaluated
at the corresponding microscopic site.
The numerical coefficients may depend
on $N,d$, but the change of variables
by $v$ permutes the actual translated
terms. This uses all $L^4$ children
and the full set of derivative tests
in the inverse construction at each
step. The physical gauge integral
is periodic and the fermionic change
of variables translates the spin seam
with its signs. At a crossed seam the
sign of the product of profiles is
exactly that of the surviving stencil.
The ordered polynomial of Words (2)
is equivariant on all ranks. Equivalently
the signed site permutation has determinant
one on the twelve spin-color coordinates
per site. The gauge-dependent fields
and all finite centered contractions
transform with it. This proves (3).
It need not hold at this mesh for
an extracted scalar, which can use
a central site of a coarse block.

For $v\in a_0\mathbb Z^4$ the constant
placements are also covariant. Such a
translation maps every parent lattice
to itself, with the same label and
offset choices, tests, markers and
central lifts at every step. The
external spin signs cancel in the
even coefficients. In particular
$$
                 C(T_v f)=C(f)\quad(v\in a_0\mathbb Z^4).           \tag{4}
$$
The assertions include products with
total derivatives since those act on
the actual profiles. No averaging of
an auxiliary conditional law at
fractional grid positions is implicit.

## 2. Scalar prescription by a finite connected identity

Let $P_N$ on a scalar polynomial in
profiles denote the following average
on the microscopic translations modulo
the terminal lattice:
$$
       (P_N A)(f)=M_{0,N}^{-4}
       \sum_{\substack{v\in a_N\mathbb Z^4\cap[0,a_0)^4\\
                         \mathrm{translation\ representatives}}}
                     A(T_v f).
$$
Here $M_{0,N}=a_0/a_N$ and the sum
has exactly $M_{0,N}^4$ terms.
Use this operator on expressions
periodic under (4), so that it is
independent of the representatives.
In the physical starting exponent
replace $C$ by $P_N C$. Let
$\overline Z$ be the resulting source
polynomial. Then (3) and (4) make
it invariant under all microscopic
translations, since the latter
permute the averaging classes.
Every averaged coefficient still
evaluates the original profile
derivatives at one common microscopic
site per summand, with the same
derivative orders. For example on
a multi-label set $I$ the scalar
order is at most
$$
       4+\sum_{\substack{i\in I\\\mathrm{labels}}}(\Delta_i-4)
$$
when nonnegative, and there is no
such term for negative order. On
derivative labels use the same
statement with the reduction of
Derivatives §4 followed by the
indicated profile derivatives. The
subtractions are independent of
spectators and commute with taking
a sublist.

It would not suffice to bound $C$
by itself before the cancellation
with the integrated scalar. Instead
let $K(f)=\log Z(f)$ in the finite
source algebra. Explicitly, for $p$
labels it is
$$
        K(f)=\sum_{\substack{1\le l\le p\\\mathrm{logarithm\ powers}}}
                    \frac{(-1)^{l-1}}{l}(Z(f)-1)^l.
$$
All participating elements are even
and the augmentation ideal has power
$p+1$ zero. Thus logarithms of products
add without a convergence assumption.
By (2)–(3),
$$
 \begin{aligned}
     K(T_v f)-K(f)&= C(f)-C(T_v f)
                          \quad(v\in a_N\mathbb Z^4),\\
     D(f)&:=C(f)-(P_N C)(f)=(P_N K)(f)-K(f),\\
     \overline Z(f)&=e^{D(f)}Z(f)=\exp((P_N K)(f)).                 \tag{5}
 \end{aligned}
$$
The middle equality estimates the
change entirely in terms of the
already subtracted coefficients.
It holds with all signed products
of lower subsets. The construction
averages each scalar term in the
exponent. Simply averaging the full
expectations would also average
products of scalar terms at a shared
offset, and does not give the last
identity in (5) in general.

For a single field the change of its
expectation is the cell average
minus the original expectation. This
is the finite cell averaging in
States §2 when that field and its
one-profile prescription are used.
For two even fields the changed
connected coefficient is the cell
average of the connected coefficient
$$
       \omega_{d,N}(F_1 F_2)
          -\omega_{d,N}(F_1)\omega_{d,N}(F_2).
$$
This agrees with the original connected
value on disjoint supports. In fact
for any $|I|\ge2$ with no common
point in the closed supports, the
$I$ coefficient of $D$ is zero
since every term of the left side
of its definition is a full-diagonal
one. Hence every such connected
coefficient remains unchanged. The
one-point functions can change.
All separated products in the new
prescription are exactly the ordered
products of the new single fields
at finite cutoff. For two groups
separated from each other the scalar
exponential factors across them,
without a claim that the integrated
expectation factors.

For an observation $Y$ from the
auxiliary list of Limits, denote by
$Z_Y(f)$ the corresponding polynomial
with this additional insertion.
Its value at zero need not be one.
The corrected expectation is
$$
                         \overline Z_Y(f)=e^{D(f)}Z_Y(f).           \tag{6}
$$
No logarithm of $Z_Y$ is used.
All measured data remain at their
original sites and use their original
joint law. This rule is compatible
with the transfer identities of Limits
§4 by linearity and spectator independence.

## 3. Convergence and the continuum translation group

Use the one subsequence in Limits.
For a word of $p$ labels use the
notation $D_0=\max(5,4+\lceil
p\max(\Delta-4,0)\rceil)$ for the
order denoted by $D$ in Limits §1
and put $m=D_0+1+\lceil\Delta\rceil$.
Allow a fixed enlargement of each
compact support box by the closed
translation cell $[0,a_0]^4$ and a
neighborhood of it. At fixed $d$
the bounds of Limits (1) imply
uniform bounds on all translated
coefficients of $Z$ by the products
of the $C^m$ norms, for all large $N$.
At the cutoff limits, Limits (8)
and Derivatives §4 give such bounds
independent of sufficiently large
$d$. This uses just one cell chosen
large enough for those enlarged
boxes. Each nonconstant monomial in
any power in (5) uses a partition
of its labels into disjoint subsets,
so each profile norm enters once.
There are finitely many partitions
at this degree. The same bounds
hold for $K,D,\overline Z$ coefficient
by coefficient. For (6) use in
addition the original bound for
$Z_Y$ with its fixed observation,
including the factor $\|Y\|_{L^1}$
at the stage of Limits (8).

We justify passing to the limit in
the changing average in (5). For
fixed profiles the map
$v\mapsto(f_i(\,\cdot-v))_i$ is
continuous in the $C^m$ norms on
the compact cell, also with the
spin transitions at fixed period.
Its image has a finite net of any
positive accuracy. Telescoping the
arguments one at a time gives a
common modulus of continuity of each
coefficient there, by the preceding
bounds. By convergence on each net
this gives uniform convergence in
the translation parameter, first
at fixed period and then for the
period limit. No derivative of a
discontinuous link test is involved.
Let $K_d$ and $K_\infty$ be the
logarithms of the respective limiting
polynomials with the original scalar
prescription. The finite powers in
the definition commute with both
limits. The microscopic sums converge
to ordinary Riemann integrals of
continuous functions with the same
uniform bound. Thus, writing
$D_{d,N}=D$ of (5),
$$
 \begin{aligned}
   \lim_{N\to\infty}D_{d,N}(f)
      &= a_0^{-4}\int_{[0,a_0]^4}
                  K_d(T_v f)\,\mathrm d^4v-K_d(f),\\
   \lim_{d\to\infty}\lim_{N\to\infty}D_{d,N}(f)
      &= a_0^{-4}\int_{[0,a_0]^4}
                  K_\infty(T_v f)\,\mathrm d^4v-K_\infty(f).
 \end{aligned}                                                      \tag{7}
$$
We need no convergence of $C(f)$ or
$P_N C(f)$ separately. The same
limiting polynomials of $D$ can
be inserted in (6) on every
compatible choice of auxiliary tests.
For the retained-start comparisons
multiply both original polynomials
by the **same** $e^{D_{d,N}}$ and
use the fixed-period bounds just
proved on its coefficients. This
preserves the estimate of Limits (1)
for that comparison, with fixed
word constants. The change is an
already numerical contact term on
the profiles, independent of the
remaining gauge arguments.

At fixed $d$ choose $v_N\in a_N\mathbb Z^4$
converging to any real translation
$v$. The profiles shifted by $v_N$
converge in $C^m$ to the corresponding
ones shifted by $v$. Use the uniform
bound on (5) for these translates,
with the supports in one enlarged
compact set on the lift. The
microscopic invariance of $\overline Z$
therefore gives exact continuous
translation invariance at the cutoff
limit. Equivalently the integral of
the periodic $K_d$ on the right of
(7), after adding back $K_d$, is
invariant under every change of
origin. Pass to the period limit at
fixed translates. This proves (1).
Proper signed permutations about
all points then act covariantly by
the exact signed symmetries about
grid roots, which preserve the
average in (5).

For joint tests use the Fourier
extension of Limits §4 with
$r=(D_0+5+\lceil\Delta\rceil)p+2$.
The product bound used there holds
also on $p$ arbitrary translates of
fixed boxes by Limits §5 applied
to each subset in (5), since
translation by the common compact
cell preserves this type of bound.
Consequently the corrected distributions
obey the same compact seminorm and
the same global Schwartz seminorm
as Limits (11). For any subset of
size at least two the distribution
coefficient of the exponent change
is supported on its full diagonal.
Indeed off it every point has a
neighborhood which is a product of
boxes with empty common intersection.
On tensor-product tests there the
coefficient vanishes at every cutoff.
A finite partition and Fourier
extension on these boxes prove the
assertion for joint tests. Moreover
if all the required diagonal jets
of a joint test vanish, the corresponding
finite change is zero on it, by the
left side of (5). The limit therefore
annihilates such tests as well. This
preserves the order bound of §2.

## 4. Positivity at every coordinate plane

At a grid link plane let $R I$ be the
individual images of the labels of
$I$ in their original order. By
Reflection (13)–(14) the coefficient
$C_I$ is zero unless $b_I$ is even,
and then
$$
            \overline{C_I(f)}=\mathrm i^{b_I} C_{R I}(R f).
$$
The bar on a scalar denotes complex
conjugation. Reversing the labels
costs $(-1)^{b_I(b_I-1)/2}=\mathrm i^{b_I}$
for this even count. Thus the actual
physical reversal gives the conjugate.
Reflection conjugates a translation
by the orthogonal linear part of
the reflection. This permutes the
translation classes in (5), using
(4) across the cell boundary. Hence
the same identity holds for $P_N C$,
$D$ and the coefficients of $e^D$,
including the actual source signs
on multiplication. It passes to
both limits by (7).

Here is the induced map on words
at either limit. Write $E_I$ for
the scalar coefficient of $e^D$
on $I$, using the limiting $D$
of (7), and $E_\varnothing=1$.
For an ordered word $F_I$ use
$$
   \mathcal A F_I=
      \sum_{\substack{S\subseteq I\\\mathrm{label\ subsets}}}
          \varepsilon(S,I\setminus S)\,
             E_S F_{I\setminus S}.                                 \tag{8}
$$
Here $\varepsilon$ is the sign of
the permutation moving the indicated
subset first in the external odd
variables, keeping the internal orders.
In (8) the positions of the removed
labels are evaluated in $E_S$. There
is no extra coefficient phase since
every nonzero $E_S$ is even, and the
parity factor in Reflection (14)
on the remaining variables equals
that of the full word. If an auxiliary
factor is present it is kept, with
the sign of its original position.
The identity is fixed. Each summand
has the same parity and at most
the original support. For a list of
word vectors one can work on their
finite sum with all subwords present.

For two groups with disjoint supports
every coefficient of $D$ meeting
both is zero. The exponential on
their union is the product of the two
exponentials and contains no odd
scalar terms. The signs of bringing
the selected subsets together are
just the signs in (8). In particular
for words strictly above a grid
plane, with the auxiliary margins
if used, the preceding reflection
identity gives
$$
  \overline\omega\big((\Theta F)G\big)
       =\omega\big((\Theta\mathcal A F)\,\mathcal A G\big).          \tag{9}
$$
This holds both at the selected
finite-period cutoff limits and
in four-space. It is a change of
the half-words on the same positive
form, proving positivity for every
fixed finite linear combination in
both parities. It does not require
positivity of the logarithm or of
each individual subtraction. Within
a half every coincidence is retained.
The grid adjoint identity of Limits
(10) also passes by (8) without a
separation hypothesis.

For pure physical fields choose any
axis and real plane coordinate $u$.
Choose a grid link plane on the
same axis with coordinate $q$.
Let $v$ be the vector in the normal
direction with component $q-u$.
On the infinite-volume words
$\Theta_q T_v=T_v\Theta_u$ by
the reflected profile and spin rules.
Thus by (1)
$$
 \overline\omega_\infty\big((\Theta_u F)G\big)
     =\overline\omega_\infty
                 \big((\Theta_q T_v F)\,T_v G\big),\qquad
 \overline\omega_\infty(\Theta_u F)
                  =\overline{\overline\omega_\infty(F)} .           \tag{10}
$$
The matrix in the first identity is
positive semidefinite on all words
strictly above $u$ with no other
margin than compact support in that
open half. The second identity holds
without this support requirement.
The compact joint test extension
can be made with cutoffs in the
half space on each side of the
first identity, proving it with
all within-half contacts. One can
also use the global estimate of §3
to truncate Schwartz tests supported
in the open half space. On truncating
to a compact set their closed support
has positive distance to the plane.
Convergence follows in Schwartz
topology by growing the cutoffs.

These are the four normal directions
of the lattice, with arbitrary real
offsets. The proof does not rotate
a coordinate plane into an oblique
one. It does not give continuous
translations of auxiliary observables
with fixed mesh locations. On that
mixed list (6), (8)–(9) and the grid
version of the adjoint identity apply
with the original supports. The
result concerns the physical singlet
products in a common scheme. It does
not assume an identification with
any independently fitted set of
current or field normalizations.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
