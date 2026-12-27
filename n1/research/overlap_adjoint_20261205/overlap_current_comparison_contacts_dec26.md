# Matching the two physical products on all diagonals of the thirty low fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09, E11, E12.2, E13.2, D06.2 and D08.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **232d38767ed2b5d65f395c4dae0afffce25257f7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use §§116, 118–120, 125–127 with the
hypotheses of Matching. Both prescriptions
use the same massless adjoint Majorana
polynomial and the original fitted microscopic
spacings and couplings on the four-axis
antiperiodic sequence. We compare their
renormalized products, keeping the centering
of each basic letter.

* [Matching (1)–(7)](overlap_current_comparison_matching_dec26.md)
  **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**.
* [Original collision (3)–(11)](overlap_division_collision_dec24.md)
  **ac6ed47efd644e24705294419e44df5f2dff848e**.
* [Original products (5)–(16)](overlap_composite_products_dec25.md)
  **cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6**.
* [Minimal scheme (1)–(5)](overlap_coinciding_ward_dec25.md)
  **f8ccf51ae90be2654efbbb4f0c8cd2cd20f25d74**.
* [Products (1)–(9)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Translations (2)–(6)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Derivatives (8)](overlap_schedule_derivatives_dec26.md)
  **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.
* [Reflection (14)](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Current signs §§1–3](overlap_gram_current_dec25.md)
  **7ecbab3ee4ef257b869ea60f1e3562b8c0e60005**.
* [Ordered pair (5)–(7)](overlap_marked_identity_dec26.md)
  **42e7bd87deb31f5a72dc61563e70c0e81b69614a**.
* [Joint limit §§1–4](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Offsets (1)–(4)](overlap_joint_schedule_offsets_dec26.md)
  **bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**.

**Source order.** Translations §1
uses the occupied coefficients $H_I$
of Reflection (14). With $m$ odd
labels the ordered $\Phi$ coefficient
of Current signs §3 is
$(-1)^{m(m-1)/2}H_I$. Use this
ordered source convention for the
integrated polynomials below. To
report an even physical word apply
the same sign again, since
$\mathrm i^m=(-1)^{m(m-1)/2}$ for
even $m$. Before integration the
corresponding left-source exponent
of Ordered pair (1) is written with
physical field-order operators.
Indeed converting an occupied block
to field order contributes
$\mathrm i^{m\bmod 2}$ and moving
the sources to the left contributes
$(-1)^{m(m-1)/2}$. Their product
is $\mathrm i^m$, multiplicative
on blocks. The same statement applies
to scalar exponents, where $m$ is
even. The sign on even degrees is
also multiplicative between even
blocks, so this conversion commutes
with taking the logarithm after
integration.

## 1. A finite equation in the source variables

Use $T^1$ for the minimal scheme and
$T^2$ for the translation-corrected Products
in Matching. At the finite cutoff keep the
matrices $U_{d,N}$ of Matching (2) as
input maps to $T^2$. Work first on the
purely physical list consisting of the
thirty fields, with arbitrary repetitions
as distinct labels. All products below
have the prescribed order of the labels.
Use source variables of their respective
parities, each of square zero. We compare
the exponents **before** multiplying out
the ordered insertions and doing the
bare integral.

For a set $B$ with $m$ fields of weight
$7/2$ and $b$ fields of weight three,
Products (2) and Minimal scheme (1)
give the same integer or half-integer
bound
$$
                        w_B=4-m/2-b .                              \tag{1}
$$
For $|B|\ge2$ the only nonscalar possibility
is $m=2,b=0$, with a bilinear and no
profile derivative. In fact for odd $m$
one needs $w_B\ge7/2$ and for even $m$
one needs $w_B\ge3$. With $m+b\ge2$
only that pair satisfies either condition.
In particular the degree-two bilinear
reading of Original collision (4) for
**two even labels** is not a bare
counterterm in scheme 1. Its top value
is set to zero by Minimal scheme (a).
A scalar requires even $m$ and $w_B\ge0$,
and uses at most $w_B$ ordinary derivatives.
These restrictions apply to the bare
exponents. Products of terms on several
sets will occur in the exponential.

For two odd labels $i,j$ in this order,
for scheme $l=1,2$ let $H^l_{d,N}$
denote the map
from the pair of input vectors to the
coefficient density of the raw centered
bilinear in that scheme's **field-order**
pair difference from the ordered product
of its singletons. For this pair
the preimage in the occupied exponent
is already in the field-order bilinear
basis since $\mathrm i^{2\bmod2}=1$.
In other words $H^1$
and $H^2$ are obtained from the top
preimages of Original collision (6)
and Products (4), respectively, dividing
out $a^4$ and restoring the bare
$(h^l_{N_l})^{-2}$ in the common pair
coordinates of Matching (1). The input
in $H^2$ includes the designated changes
on the two singletons. The field-order
coefficient is the negative of the
source-order pair coefficient, since
moving the second source past the first
odd factor contributes a minus. With
the $O_{12}$ of Ordered pair (7) this
is the sign in $-O_{12}$. Both prescriptions
use the same centered product of the
two singletons, so that the common
two-clover term of Ordered pair (7)
cancels in their difference.

The bilinear coefficient is independent
of the site. For scheme 2 this is Products
§2 and for scheme 1 it is the translation
argument following Minimal scheme (5).
Define the bilinear output vector in the
reference coordinates of scheme 2 by
$$
      u_{\{i,j\}}=(C^2)^{-1}
           \left(H^1_{d,N}-H^2_{d,N}\right),                       \tag{2}
$$
where $C^2$ is **the bilinear matrix**
of Matching (1). Apply the vector to
the product $f_i f_j$ of the profiles.
The sign for the reversed inputs is
minus. At a singleton take
$u_{\{i\}}=U_{d,N}v_i$ with its own
profile, and for all other nonsingleton
sets put $u_B=0$ as a field. In a
source substitution attach the source
of the bilinear in (2) as minus the
ordered product of the two odd sources.
Then extraction in field order gives
plus (2), including inside longer words.
Indeed moving every variable to the
left past the preceding odd fields gives
one minus per inversion, and reversing
this operation on the original labels
leaves precisely the sign of grouping
them in the indicated block order.

Denote the two source polynomials by
$Z^i$, with constant coefficient one
after integration. On the input of
$Z^2$ substitute the full $u$ just given.
The nonscalar exponents now agree
exactly by (2) and Matching (2).
A bilinear output of a pair cannot
be an input to a second nonscalar
counterterm. It **can** enter a scalar.
Hence there is an exact scalar polynomial
$D$ with zero constant and linear parts
such that
$$
       Z^1=\exp(D)\,Z^2(u),\qquad
       D=\log Z^1-\log Z^2(u).                                     \tag{3}
$$
The first identity already compares the
insertion operators before integration,
using the difference of their two scalar
exponents for $D$. The second identity
uses the integrated empty term one.
All logarithms are finite nilpotent
series. A collapsed pair has deficiency
$4-3=1$ equal to $2(4-7/2)$, so the
scalar bounds in (1) still hold after
substitution. Every coefficient of $D$
is a sum of samples of derivatives on
the full diagonal with constant density
in the microscopic site volume. This
uses Minimal scheme (b) and Translations
§2, which averages the exponent. In
particular no scalar involving a pair
in $Z^2$ is discarded in (3).

## 2. Determining (2) at fixed physical distance

For the two odd labels choose the first
profile $f$ to equal one on a neighborhood
of the second profile $g$ in the positive
half. Choose $g$ to be the particular
bilinear profile of Matching §3, in physical
units. Keep the support of $f$ separated
from the reflected profile $g^R$. Use
as third label a bilinear of scheme 1
on $g^R$. By (6) of Matching one can
choose the vector of this label so that
its image is any of the six reflected
basis vectors of scheme 2. These input
vectors converge in the two successive
limits. Denote the third insertion by
$B_l^R$ for that choice of index $l$.

Take the coefficient with $B_l^R$ first.
There is no scalar on all three labels
by separation. A scalar on the pair
multiplies a zero mean. There are no
other possible field insertions by (1).
It follows from (3) that
$$
 \begin{aligned}
   &\omega^1_{d,N}\big(T^1(B_l^R,O_i(f),O_j(g))\big)\\
   &\quad-\omega^2_{d,N}
       \big(T^2(U B_l^R,U O_i(f),U O_j(g))\big)
               =\big(G^2_{d,N} u_{\{i,j\}}\big)_l .                \tag{4}
 \end{aligned}
$$
Here $U$ on a label means only the
singleton change $U_{d,N}$ and
$G^2_{d,N}$ is the bilinear matrix
of Matching (5). The sign is positive
because the first block has even parity
and $fg=g$. At each retained period the
left side converges by the two product
bounds and the convergence of the matrices.
Its period limit exists as well. By the
Hermitian part bound in Matching §3,
$|G^2_{d,N}v|\ge c|v|$. Thus the six
equations determine (2) and give both
successive limits. The same limits apply
to every profile and every additional
label because (2) is a numerical tensor
at the cutoff. No division by an
individual, possibly vanishing component
of a two-point function has occurred.

## 3. Scalar coefficients including total derivatives

The right side of (3) now has a cutoff
limit and a volume limit in distributions
for each fixed finite list. Indeed every
term uses the already convergent $u_B$,
diagonal restrictions and products of
convergent coefficients on **disjoint**
sets of variables. For general smooth
joint tests the compact support seminorms
of Original products (16), Minimal scheme
(2) and Volume (4) suffice. On fixed boxes
expand in a Fourier series with smooth
cutoffs in every position. For a product
of bounds using at most $m'$ derivatives
per position on $p$ labels, take the
joint order $(m'+4)p+2$. The shell sum
is bounded by a constant times the
sum of inverse cubes. The same proof
applies before either limit with its
respective uniform bounds. Diagonal
restriction of a whole block takes
derivatives by the chain rule. This
only increases the required fixed
order. In particular (3) estimates the
**difference** of the two bare scalar
terms after the pair replacement.

We give the coefficient argument because
a total derivative integrates to zero in
the limit, whereas its sum on a fixed
microscopic lattice need not be zero.
For $p$ labels write $y=x_p$ and
$z_i=x_i-x_p$ for $i<p$. Work first on
one compact lift with the common periodic
sign for even total parity. Each coefficient
of $D$ on a joint test $\Phi$ is a finite
linear combination of
$$
      a^4\sum_{\substack{y\in a\mathbb Z^4\\\mathrm{sites}}}
       (\partial_y^\alpha\partial_z^\nu\Phi)(y,0),
                        \qquad |\alpha|+|\nu|\le w_B .              \tag{5}
$$
Use local spin frames and a partition
of unity for other lifts. The coefficient
of each such term is at most $C_d a^{-C}$
at fixed $d$ and large cutoffs, with a
fixed exponent at this degree. Here is
a direct bound. At a step of spacing
$a_s$ in either scheme, test its extracted
scalar on the Taylor monomials of (5)
about a common site. Each derivative
index of a monomial gives at most a
constant times the test length and a
power of $1+n$ at cover $n$ by Products
§4 or the proof of Minimal scheme (b).
Both test lengths are bounded above,
and the powers of cover use the spare
output exponent. By Products (6) and
Minimal scheme (5) the resulting bound
per root is at worst a fixed power of
$a_s^{-1}$, including any fixed units
of conversion at level zero. Passing
to constant density costs $a_s^{-4}$.
The number of levels is bounded by
$C(1+|\log a|)$ on the two histories.
All tensors substituted in (3) have
the bounds of §2 and Matching (6).
These facts give the claimed polynomial
bound before taking any limit. For a
scalar incident on a collapsed pair
use the chain rule on $f_i f_j$ at
that site.

If $|\alpha|>0$, (5) is bounded by
$C_{j,\Phi}a^j$ for each positive
integer $j$. In fact the zero Fourier
mode in $y$ vanishes, and integrating
by parts $j+5$ times in a largest
frequency coordinate gives an absolutely
summable bound on the other modes of
Poisson summation. This also holds on
a fixed torus by the periodic Fourier
series. The common signs in a scalar
cancel. Thus all terms of positive
tangential order vanish in the cutoff
limit even after the polynomial cost.

For each possible $\nu$ test with
$\chi(y) z^\nu/\nu!$ times a function
equal to one near $z=0$, using a
smooth compactly supported $\chi$
of integral one. Only the normal
derivative $\nu$ survives. Its
zero-tangential-order coefficient
multiplies the lattice sum of $\chi$,
which tends to one. Therefore those
coefficients converge at fixed $d$
and then on the selected periods
by (3). Their limiting values are
independent of the chosen test.
This determines the scalar comparison
modulo integrated total derivatives,
with the precise order (1). One may
recover invariant representatives by
averaging over the finite permutations,
spin lifts and reflections, since
the limiting scalar itself has these
symmetries. There are only finitely
many tensor types here since $m+2b\le8$
for any surviving scalar.

## 4. One prescription on the joint list

Let $u,D$ now be the limits. Equation
(3) gives the minimal scheme on **all**
the low-field words, after both limits,
as the product of scheme 2 with its
labels changed by the partition formula
of Minimal scheme (4). The field part
is given by (2),(4) with the singleton
matrices of Matching. The scalar part
on a block $B$ with $m$ odd inputs
is $(-1)^{m(m-1)/2}D_B$, using (5)
with $\alpha=0$ integrated over $y$.
Here $D_B$ is the source coefficient
in (3). The minus on each collapsed
odd pair in the source substitution
is canceled by its internal reversal
in field order. In particular (4) fixes the only
additional field term even at a collision
of more than two fields. The scalar
coefficients have also been determined
by tests of (3). This determination
does not assert that the two unadjusted
pair counterterms agree.

Extend this same change to scheme 2
on the full joint list. Use the identity
on the other independent generators and
no additional change on a set containing
one of them. Keep total derivatives by
Derivatives (8), pulling their signed
profile derivatives through the formula.
For measured arguments use the full
coefficient with its mixed corrections
and the same retained start $t(N)$.
The construction can be implemented
using (2) on the two low fields and the
scalar difference of (3) in that retained
prescription. One can equivalently use
the limiting coefficients with the
constant-density continuum tests.
For the former assertion terms with a
positive tangential derivative in (5)
still vanish against the other factors
by the same estimate at fixed $d$ and
the joint seminorms of Joint limit §5.
There are no link evaluations in $D$.

Every term in the extension uses a
partition of the original list. Extraction
has the sign of its permutation on odd
labels. Repeating the operation composes
the two partitions by union of their
nested blocks with the product of the
same permutation signs. A pair output
has weight three and two inputs of
total deficiency one, so it changes
neither (1) nor the allowed number of
additional derivatives in any outer
block. A scalar multiplies the product
on the complement. These rules give
compatible restrictions to sublists
and factorization on separated groups.
They do not require a multiplication
of two distributions on a common
unresolved variable. The inverse on
singletons is Matching (6), and at
each higher degree subtract the
proper-partition terms before applying
the singleton inverse. This is a finite
triangular inverse.

The change is equivariant under
reflections and translations by (2),
(3) and their limiting tests. In a
reflected matrix no changed block meets
both strict halves, since their supports
are disjoint. The new form is therefore
the old form evaluated on the changed
linear combinations of words in one
half and their images. The signs are
those of Current signs and Offsets.
This proves positivity on the same
domain, with the same buffers when
auxiliary observations occur.
On pure words of the thirty fields
the identity with scheme 1 holds on
every coincidence diagonal. We have
not compared independently prescribed
contacts with higher fields of scheme
1, nor a mixed functional with all
insertions made at the microscopic
level.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
