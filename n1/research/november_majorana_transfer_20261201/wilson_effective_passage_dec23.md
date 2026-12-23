# Quantitative passage through a Wilson half step

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18 and D10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the original cylinder](wilson_effective_target_dec23.md)
and [cuts (1)–(5)](wilson_effective_cuts_dec23.md)
at **6a3f8766417a5e62691a37262d7f5c0a08382b7c**.
The qualitative argument is [passage §§2–3](wilson_cylinder_passage_dec22.md).
Here we need the growth under $2N$ repetitions.

## 1. Operators to be passed

Keep $p=2N$ and $G_R=W^\dagger V$ of cuts §2 on the singlets
with static list $R$. For two such lists use a local
intertwining map $A$ between the full spaces with slots,
of definite fermion parity. Its restriction sends singlets to
singlets. Spectator slots can be present on both sides.
Count their dimensions too. We use the following bounds with
a common integer $d\ge N^3$.

* There are at most $d$ static sites and the product of all
  slot dimensions is at most $e^d$.
* $A$ is a sum or integral of terms with sum of absolute
  coefficients at most $e^d$. Each term has a scalar gauge
  kernel, one static matrix of norm at most one, and a product
  of at most $d$ canonical creations or annihilations.
* Each kernel integrates a subset of its spatial bonds against
  probability Haar and acts by multiplication on the others.
  Its polynomial in the old and new fundamental link entries
  and conjugates has supremum at most one and total degree
  at most $d$. Count at most $d$ active bonds per term, including
  every integrated bond. No restriction is placed on the union
  except a common spatial support, with the static sites included.

Such terms have operator norm at most one by Cauchy–Schwarz.
Products obey the added bounds. On a bond integrated in both
factors the intermediate variable is integrated out, on one
integrated in only one factor the intermediate value is one of
the two endpoints. Thus the kernel supremum and degree bounds
multiply and add respectively. Slot dimensions can be counted
with repetitions. Site averaging of a term into an intertwiner
uses the same bonds and sites, since link rotations are linear,
and static rotations are unitary. It preserves the polynomial
bound at each fixed rotation. Expanding rotated canonical
generators costs at most $3^d$ in the sum. We may apply it
term by term whenever their sum is equivariant.

Let $H_R=G_R$ or $G_R^\dagger$ with the same choice for $S$.
For $A:S\to R$ as above, and an accuracy exponent $u\ge d$,
there is a local map $A'$ of the same parity and type with
$$
 \boxed{\displaystyle
 \|A H_S-H_R A'\|_p\le e^{-u}Z_1^{1/p},
 \qquad d'\le C N^4 u\log^2(2+Nu).}                                 \tag{1}
$$
Here $d'$ bounds the new term data and the enlargement of
the common support in graph distance. The construction
commutes with spatial translations and acts as identity on
spectators. The scalar $C$ is independent of $N,m,\beta,L_1$.
There is no volume cost from the union of all the paths.

## 2. Polynomial approximation of the frame change

For $X=W$ or $W^\dagger$, and $w\ge d$, the operator $X^{-1} A X$
can be approximated by a sum $B'$ as in §1 with data and
support enlargement at most $C(\beta d+w)$, such that
$$
 \|X^{-1}AX-B'\|\le e^{-w},\qquad
 \|A-X B' X^{-1}\|\le e^{-w}\quad(X=W^\dagger).                      \tag{2}
$$
The estimates concern the full spaces. To prove them first
fix one kernel with integrated links $J$. Its two arguments
$Y,Y'$ differ only on $J$. Factoring the conjugation gives
$$
 [X(Y)^{-1} A(Y,Y') X(Y)]\,[X(Y)^{-1}X(Y')].
$$
Use the following absolutely convergent expansions. For the
coefficient cost weight each added path of length $l$ by
$e^{\sigma l}$, with fixed $\sigma>0$ so small that
$3e^\sigma/(4-1/2592)<1$. Count a fixed additional unit for
each scalar, local differentiated factor and each elementary
matrix. We can decrease $\sigma$ by a fixed factor throughout.
Also weight each output fermion by a large fixed $C_0$.

Conjugation of a single canonical generator in either direction
has ordinary norm at most $C_0$. To see both this and the
weighted expansion, use $L$ in [balanced rows §1](wilson_joint_odd_blocks_dec14.md).
The triangular exponentials add one linear commutator,
the exterior factor acts by $B_m^{1/2}$ or $B_m^{-1/2}$ and
their transposes. Expand about $(4+m)1$. At order $l$ the
absolute binomial coefficient is at most one, and the sum
of path coefficients before spin and the two color ends
is bounded by $C[3/(4+m)]^l$. Each path is **one** ordered
product of adjoint matrices. Its entry has modulus at most
one, polynomial degree at most $2l$ and at most $l$ active
bonds. Sum only over its end components. Expanding a color
sum separately at every hop is unnecessary. Finite products
with the bounded-range pairing matrix and its adjoint give
a uniform weighted sum per generator. The first bracket
therefore costs at most $e^{Cd}$.

For the second bracket interpolate the changed adjoint
matrices by their linear segments, using the transpose for
the reverse, and interpolate $\log v$ linearly. Write $X_s$
for the interpolated frame, $0\le s\le1$. Its right logarithmic
derivative $X_s^{-1}\partial_s X_s$ is scalar plus quadratic.
The sum of weighted coefficients is at most $C\beta |J|$.
Here are the counts.

1. Only incident magnetic faces enter the scalar difference
   of $\log v$. The determinant derivative is
   $\operatorname{Tr}(B_m^{-1}\partial_s B_m)/2$, a trace
   pinned at one changed bond. The inverse uses the geometric
   series. The derivative of a hop is the difference of the
   two matrices, of norm at most two.
2. With $D=B_m^{-1/2}$ the exterior derivative is the
   creation and annihilation quadratic with matrix
   $D^{-1}\partial_sD$. In the differentiated series select
   a changed bond and one position of it in the path.
   The two unpinned portions have freely summed outer ends.
   Their path coefficients at combined length $l-1$ cost
   at most $C l [3/(4+m)]^{l-1}$ per changed bond, including
   the choice of orientation and the derivative position.
   Indeed count the first portion backwards from the fixed
   bond and the second forwards. The interpolation stays
   contractive. Each product is a polynomial on the actual
   two endpoint fields with the same degree bound as above.
3. The derivative of the pairing exponential contributes the
   derivative of its own quadratic since the terms of the
   same type commute. Conjugate by all factors on its right,
   using the linear substitutions just proved. The same
   product differentiation, in reversed order, applies to
   $W^\dagger$. Normal ordering can add a scalar of bounded
   coefficient, or the original order can be kept.

These counts involve no sum over a free root of a differentiated
path. The integral equation for $X_0^{-1}X_s$ orders $r$ such
derivatives on a simplex of volume $1/r!$. The resulting
weighted sum is at most $\exp(C\beta |J|)$. All quadratics
cost only two output generators each, already included in the
weights. Every path starts at an old site or reaches a changed
bond, so the total added length plus the local factor count
bounds the support enlargement up to a fixed factor.

Discard terms with this total above $D_0$. After the original
coefficient sum, their norm is at most $e^{C\beta d-c D_0}$.
For the second norm in (2), conjugate each fermion by $X(Y)$
and use the reserved $C_0$ per output. There remains
$X(Y)X(Y')^{-1}$. For $X=W^\dagger$ its norm is at most
$e^{C\beta |J|}$ by (3) of cuts applied twice to the two
endpoints, since $X^\dagger X=B$. These are uniform bounds
on the two-variable kernels, sufficient by probability Haar.
Set $D_0=\lceil C_1(\beta d+w)\rceil$ with $C_1$ large.
This gives (2). The number of added bonds, degree, word
length and log coefficient sum obey the asserted bounds.
Site averaging retains both errors by equivariance of $X$.

## 3. The kinetic step

For one term $A$ of §1 with active bonds $I$ and data $d$,
write $P_j$ for the projection of cuts §2 on just $I$.
In the expression
$$
                         V^{-1}A P_j V                              \tag{3}
$$
cancel all other convolution factors. On $I$ the input
label sum is at most $j$ and the output label sum at most
$j+d$. Indeed on multiplying bonds each fundamental entry
raises the label by at most one. On integrating bonds the
output label is bounded by its degree in the output variables.
Use (5) of cuts on this finite range, and $\|V\|\le1$.
The norm of (3) without the original scalar coefficient is
at most $\exp[C\beta |I|+C(j+d)\log(2+j+d)]$.

The kernel of (3) now integrates all bonds in $I$. It
is polynomial of total degree at most $2j+d$ on the two
ends. To bound its supremum, the sum of squared absolute
values of an orthonormal Peter–Weyl basis up to total
label $b$ is constant by translations and equals the
dimension. This dimension is at most
$(b+1)^{3|I|}$ by the one-link multiplicities, including
$b=0$. Bound point evaluation on both ends by the square
roots of these dimensions. Thus the new data are at most
$$
                 C[\beta d+(j+d)\log(2+j+d)] .                      \tag{4}
$$
A term with no active links requires no projection.
Averaging the term before (3) commutes with the projection
and convolution. Only the original active bonds occur.
The bound adds the log of the old coefficient sum when
the calculation is used on many terms.

## 4. Which side to truncate

For $H_S=G_S$ take $X=W^\dagger$ in (2) with $w=C_2 u$.
The error in replacing $A W^\dagger V$ by $W^\dagger B' V$
is at most $e^{-w}\|G_S\|_p$. For each term $B_i$ of $B'$
use (3) with its **own** active list, and sum the results
with their coefficients to form $A'$. The omitted term
in the half step has the form
$$
  [W^\dagger B_i(W^\dagger)^{-1}]\,G_S(1-P_j).
$$
This identity holds also on the full space before restriction.
The bracket has operator norm at most $e^{C\beta d_1}$
for a normalized term with data $d_1=C(\beta d+w)$,
by the same generator and ratio bounds in (2).
The projection commutes with the site action. In (2) of cuts
the number of sites needed for this term is at most
$2d_1+d$. Taking $j=\lceil C_3(\beta d_1+u)\rceil$ pays
the bracket, the sum of coefficients and the Schatten bound
including the factor $e^{C N^2}$, leaving total error
at most $e^{-u}Z_1^{1/p}$ after increasing $C_2,C_3$.
Apply (4) to obtain the claimed size. The truncations may
be made before averaging over site rotations, since each
term keeps its designated bond set under the rotations.

For $H_S=G_S^\dagger$ first project on its kinetic output
using the active list of each term of $A$. The error uses
(2) of cuts on the adjoint side and the original coefficient
sum. Take $j=\lceil C_4(\beta d+u)\rceil$. For the sum $B'$
of (3) with these projections the retained expression is
$$
              V B' W=G_R^\dagger (W^{-1} B' W).
$$
Use (2) on the last factor with $X=W$ and accuracy exponent
at least both $C_5u$ and the bound (4) on $B'$. This costs
the approximation error times $\|G_R\|_p$. The size bound
$C N^4u\log^2(2+Nu)$ in (1) dominates both constructions
since $4\le\beta\le N$. Radii and truncations used here can
be fixed without any dependence on the location of a spectator,
by using its dimension and site bounds only. All identities
preserve the parity of the actual ordered word.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
