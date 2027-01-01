# Which signed cubic directions can remain on the physical quotient?

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Keep the physical hypotheses of
[Three spinors](three-spinors.md) and the finite measurement
of [Cubic row](cubic-row.md). We count the actual invariant
multiplicities, including a direction which is invisible
to rotationally scalar probes in the full AP limit.

Let $U$ denote the physical separated quotient of odd fields
of charge one modulo four through $11/2$ and $U_<$ the
part through $9/2$. Put $E=(1/2,0)$, $V=(1/2,1/2)$,
and $G$ the lifted proper signed axis permutations. We use
$\partial U_<$ for the span of all derivatives of those
lower fields. Then
\[
 \begin{array}{c|cc}
    & G & \operatorname{Spin}(4)\\ \hline
 \dim (E\otimes U)^{\rm inv} & 8 &5\\
 \dim (E\otimes (U/\partial U_<))^{\rm inv} &4 &3\\
 \dim (E\otimes (U/(U_<+\partial U_<)))^{\rm inv} &3 &2 .
 \end{array}                                                        \tag{1}
\]
Thus after removing the lower field and total derivatives
there are exactly **two** continuous scalar directions,
represented by $Y_1,Y_2$ of Three spinors. There is exactly
one further invariant of the grid, in spin $(2,2)$ after
coupling to the current parameter. In particular the three
spinors used for the physical scalar comparison remain
sufficient there. Replacing the grid invariant space by
the continuous ones in the bare row norm estimate would
require additional information.

## 1. The common action and the character count

On the limiting quotient use the rotation group of
[Symmetry §§7–8](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md).
Its restriction to $G$ is the grid action. Indeed
[Cubic rotations §3](../overlap_adjoint_20261205/overlap_cubic_rotations_dec26.md)
gives the agreement on the lower words with
[Older fields](../overlap_adjoint_20261205/overlap_schedule_older_fields_dec26.md).
For higher fields compare the two invariances with one
such insertion and lower words in the exterior. The
profiles and transformed exteriors coincide. These
exteriors separate by the generation argument of
Symmetry §7. This proves the agreement. In particular
total derivatives transform as $V$. All multiplicity
arguments use the complex linear proper action.

For this dimension bound the only representations
$(j,k)$ of $E\otimes U$ with a $G$-fixed vector are
$(0,0)$ and $(2,2)$, with one invariant per copy.
Here is a direct verification. In quaternion coordinates
the group contains independent left and right quaternion
units and the diagonal lifts of the proper signed
permutations on three imaginary axes. They generate
the full group. Indeed the group of independent units
on positions has order $8^2/2=32$, the diagonal group
has order $24$ and their intersection order four,
and the diagonal group normalizes the first. The
resulting $192$ maps preserve the four axes. The
independent central signs remove half-integral spins.
The units remove spin one. In spin two their invariants
are diagonal traceless matrices, with the usual
two-dimensional irreducible permutation action on the
sum-zero plane. In spin three they are spanned by
the harmonic monomial $xyz$, which changes sign
under a quarter turn. The last statement follows by
invariance under the two-sign flips, forcing all three
exponents odd. The largest possible spins are bounded
by $j\le3,k\le2,j+k\le4$ by the letter list in Three
spinors. Thus only the stated possibilities remain,
and the tensor of the two sum-zero planes has exactly
one diagonal invariant.

Spin $(2,2)$ occurs only from the $(3/2,2)$ component
of a positive gluino and a negative curvature with two
derivatives. Indeed the required right spin two needs
both derivatives and $F_-$ in a bilinear. Three negative
gluinos with one derivative can also reach right spin
two but have left spin at most $1/2$ before coupling.
Antisymmetry excludes spin two in the two negative
curvatures of a color triple. The three distributions of
the two derivatives on the bilinear all contribute a
highest-spin copy. There are no lower copies. Together
with the five ordinary spinors this proves the first
row of (1).

## 2. Exact derivative ranks at positive interaction

These ranks use convergence of normalized translations
and the exact commutation of the **physical** translations.
The derivative map is $V\otimes U_<\to U$. On each of
the two relevant outputs the rank refers to multiplicity.
The physical lower bound follows from a nonzero limiting
minor as in Three spinors. An upper bound needs relations
on the finite physical space, since a rank could increase
away from a free limit.

**Output $(3/2,2)$.** There are precisely two source copies.
The only lower type which can reach it is $(1,3/2)$,
from either placement of one derivative on $\lambda_+ F_-$.
For example the negative gluino triple has left spin zero.
Take a highest spin projection, so differentiating the two
sources in the free limit gives respectively the first
two and last two placements of the pair of derivatives,
with nonzero coefficients. They are independent by the
two extreme placements. Hence the physical rank is two
and one copy remains.

**Output $(1/2,0)$.** The possible parent spins are
$(0,1/2)$ and $(1,1/2)$, with total multiplicity five.
For a derivative on $\lambda_+$ paired with $F_+$ both
occur once. A derivative on $F_+$ gives the second
once. A derivative on $\lambda_+$ paired with $F_-$ gives
the second once. The mixed gluino triple gives the last
copy of the second. No other parent occurs. The two
independent free derivatives in Three spinors §1 give
rank at least two.

Consider now the preceding arrow
\[
  \Lambda^2 V\otimes U_{7/2}\ \xrightarrow{\ d_2\ }\
   V\otimes U_<\ \xrightarrow{\ d_1\ }\ U,\qquad
 d_2((u\wedge v)\otimes B)
     =v\otimes\partial_u B-u\otimes\partial_v B .
\]
Use charge one throughout. The composition is zero.
At the target spinor type the first space has three
copies. Its parent types at $7/2$ are
$(1/2,0),(3/2,0),(1/2,1)$, each once. The first two
use a self-dual two-form, the last an anti-self-dual
two-form.

The three images by $d_2$ are independent in the free
limit. To see this evaluate the bilinear on two complex
null momenta with invertible sum $p$, keeping the
spinor output index free. Each helicity wave is given
by its symmetric spinor power. Such evaluations separate
the undifferentiated bilinears since the powers span
the symmetric forms and invertibility is an open dense
condition on the two pairs of momentum spinors.
A derivative contracts the two-form with $p$. This
contraction is injective on each duality separately.
For example in a complex orthonormal frame along the
non-null vector the three time components determine the
three space components by duality. The two dualities
here occur on opposite curvature letters, which can be
tested independently. Thus vanishing of the images
would imply vanishing of the original tensors. This
argument concerns only free jet polynomials at the
limit of the coordinate comparison.

Consequently the physical $d_2$ has rank three at
this type. The exact relation bounds the rank of
$d_1$ by $5-3=2$. This proves equality. These two
images have independent projections modulo the
lower fields by the same limiting minor on the
top graded space. Therefore they do not remove
$Y_0$ in the lower space. All maps commute with
the continuous rotations, so the finite invariant
count follows by the multiplicities of §1. This
proves (1). No assumption that a free conservation
law persists in the interacting theory was used.

## 3. A dichotomy for the measured row

Use the finite space $D$, normalized column $v_N$ and
equation space $\mathcal K_N$ of Cubic row (2)–(7),
with **no** lower fields adjoined to $\mathcal K_N$.
Let $\mathcal B\subset D$ consist of all lower entries
and the span of entries carrying positive profile
derivative order. The row $c_N$ kills $\mathcal B$
at cutoff. Indeed in Columns (6) a positive profile
derivative cannot give zero profile derivatives on
output. The inverse has the same triangular property,
and (3) of Cubic row takes only the zero derivative.
In the quotient by the limiting equations $\mathcal K$,
the image of $\mathcal B$ is precisely the lower
space plus physical derivatives. This follows from
the profile formula of Symmetry §1 and exactness of
invariants by finite group averaging.

Take a common subsequence with $v_N\to v$,
$\mathcal K_N\to\mathcal K$ in the ordered limits.
This uses compactness in a fixed space. For any limit
of the direction one has the following alternatives.

* If $v$ has nonzero projection on $\mathcal K$, the
  norm cost of removing the entire bare cubic coefficient
  on bounded columns is bounded on this selection by
  Cubic row (7).
* Otherwise $v^*$ is a nonzero functional on
  $D/(\mathcal B+\mathcal K)$, a space of dimension
  **three** by (1). It is determined by its values
  on lifts of the two top spinors and the one additional
  grid invariant. At least one such value is nonzero.
  Hence on that fixed lift $|c_N|=M^{3/2+o(1)}$
  along the chosen selection.

There is a useful extra measurement in the second case.
Let $u_*$ be a fixed invariant lift of the grid direction
chosen within the $(3/2,2)$ physical field multiplet
before coupling to $E$. It can be taken with no admixture
of other spins by projecting in the limiting finite
representation and then lifting equivariantly for $G$.
For any fixed row set of Cubic row whose limiting
exteriors are rotationally invariant about the center,
\[
                 J_N u_*\longrightarrow0 .                         \tag{2}
\]
In fact the limiting Ward insertion transforms by the
continuous action on the tensor, and the profiles are
radial. The full functional is invariant and this
tensor is of spin $(2,2)$, which has no invariant
linear functional. The same argument gives the zero
limit on every fixed lift of an equation direction
for arbitrary separated exterior rows. These statements
are about $J_N$, and do not apply to $B_N$ on its own.

If $v^*u_*\ne0$, (2) predicts the single cubic column
beside **all those exteriors** by
\[
      L_N=-\frac{B_N u_*}{c_N u_*}
                  +\frac{o(1)}{\|c_N\|}.                            \tag{3}
\]
In particular substitution in any bounded linear
combination of input columns costs $o(1)$ in the
full reading. In the first alternative a fixed lift
in $\mathcal K$ with nonzero $v^*$ gives the same
calibration. Finally if neither test is available
the normalized cubic response has a nonzero projection
on the two ordinary top spinors. In this last case
(1) does not fix their relative coefficient. Neither
case justifies imposing continuous symmetry on a
fixed-index functional before taking the common limit.
The radial, invariant and integer-charge restrictions
on the exterior used for (3) are simultaneous. No
separation property for this particular list of
exteriors is asserted.

[Tests](test_np_grid_spinors.py) compute the finite
group multiplicities, derivative and curl counts,
and the ranks at non-null total momentum.
