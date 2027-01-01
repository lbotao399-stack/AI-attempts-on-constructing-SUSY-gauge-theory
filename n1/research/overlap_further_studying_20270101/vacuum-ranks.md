# Three lifting ranks from ordinary vacuum matrices

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Assume the physical conditions of
[Mass Ward recovery](mass-ward-recovery.md), and for identifying
the three ranks use the supplied filtered reduction and
[Physical, Corollary 8 and Theorem 9](../overlap_quantum_supercharge_rigidity_20261229/physical.md)
with their hypotheses. We use its choice of charge and weight.
These are tests on the original separated field correlations
on the massless AP selection. There is no extrapolation in a
gluino mass.

We give a vacuum matrix whose entries are **linear** in unvaried
readings with fixed field coefficients. Its numerical rank on
exact limits decides each of the three arrows. Its small positive
singular values count every order of lifting on a cut. Only a
fixed low calibration block is replicated as the cut grows.
No current shell, mass product, topological density, prescribed
normalization of $Q$, or high-spin decomposition is needed for
the three tests. The matrix involves actual high single fields.
The test requires the physical values, not just convergence
to their leading short-distance terms.

## 1. Low columns

Fix a late thin level with $M=a_0/a_l$ and the coordinates of
Mass Ward recovery. Use a nonzero trial image of the active mass
and zero for the other, with the required physical spinor component.
This chooses the odd matrix $D$ up to one common nonzero multiple.
The common multiple will cancel in the ranks below.

One can specify this direction by the grid on dimension $7/2$.
For the undotted charge the active mass has charge two and
the spinor has charge one modulo four, in the axial convention
of [Four charges](four-charges.md). The available fields are
$F_+ X_+$ and $F_- X_+$ with the color pairing. Couple the
plus spinor parameter to $X_+$ first. Their tensor is the
scalar plus spin one. Coupling with the curvature gives
\[
             (1,0),\ (0,0),\ (1,0),\ (2,0),\
                         (0,1),\ (1,1).
\]
Only the displayed scalar has a fixed vector for the lifted
proper signed permutations. Indeed the independent quaternion
units remove spin one on either side, and the remaining diagonal
traceless quadrupole in spin two has no invariant under all
axis permutations, as in [Spinor quotient §1](spinor-quotient.md).
There is no lower field of this parity, nor a free equation
here. Thus the grid intertwiner in a symmetry-adapted basis
fixes the same line as the physical spinor. Use the mirror
for the dotted charge. This uses the agreement of the two
rotation actions and the identified mass lines. Arbitrary
independent fits without the actions would not suffice.

Give that intertwiner fixed unit size in thin coordinates.
The ratio of this normalization to the one in
[Charge scales §3](charge-scales.md) and its reciprocal
are $M^{o(1)}$. Indeed the active physical mass and its
nonzero spinor image have weights three and $7/2$, with
no lower admixtures. Apply (2) there and the charge factor
$M^{-1/2}$. For exact ranks no estimate of this ratio is
needed.

Take the low unknowns $x_1,\dots,x_p$ to be the entries of
$D H$ through dimension four for all 24 $H$, and $D T$ through
five for the one odd $T$ of Mass Ward recovery. Use a compatible
thin basis. Use only its first two lists in (1), collecting
the terms from the two prescribed mass images into $b$:
\[
                              W x=b .                               \tag{1}
\]
The first two elimination arguments give full column rank
for a finite list, with bounded entries and bounded left
inverse at late levels. In particular $p$ and the maximal
word size sixteen are independent of the subsequent cut.
No column of a supercharge on a high field is in this system.

## 2. One augmented matrix

Let $U_a$ be all centered odd fields through dimension $a$.
Take all centered even target fields through $A+1/2$, $A\ge a$,
including the subspace $V_b$ through integer dimension $b$.
Use the analogous exchanged parities for even sources. Omitting
the unit is harmless since the output mean vanishes. Let $P$
read the target on the fixed third list of Mass Ward recovery.
Use the same profile in each place when changing its field.
Thus $P$ is an ordinary separated matrix with bounded norm
and bounded left inverse. At one row the profile for the
input may differ from that at another. Take $L_a=\dim U_a$.

In (1) of Mass Ward recovery leave only the variation of
the first place on the left, with an input from $U_a$.
The external terms have the graded signs of that formula
and an additional minus sign on moving to the right. Write
\[
              P D|_{U_a}=B_0+\sum_{j=1}^p x_j B_j.                 \tag{2}
\]
Here $B_0$ contains all terms from mass variations and $B_j$
is the coefficient of the $j$-th unknown among the other
external variations. These are rectangular matrices on the
same rows as $P$. Let $C_b=P|_{V_b}$ in the chosen bases.
Form
\[
 \mathcal H(a,b)=
 \begin{pmatrix}
      W\otimes 1_{L_a} & -b_{\rm low}\otimes 1_{L_a} & 0\\
      B_1\ \cdots\ B_p & B_0 & C_b
 \end{pmatrix},\qquad b_{\rm low}=b\text{ of (1)}.                  \tag{3}
\]
The subscript distinguishes the low vector from the dimension
cut. All blocks are built from ordinary unvaried expectations.
Even the entries on the right of (1) are ordinary readings,
using an explicit spinor as the substitute field.
For no quotient columns use $V_b=0$. Then
\[
 \boxed{\quad
 R(a,b)=\operatorname{rank}\mathcal H(a,b)-pL_a-\dim V_b
       =\dim (D U_a+V_b)/V_b .\quad}                                \tag{4}
\]
Add the first $p$ column groups times $x_j$ to the next one.
Its top becomes zero and its bottom becomes (2). The first
groups have independent top columns. Since $P$ is injective,
subtracting the last dimension gives (4).

## 3. Dimension alone for the three questions

Define
\[
        m(a,u)=R(a,u-1)-R(a,u)-R(a-1,u-1)+R(a-1,u).              \tag{5}
\]
All four ranks may use one common target and one low block.
At every sufficiently late level **on exact physical readings**
we have the following table.

| $a$ | $u$ | physical arrow counted by $m(a,u)$ |
|---:|---:|---|
| $25/2$ | $7$ | $(10,5)\longrightarrow(6,2)$ |
| $33/2$ | $11$ | $(14,5)\longrightarrow(10,2)$ |
| $39/2$ | $14$ | $(16,7)\longrightarrow(12,4)$ |

Each answer is zero or one. Use $A=39/2$, hence a maximum of
33 places for the full list ($k=13$). This is a bound on
insertions, with no small bound on the number of rows.

To prove the table, decompose first in the proof only by
the weight of the charge axis, other spin and discrete charge.
The map lowers the first weight by $1/2$, preserves the other
spin and shifts the discrete charge by a fixed amount. Hence
the ranks in (4) add across the decomposition. The two
differences in (5) count elementary pairs starting at exactly
$a$ and ending at exactly $u$, by the two image filtrations
in [Lift ranks §3](lift-ranks.md). This also proves independence
of a common scalar multiplying $D$. The drop $a+1/2-u$ is
six in each case. Consequently no same-filtration cancellation
contributes, and the relevant target must survive to the
diagonal cohomology. There $u=N+r/2$ with $r\ge0$. All possible
targets have $N\le14$, so the supplied table through sixteen
is exhaustive on the target side without any cutoff in spin.
At each of $7,11,14$ it gives a single scalar. A drop six
fixes the source at $(N+4,r+3)$, also in the supplied table.
This proves the claimed identification. It does not require
the dimensions of the diagonal cohomology at all **source**
grades allowed by the engineering cut.

The formula applies without assuming a nonzero chiral square
or a nonzero dimension-fourteen product. It separates the two
weight-four questions without using their possible equality.

## 4. Small singular values of the unvaried measurements

Use (3) with the last column group **absent** and denote
the resulting matrix by $H_a$. Take any fixed input cut,
including the even version if desired. If additional spin
restrictions are made, take the columns and row maps on
the indicated spaces. For the full dimension cut they need
no such projections.

There are $p L_a$ extra zero-drop singular values in $H_a$.
Precisely, besides those values its positive singular values
have exactly the exponents of $D|_{U_a}$, with multiplicity,
where an exponent $\delta$ means $M^{-\delta+o(1)}$.
Indeed the column change of §2 and its inverse cost $O(1)$
since $x$ is bounded by the low inverse on bounded entries.
After it, use a bounded row shear subtracting
\[
            [B_1\ \cdots\ B_p]\,(W^\dagger\otimes 1_{L_a})
\]
times the top rows from the bottom, with $W^\dagger$ the
left pseudoinverse. Its inverse is equally bounded. The
remaining rectangular diagonal blocks are $W\otimes 1_{L_a}$
and $P D|_{U_a}$. The ordinary target map is bounded with
bounded left inverse. The singular value comparison follows
in both directions by the min-max principle.

Apply Charge scales (3) on the finitely many symmetry blocks.
A dimension cut on each fixed weight is a filtration cut.
All positive drops after cancellation have length $6s$.
There is no need to know the exact zero-drop multiplicity.
For $s\ge1$, $0<\delta<6$, put
\[
 N_s(a)=\lim_{l\to\infty}
   \left(\#\{\sigma(H_a)>M^{-6s-\delta}\}
                -\#\{\sigma(H_a)>M^{-6s+\delta}\}\right).          \tag{6}
\]
Then $N_s(a)-N_s(a-1)$ is the number of pairs of order
$s$ starting at dimension $a$. In particular use $s=1$
at the three source dimensions in the table. The large
extra block cancels before taking the difference of cuts.
The counts are eventually constant. This argument counts
all positive drops of the **full** differential, including
the subtractions from intervening orders. Bare index
sectors of the readings in (3) must still be kept distinct
as in [Signed charge](signed-charge.md).

Each count in (6) is unchanged eventually under errors in
$H_a$ of operator norm $o(M^{-6s-\delta})$. At finite levels
one can instead certify an interval for the two counts from
the error and the distances to the two thresholds. A measured
matrix with error at most $e$ gives a lower count above
the threshold plus $e$, and an upper count above the threshold
minus $e$ when nonnegative, or the full smaller dimension
otherwise. A bound for the assembled error is
\[
      \|[\delta W\ -\delta b_{\rm low}]\|
           +\|[\delta B_1\ \cdots\ \delta B_p\ \delta B_0]\|.
\]
There is no factor $L_a$ from the repeated low matrix, by
the tensor norm. The [rational implementation](vacuum_ranks.py)
takes real and optional imaginary parts with these two error
bounds. Its [tests](test_np_vacuum_ranks.py) use synthetic
Ward data. There is no certified error bound for actual
trajectory measurements here. A finite interval for (6)
at one level is not a certificate that the limiting counts
have been reached.
