# A fixed Euclidean Wick exclusion on the fitted regulators and through both limits

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D05 and D11.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November estimates of §§7–16 and 118–120 used
in the common schedule, in particular Proposition 118.6
and Lemma 118.7 on pp. 954–955, and the cited adjoint
inputs. Use the massless SU(2) adjoint Majorana overlap,
periodic fundamental links, antiperiodic spin in all four
directions, zero angle with trivial imposed center, all
saturated terms and the original single vacuum denominator.
Take the cutoff limit at fixed period before the selected
period limit at the same physical scale.

* [Selection §§1–2, (1)–(3)](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.
* [Matching §§1–3, (1)–(2), (6)–(7)](overlap_current_comparison_matching_dec26.md)
  **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**.
* [Contacts §4](overlap_current_comparison_contacts_dec26.md)
  **4672fd94a4703353106bbe6690ebfc8e80f1a6c3**.
* [Running Lemma 1, (1), (14)–(22)](overlap_running_witness_dec25.md)
  **fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**.
* [Two distances §§1–4, (1)–(10)](overlap_sector_wick_dec26.md)
  **ed1e798e85039aa4c4c5c7c817cae317abfabea9**.
* [Review of Two distances, Wick comparison](overlap_sector_D12_scope_dec26.md)
  **e1e0560f4585ee5ce41ea0ea5a8b46d1ebc2a14e**.
* [Profiles §§1–4, (1)–(7)](overlap_joint_covariance_profiles_dec27.md)
  **1982c3ad644e650e1b701e968ecf4503700de1a2**.
* [Four signs §§1 and 4, (2)](overlap_antiperiodic_hierarchy_dec25.md)
  **d952bce1348f10fc89a440d6ccea41c82a26e0b8**.
* [States §§1–3, (1)–(3)](overlap_antiperiodic_states_dec25.md)
  **29703740ecaae04097e2ee4d223ae7b8436f0ae7**.
* [Translations §§3–4, (7)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Data §§1–4, (1)–(5)](overlap_joint_covariance_data_dec27.md)
  **efae74d7d14096fb82149bdeb433fd558727ba3b**.
* [Unit-period margin §§2–3, (3)–(5)](overlap_spectrum_margin_dec25.md)
  **0a41a5374786c6c27e6ff1e46e4547043abb2e9c**.
* [Profiles review, joint-test condition](overlap_joint_covariance_profiles_review_dec27.md)
  **2ab6065e4aceafc5fd5d8972240aec1d7382bc0c**.

## 1. One choice of physical fields and separated tests

Assume Selection, the running estimates
including their large inverse-coupling
threshold, and the common choices of Data.
Take the mass and axial singlets
$\mathsf M_+,\mathsf M_-,\mathsf A_\mu$
of Running (16), in that order with $\mu$
running over the four axes. For the raw
directions $v_\pm,v_\mu$ of Running (1)
the inputs to Matching (2) are precisely
$$
       \mathsf G_\infty v_+,\quad
       \mathsf G_\infty v_-,\quad v_\mu .
$$
Here $\mathsf G_\infty$ is the fixed
invertible limit in Running (15) of
the charged transport divided by its
mass eigenvalue. It is real and
commutes with the exchange of the
two directions by Running Lemma 1.
Use this one matrix even on each
retained cube, with the axial mean
removed as in (16) in the limit.
Single-field scalar additions do
not affect the connected pairs.
These are six numerical columns
in the joint hierarchy.
They have the fixed physical length $a_0$
of the original integration. No fit to the
two-point functions below is made.

We give a D05 test with a margin for all
large selected periods and then all
sufficiently fine retained cutoffs at
each such period. It uses the original
four positions of Two distances (4)
on a diagonal direction and smooth
measurements instead of a real-time
spectrum condition. Every comparison is
with one Gaussian adjoint Majorana field
in the given color pairing, Wick ordered
in the specified local generators. The
gauge field in a joint Gaussian comparison
cannot change the prediction on this
sublist. At weight three the specified
microscopic stencil contains just two
undifferentiated gluino slots contracted
in color, by Matching §1. A single
curvature or derivative of a curvature
has no invariant adjoint linear functional.
There is no even, lower positive weight
singlet to differentiate to this weight.
In particular the comparison is fixed
by the fields themselves, independently
of a choice of gauge coupling in the
Gaussian theory.

On one common regulator the numerical
substitution from Matching is
$U_{d,N}=(C^2)^{-1}C^1$ in its notation.
It intertwines the signed rotations,
reflections and charge, and the limit
$U$ and its inverse exist on the chosen
sequence by Matching (6)–(7). We always
evaluate the changed fields in the common
retained prescription. On separated pairs
Contacts §4 has no block joining the two
positions. Matching (7) then gives **the
same** four-space pair distributions as
in Running, also after subtracting the
means. Scalar grid terms on singletons
drop out of the connected pairing.
Equality on products implies equality
on separated joint tests by distributional
continuity. The bounded matrices can be
taken through both limits by Data §2.

Let $\mathsf W$ be the connected matrix
of these fields. The cutoff limits at
each retained period and their limit on
four-space satisfy Profiles §1 for compact
regions inside the lift. Indeed use
Translations §§3–4, including (9) at
fixed period. For a coordinate plane
at zero translate the entire experiment
to the grid plane by its normal
displacement as in (10) there. In the
cube retain positive distance also from
the other plane half a period away.
Translation invariance at fixed period
follows from the argument after (7)
there. The six fields are even, so seam
signs cancel on translating their two
slots together. The same reflection
acts in both prescriptions. It exchanges
the two mass directions and preserves
the axial block by Four signs §4,
States §3 and Running Lemma 1. The
connected form is obtained by subtracting
the mean times the constant.

## 2. The two scales without a real-time input

Use $D_r$ of Two distances §2 with diagonal
entries $\log(1/r)$ twice and one four
times. All lengths in this test use the
original physical units. For $0<r<1$
consider the distribution
$$
             r^6D_r\mathsf W(rx,ry)D_r .                            \tag{1}
$$
The real label multiplier commutes with
all four reflections. On a joint profile
$F$ this expression means $r^{-2}$ times
the connected pairing at $F_r$ of Running
(18), with the two multipliers. Its limit
in four-space on separated compact tests
in the open unit ball is the density of
Two distances (5). Here is the extension
to the particular joint tests needed in
Profiles (4).

On each product of disjoint compact
boxes, use Running (19)–(22) and the
vanishing mixed entries in the proof of
Two distances Lemma 1. Equivalently
the mixed mass and axial entries vanish
by charge in the original vacuum
mixture. The constant means after
centering contribute zero to (1) in
the limit since $r^6\log^2(1/r)\to0$.
In particular along $r=a_q=a_0L^{-q}$
we have convergence on **every** smooth
product of that support. To spell out
the uniform bound, take the two Fréchet
spaces of smooth functions supported on
the fixed boxes. For each fixed $f$ in
the first space, boundedness of the
pairings on each $g$ and uniform
boundedness on the second space give
a bound $k\|g\|_{C^k}$ for some positive
integer $k$ depending on $f$. For each
$k$ the set of such $f$ is closed, convex
and balanced. Their union is the first
space. By Baire one has interior, so
its difference set contains a
neighborhood of zero. By homogeneity
all pairings are bounded by
$C\|f\|_{C^l}\|g\|_{C^k}$ for fixed
$l,k,C$. Here the functionals include
all levels under consideration. Expand
a joint test by a rapidly decreasing
Fourier series with cutoffs on slightly
larger disjoint boxes. The product bound
permits summation under the limit. A
finite partition covers any compact
separated support, including the shifted
tests of Profiles (4). No conclusion
for a component from just a countable
list is needed.

Consequently Profiles (7) applies along
these levels in four-space. Write
$\mathsf W(t)=\mathsf W(0,tu)$ here,
with $u=(1,1,1,1)/2$ as in Profiles.
By translation to the central pair,
$$
    \lim_{q\to\infty} r^6D_r\mathsf W(r)D_r=
    \begin{pmatrix}
     \mathfrak b\begin{pmatrix}0&1\\1&0\end{pmatrix}&0\\
     0&\mathfrak a(2uu^T-1)
    \end{pmatrix},\qquad r=a_q .                                  \tag{2}
$$
The lower block is in orthonormal
Euclidean coordinates. Both constants
are strictly positive by Running (22).
The limit is invertible since the
square of $2uu^T-1$ is one. Exchanging
the even entries transposes the matrix
at negative separation. Also at **each
fixed** positive scale used in (2) the
central entries of the continuum cubes
converge to those of four-space, by
Data, Profiles (4) and (7). Positivity
or a continuous density at nonzero
lattice spacing is unnecessary.

## 3. The complete Wick identity, including singular inputs

For $r=a_q$ and $s=a_{2q}<r$ use the
points $x_1=0,\ y_1=su,\ x_2=(r+s)u,\
y_2=ru$. Denote the four connected pair
matrices in the cyclic order of Two
distances (4) by
$$
  A=\mathsf W(x_1,y_1),\quad B=\mathsf W(x_2,y_1),\quad
  C=\mathsf W(x_2,y_2),\quad D=\mathsf W(x_1,y_2).
$$
Here $D$ without a subscript is the
last matrix. Allow every spin covariance
$S(x,y)$ in Two distances §1, even
without spin symmetry, and every
numerical mixing $Z(x)$ there, with
scalar additions. Each interpoint
contraction uses the supplied color
metric by invariance and irreducibility
of the adjoint. For ordered spin pairs
the internal contraction cancels the
two means. The crossing has minus sign
and the other pairing plus sign, so
the prediction at each pair is exactly
$$
                -3Z(x)(\wedge^2 S(x,y))Z(y)^T .                    \tag{3}
$$
The factor three is the common color
trace. In particular the two-point
data of the elementary field may be
fixed independently in any way. No
choice of them is inferred from the
six measured correlations.

Write $\operatorname{adj}$ for the
classical adjugate, and form
$$
   T=A\operatorname{adj}(B)C\operatorname{adj}(D),\qquad
   P=(\det T)^2(\operatorname{tr}T)^3
                   -(\operatorname{tr}\operatorname{adj}T)^3 .     \tag{4}
$$
For invertible factors $T$ is a scalar
times $AB^{-1}CD^{-1}$, hence by (3)
conjugate to a scalar times an exterior
square. The volume pairing on two-forms
gives $\mathsf w(T)=0$ by Two distances
(2). Then $P=(\det T)^2\mathsf w(T)=0$.
The expression after (3) is a polynomial
in the four independent spin matrices
and the four vertex matrices. It vanishes
on their open invertible locus, hence
identically, including all singular
cases. The statement applies also to
locally integrable Wick readings given
almost everywhere on separated pairs.
If the measured matrix satisfies Profiles,
it is continuous near each required pair
by translations, exchange and that lemma.
Each exceptional pair set lifts to a null
set of quadruples by Fubini. Pass to the
central quadruple by continuity of (4).

For the actual functional, conjugate
$(s/r)^{12}AB^{-1}CD^{-1}$ by $D_r$.
By (2) each ratio with its factor
$(s/r)^6$ tends after conjugation to
the diagonal with entries $1/4,1/4$
and four ones. Indeed the two factors
$D_rD_s^{-1}$ tend to $1/2$ on the
mass block and one on the other block.
The second ratio uses the transposes.
Therefore Two distances (2) on the
scaled cycle has limit
$$
       (2b+4)^3-b^2(2/b+4)^3
              =8(b-1)^3(b+1)/b=-57375/512,\qquad b=1/16.           \tag{5}
$$
All four matrices are invertible for
large $q$. Since $\mathsf w$ is homogeneous
of degree three, (4) is nonzero at **one
fixed** such $q$ and remains nonzero at
all sufficiently large retained continuum
periods by §2.

## 4. A finite continuous test with the same margin

Fix that $q$. In the space of four
six-by-six matrices with the maximum
absolute entry norm, take the distance
to the closed nonempty zero set of (4).
Call this distance function $d_P$. It
is one-Lipschitz and is strictly positive
at the actual four-space tuple.

Use the unscaled physical connected
densities in the charts of scale $s,r$,
that is, pull back the pair distribution
by each dilation with its Jacobian in
the test. Center the charts by translation,
using also transpose for negative gaps.
Apply Profiles to those pullbacks, with
no $D_r$ or amplitude multiplier. Let
$Y_J$ be the resulting tuple of Fourier
sums through $M=J$, and $E_J$ the shell
sum in Profiles (7) times the larger
of the two absolute readings (4) of
Profiles. Set
$$
              \max\{0,d_P(Y_J)-E_J\}.                               \tag{6}
$$
This is continuous in a finite list of
separated smooth measurements and
one-point means. Use the constant means
read on fixed unit-integral profiles,
and the finite joint profiles in (4)
of Profiles. For finite cutoff data use
the very same formula on these numbers,
even when a bound on the point values
has no meaning. No products of
distributions on diagonals occur.

For every Wick comparison (3) satisfying
the measured Euclidean conditions of
Profiles, (6) is zero by (4) here and
Profiles (7). The numerical reflection
matrices are the specified ones on the
six measured fields. This includes
comparisons on continuum cubes having
the required local charts. At the
four-space tuple the error tends to
zero and $Y_J$ tends to the tuple.
Fix $J$ large enough for (6) to have
value $\eta>0$. By joint convergence
of this finite list and continuity,
its value is greater than $\eta/2$
on all sufficiently large retained
continuum cubes and greater than
$\eta/4$ on every sufficiently fine
retained regulator at each such period.
The cutoff onset is allowed to depend
on the period. The lengths, labels,
profiles and $J$ remain fixed.

This proves preservation of **this**
D05 interaction test in the D10 procedure.
The estimate does not show persistence of
the separate Unit-period margin (5).
That bound pays for the whole torus.
No claim about mixtures of different Wick
laws, extra species, nonlocal replacements
of the six stencils, or a positive mass
gap follows. The point identity alone
does not imply a common finite resolution
for comparison data lacking the Euclidean
bounds of Profiles.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
