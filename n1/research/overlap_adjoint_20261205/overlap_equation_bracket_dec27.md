# Composition and bracket of the measured weight-four equation actions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E12.2 and E15.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input **ad96ea7043d57c2a9822414e51abdbbd4c22d0d7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Words (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Limits §§2–4](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Equations (2), (13), (16)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Null (15), (19)–(21)](overlap_schedule_null_operators_dec26.md)
  **bd745e458279910f444eaa5ad59139a968b680b9**.
* [Incidence (1)–(4)](overlap_variation_incidence_dec27.md)
  **02ede945f88b2757c5fedf9d1f0454448adda994**.
* [Calibration §§1–3](overlap_variation_calibration_dec27.md)
  **360329061f0690f8a7c174d59eeab8ac0d6a1a01**.
* [Deletion (1)–(2)](overlap_variation_deletion_dec27.md)
  **9d55ce21d0122ce06d91e4024b8cc3c24b1a2f38**.
* [Hits (1)–(8)](overlap_marginal_hits_dec27.md)
  **040b0ea1ceb9c61557941c00b36f3505e49a0d6d**.
* [Action (1)–(8)](overlap_marginal_action_dec27.md)
  **66598fccb82da60918af05e0fa2f2da9ce6daeb5**.
* [Positions (1)–(8)](overlap_spin_products_dec27.md)
  **9adcef2af5a04e3fa84145629038c9906ec5acfa**.
* [Strings (1)–(10)](overlap_spin_chains_dec27.md)
  **1afc3ca831fcc8d52d8ede779751cee8d38ebd3f**.
* [Test (4)–(5)](overlap_variation_test_dec27.md)
  **bbac3c67c66feaaab80ab5bd755b87d49e6ec1c9**.

## 1. What is being composed

Use the null fields of Calibration §1 and Action §1 with
their actual representatives $V_N$. Use the same physical
labels $I$, including all coincidences, as in Strings §1.
Keep the selection and the nonsingular tests of Action.
A field $V$ acting on the measurement has a smooth scalar
profile $p$. For $A\subseteq I_4$ write
$$
 \begin{aligned}
 g_V[A]&=2a_r^4 h_N^{-2}C^{-1}\alpha_{d,N}(V;A),\\
 G_V[B]&=\sum_{A\subseteq B}
                R_1[B\setminus A](1,g_V[A]) .                     \tag{1}
 \end{aligned}
$$
These numerical maps depend on $d,N$. In particular keep
the sign from Incidence (3) in $\alpha$ on each nonempty $A$.
By Strings (4) this $G_V$ is exactly Action (3).
In the two successive limits,
$$
  G_V[B]\longrightarrow G_{V,d}[B]\longrightarrow G_{V,\infty}[B].
                                                                    \tag{2}
$$
All fixed multilinear coordinates have this convergence.
The individual $g_V[A]$ have the small power bound of Action
(5). For $A=\varnothing$ one has the additional conclusion
that $g_V[\varnothing]$ has the same limits as
$G_V[\varnothing]$, since the empty linear map in (1)
tends to the identity by Strings (3) and is eventually
invertible. Only this empty inverse is needed below.

The following is an operation on **labeled measurements**.
For one $(V,p)$ sum once over their fermion positions
and over $A\subseteq I_4$. At the chosen position apply
$$
        X \longmapsto (1-D)(p f_A g_V[A])_N X ,                    \tag{3}
$$
keeping the row to its left. Use the completed physical
product on $I\setminus A$. Here $X=\lambda+\chi$.
Equation (3) with its sum is precisely the measured part
of the one-equation insertion by Deletion (2), Incidence
(1), (3) and Action §§1–2. In particular this is an even
operation with coefficient $+1$ at the chosen position
after the source permutation. The summation-by-parts
relations vanish in this operation. The ordered product
on the complement retains its original signs.

For a sequence apply (3) again to the remaining $X$'s,
including those in rows already changed. Hold all numerical
maps, profiles, links, previous matrices and draws fixed.
The physical list is used only to choose disjoint
subsets and restore the complementary product. This gives
a particular **raw iteration** of the measured operations.
We do not differentiate the whole physical density twice.
In particular this iteration has not been identified with
the physical product of several null fields.

Order the operations **as applied**, so that $V$ followed
by $W$ gives a string with $g_V$ on the left and $g_W$
on the right at a common position. Write $w$ for the
resulting ordered string of labels in a given position,
and $p_w$ for the product of their profiles. A label in $w$
is distinguished even when the same null field is used
many times. A placement of all operations on the measured
word is a function from their labels to its positions.
There is one term per placement. In particular there is
no divisor when a position is used repeatedly.

## 2. The raw coefficients at a common position

For arrays of spin matrices on subsets of $I_4$ put
$$
       (P*Q)[B]=\sum_{A\subseteq B}P[A]Q[B\setminus A].            \tag{4}
$$
Use ordinary ordered matrix multiplication here. This
algebra is the matrix algebra over commuting square-zero
source variables for the labels. It is associative by the
ordered disjoint triple sum. Its unit is the identity on
the empty list and zero elsewhere.

For $w=(V_1,\ldots,V_b)$, $b\ge1$, define
$$
 \begin{aligned}
 D_w[B] &=
  \sum_{A_1\sqcup\cdots\sqcup A_b\sqcup J=B}
      R_b[J]\big(1,g_{V_1}[A_1],\ldots,g_{V_b}[A_b]\big),\\
 P_w &= G_{V_1}*\cdots*G_{V_b}.                                   \tag{5}
 \end{aligned}
$$
The notation $D_w$ denotes a numerical array, distinct
from the microscopic kernel $D$. Empty parts of these
ordered partitions are allowed. Both arrays for the empty
string are the unit. Then
$$
 \begin{gathered}
 D_{(V)}=P_{(V)}=G_V,\qquad
 \|D_w[B]\|\le C_{\epsilon,d,w,B}M_{0,N}^{\epsilon}
                                    \quad(\epsilon>0),\\
 \lim_{N\to\infty}\big(D_w[\varnothing]-P_w[\varnothing]\big)=0
                                           \quad(d\ \text{fixed}). \tag{6}
 \end{gathered}
$$
Use (1) for the first assertion, Action (5) with smaller
losses in Strings (3) for the second and the **bounded**
empty inputs of §1 with that same estimate for the last.
No rate for an individual nonempty $g_V[A]$ is assumed
beyond its arbitrary positive power bound.

For a fixed placement let $w_q$ be the string in occupied
position $q$. Its raw iteration is, up to variation error
$C_{\epsilon,s,d}M_{0,N}^{-1/3+\epsilon}$, the following
ordinary measured coefficient from Strings §1,
$$
 \sum_{\substack{B_q\subseteq I_4\\B_q\ \mathrm{pairwise\ disjoint}}}
 P_N\!\left(
   \big(p_{w_q} f_{B_q} D_{w_q}[B_q]\big)_q
          \mathrel{;} I\setminus\bigcup_q B_q\right).               \tag{7}
$$
Indeed fix all the choices $A_i$ in (3). These leave
disjoint choices for the $J_q$ of Strings (2). At position
$q$ the union of its $A_i$ and $J_q$ is $B_q$. Every choice
in (5) on these disjoint $B_q$ occurs exactly once, and
the profiles multiply on the stated diagonal. The products
of the fixed number of numerical inputs still cost less
than any prescribed positive power, proving the asserted
error at the original cutoff. The calculation never commutes a spin matrix through $D$.

**Consequence.** On any placement using each position
at most once the raw terms converge at both stages, with
ordinary measured actions given by (7) and (2). For
$I_4=\varnothing$ this holds on **every placement**, with
ordered products of the empty coefficients. For these
claims use (6), multilinearity in a fixed matrix basis
and Positions (3). This argument also works on lists
with repeated coordinates using the ordered norm of
Positions §3.

## 3. A contact prescription for repeated positions

We now give **one** prescription for the additional contacts
when the same position receives two or more operations.
It uses a single extra row of the same form (3) on each
such string. The prescription has no free observation
parameter. All existing one-equation coefficients and the
raw iteration on $I_4=\varnothing$ will remain unchanged.

Let $m[J]$ be the linear map $u\mapsto R_1[J](1,u)$.
At each fixed $d$ use sufficiently late cutoffs that
$m[\varnothing]^{-1}$ exists and has norm at most two.
Set $c_w[\varnothing]=0$ and for $B\ne\varnothing$ set
$$
 c_w[B]=m[\varnothing]^{-1}\left(
   P_w[B]-D_w[B]-
       \sum_{A\subsetneq B}m[B\setminus A](c_w[A])\right).         \tag{8}
$$
At earlier cutoffs one can use the zero correction.
In (8) the positions of all operations in $w$ and
all labels in the argument $B$ are identified in their
test. The matrices depend only on those slots. They are
multilinear in all the corresponding field inputs by
disjointness and (1), (5). Induction on $|B|$ gives
$\|c_w[B]\|\le C_{\epsilon,d,w,B}M_{0,N}^{\epsilon}$
for every $\epsilon>0$. At each induction step use
smaller exponents in the finitely many products. The
correction for a single operation vanishes identically
by (6).

In each occupied position use the sum of the following
two choices. First one can use the original ordered
string with the choices $A_i$ of §2. Second one can
use **instead of that entire string** the row
$$
                  B_s(1-D)(p_w f_A c_w[A])_N X                    \tag{9}
$$
summed over nonempty $A\subseteq I_4$. In either choice
remove the consumed labels. Across positions allow all
disjoint choices, including simultaneous corrections.
The profile on (9) is a single diagonal test. In particular
there is no term joining two different measured positions.
This is a local correction to the input of $1-D$ in
the same sense as (3). In equation units its multiplier
array would be $h_N^2 C c_w[A]/(2a_r^4)$ by Deletion (2).
Only its measured action is used.

**Theorem 1.** For this prescription, every finite placement
has a limit at fixed $s,d$ in variation, including the
stabilized graph. The subsequent limit on local reads
also exists. In (7) replace $D_{w_q}$ by the ordered
convolution products of the appropriate limiting $G$'s
and use the limiting ordinary spin coefficients of
Positions. This is the result at either stage. The same
statement holds after summing over all placements.

Indeed apply Strings (2) to each choice before combining.
The variation error still has the bound of (7) by the
small power estimates. The disjoint partitions on the
correcting row in (9) give, in place of $D_w[B]$,
$$
 \widetilde D_w[B]=D_w[B]+\sum_{A\subseteq B}m[B\setminus A](c_w[A])
     =\begin{cases}
        P_w[B],&B\ne\varnothing,\\
        D_w[\varnothing],&B=\varnothing .
       \end{cases}                                                  \tag{10}
$$
This is an exact numerical identity at every sufficiently
late cutoff. In particular (8) is the unique choice of (9)
with zero empty term realizing the nonempty identities
in (10). The uniqueness is in these numerical coordinates,
within this form of correction. For each family of disjoint
$B_q$, first make all combinations (10) by multilinearity
of the **single** joint coefficient. Only after this
step use (6) on the empty sets. No slowly vanishing term
has been multiplied by a growing bound. All the matrices
now converge at fixed period. Apply Positions and then
(2) on local tests, expanding in fixed matrix units at
each stage. This proves the theorem. The finite diagonal
derivative costs in Strings and Positions also give the
joint smooth test statement. The proof takes no large-volume
limit of a finite-cutoff error.

## 4. The bracket, including the order at one position

At either limiting stage write $G$ for the corresponding
array in (2). On a word with spin factors $u_q$ and
physical list $I$ define $\partial_{pG}$ by summing over
one position $q$ and $A\subseteq I_4$, replacing $u_q$
by $u_q\,p f_A G[A]$ and removing $A$ from $I$. Keep the
other coefficients unchanged. Choose these arrays consistently
on sublists as in (1). This is an action on formal labeled
observations followed by the limiting pairing of Positions.
It is meaningful even when different formal observations
give the same scalar answer.

By (4), two successive actions in one position give ordered
matrix convolution. Distinct positions have independent
order and use disjoint physical labels. The two sums over
those positions in the commutator cancel term by term by
interchanging the order of the choices. Thus, with the
rightmost operation applied first,
$$
 [\partial_{pG_V},\partial_{qG_W}]
                =\partial_{pq\,(G_W*G_V-G_V*G_W)}.                 \tag{11}
$$
In particular the order in the first product is $W,V$.
When the two profiles or their incidences coincide there
is still just one contribution for a given ordered choice
of subsets. Since (4) is associative, the bracket on the
arrays in (11) satisfies Jacobi. Theorem 1 identifies each
ordered operation in this computation with a limit, also
inside any fixed longer ordered product. Thus the same
Jacobi combination of the corresponding completed limits
vanishes. We have used the prescription for the full string
at each position. We make no assertion that adding (9) at
each intermediate stage of a raw iteration before applying
another operation would give the same finite-cutoff word.

For a pre-existing smooth spin matrix $u_q$ the same
identification holds if the correction (9) also carries
$(u_q)_N$ immediately to the right of $B_s$. Indeed the
frozen maps of Strings (5) satisfy
$$
  R_b[J](u,m_1,\ldots,m_b)=u R_b[J](1,m_1,\ldots,m_b).
$$
At constant $u$ pull its action out on the left passive
index in the starting column. Every transfer of this index
acts by a spin sign and a color matrix. The ordinary
contractions never target it. The reading is linear in
this index, with only the color trace and ordinary-slot
test, and the subtracted raw column has the very same
left action. Induction through the signed splits and
physical hits proves the formula, also for $b=0$. For
varying $u_q$ use the freezing estimates of Strings §§2–3
including this first argument. This supplies the extra
left factor on both terms in (10).

For example, for just one weight-four spectator $i$ the
coefficient in (11) on that label is
$$
 \begin{aligned}
 &G_W[\{i\}]G_V[\varnothing]+G_W[\varnothing]G_V[\{i\}]\\
 &\qquad{}-G_V[\{i\}]G_W[\varnothing]-G_V[\varnothing]G_W[\{i\}].
 \end{aligned}                                                      \tag{12}
$$
All four entries are needed. In the absence of weight-four
labels (11) holds for the original raw iteration. For general
lists the following test distinguishes that assertion from
the conclusion for the completed prescription.

## 5. Testing the uncorrected bracket

Keep $V,W$ and a fixed list $B$ of weight-four field
coordinates. Use every sublist $U\subseteq B$. Define
$$
 Z[U]=D_{(W,V)}[U]-D_{(V,W)}[U]
            -(G_W*G_V-G_V*G_W)[U].                                 \tag{13}
$$
For the raw commutator, terms with different positions
already cancel **at the cutoff**, before any estimates.
Both orders act on the same original complement with
the same disjoint assignments and even signs. Thus the
difference between this commutator and the target action
with the finite arrays of (1) is given by the sum of
ordinary one-position actions of $p q f_U Z[U]$ on
the complementary lists, up to the error of (7).
Here one sums over subsets of the actual weight-four
spectator list. This formula retains every remaining
lower-weight field in the complement.

**Theorem 2.** The following three conditions are equivalent.
Use the selected cutoff limit at each sufficiently large
fixed period followed by the local period limit.

1. The raw commutator converges for each of these sublists,
   arbitrary additional fields below four and the specified
   measurements, for all allowed profiles of $V$, $W$ and
   the spectator fields, with final local answer (11).
2. It converges to that final answer on the $36\cdot2^{|B|}$
   fixed tests described below.
3. The matrices (13) have cutoff limits on every sublist,
   and all those limits tend to zero with the period.

In 1 the fixed-period convergence is in variation. In 2
only scalar convergence is required. If equality to (11)
is also required at each fixed period, strengthen 3 to zero
cutoff limits there. For a family multilinear in the input
fields apply the finite test to fixed bases.

For the tests use the thirty-six entries of Action §3
on each sublist. Append its one physical bilinear partner,
use its masked measured spin pair and give the profiles
of both operations and the sublist labels the constant
value one on the same backward neighborhood. Take the
smooth compact extensions there. The operator test matrix
is $A_{d,N}$ of Test (5). The extra partner has weight
below four and cannot be consumed in (13).

Condition 1 gives 2. For 2 implying 3, subtract the
ordinary action with finite arrays $G_W*G_V-G_V*G_W$,
which has both limits and the target answer by (2)
and Positions. Proceed by increasing size of $U$. The
empty result follows from (6). Subtract also the ordinary
terms of every proper sublist with their actual matrices
$Z$. By induction each of these has a cutoff limit and
zero final limit, using Positions on matrix units on the
complementary product. Denote the remaining test matrix
by $J_{d,N}$. By (7) and (13),
$$
             J_{d,N}= A_{d,N}\, n(Z[U])+O_{s,d}(M_{0,N}^{-1/4}),    \tag{14}
$$
where $n$ is the induced infinitesimal action on alternating
pairs of spin slots. Indeed on the final term all $U$ have
been consumed. The matrix is constant on the backward
neighborhood, commutes with the columns and leaves the mask
unchanged. Summing over the two measured positions therefore
gives the alternating action exactly as in Action (7).
This calculation uses the full summation over positions.
By Test (5) the inverses converge first to $A_d^{-1}$
and then to $A_\infty^{-1}$. Apply these in order to (14)
and use the fixed linear recovery formulas Action (8).
This proves 3. Conversely expand (13) on a fixed matrix
basis for arbitrary prescribed measurements. Under 3
each ordinary coefficient converges in variation at fixed
period and has zero final difference on local tests.
The error tends to zero at fixed period, giving 1.
Keeping the same argument at each fixed period proves the
strengthened assertion.

This identifies exactly which further limits the raw
two-operation question requires. We have not shown these
limits vanish for general nonempty $U$. The additional
prescription (8) is a construction on the measured
positions only. No closure of the spin arrays inside the
original space of physical null fields, action on a quotient
by zero correlations, simultaneous gauge or supersymmetry
identity, or full source renormalization is asserted.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
