# A fixed exterior shell and one local field of arbitrary dimension

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08, D09, E12.2, E14.2, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **8fe34ccf818e7750409273e3bd343a27caa83c1f**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Proposition 118.6 and Lemma 118.7 on pp. 954–955
for the order and support of the two insertions. Keep
the hypotheses of the adjoint estimates below.

* [Generation (2)–(20)](overlap_schedule_generation_dec26.md)
  **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.
* [Short (1)–(4), (8)–(11)](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Columns (2)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products (3)–(7)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Limits §§1–4, (1)–(8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Reflection §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Translations §§1–3](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Common §§1–2](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Step §§1–2](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Lower generation §5](overlap_cubic_generation_dec26.md)
  **24f73b8d3d96abf7bcd961073323e04b9f25583e**.

## 1. The two orders for the pair

Take the four-space functional of Short §1 on
the common massless adjoint Majorana overlap
trajectory with four antiperiodic axes, periodic
SU(2) links, trivial center background and all
saturated coefficients in the same vacuum units.
Use interior levels $q$, spacing $a_q$, and
$P_q,M_{i,q},\epsilon=1/100$ of Generation §2.
A factor $P_q^C$ is allowed with a fixed
exponent depending on the field dimensions
and number of tests. It is at most
$C_\delta M_{0,q}^\delta$ for every $\delta>0$
by its formula in that section.

For a fixed shape $\varphi$ put
$\varphi_z(x)=\varphi((x-z)/a_q)$ at a center
$z$ in four-space. Use the single fields
$O^{[q]}(V;\varphi_z)$ of Short (3)–(4),
with coefficients in the $a_q$ units there.
Use a bar for subtraction of the expectation
in this four-space functional. The centered
field is unchanged by any scalar correction
to a single field. Let
$$
 A_{i,z}=\overline O^{[q]}(V_i;\varphi_{i,z}),
 \qquad |V_i|\le 1,\qquad i=1,2 .
$$
The first profile is supported in a fixed shell
and the second in its interior with a positive
relative margin. These shapes are smooth compact
functions. We will also use shapes
$\psi_2,\psi_{12}$ of integral one strictly
inside the shell. Choose the support of
$\psi_2$ disjoint from that of $\varphi_2$,
which is possible with the margins just stated.
The last shape can be chosen in the same interior.
All the shapes lie in a fixed bounded ball.

Let $w$ be the top dimension of $V_2$, including
all derivatives, and $\varpi$ the top output
dimension. We use two cases.
$$
\begin{array}{c|c|c|c}
 \text{first top}&\text{second top}&
       \text{first lowest dimension } w_0&\varpi\\ \hline
 7/2&w\ge9/2&7/2&w+1/2\\
 4&w\ge5&3&w
\end{array}                                                        \tag{1}
$$
All larger dimensions in the table range over
both possible parities of the second field.

There is a centered single field $D_{2,z}$ of
the second parity with top at most $w-1$ and
profile $\psi_{2,z}$. It is linear in $V_2$
and can be chosen **independently of the first
field, its shape and its components**. There
is a finite sum $B_z$ of centered single fields
of the output parity with top at most $\varpi$.
In $O^{[q]}$ coordinates all coefficients in
$D_{2,z}$ and $B_z$ are bounded by $P_q^C$,
independent of $z$ and the exterior word.
The sum uses only a fixed finite list of shapes,
independent of $q$. For any separated exterior
word $W$ a fixed positive distance from the center,
write
$\omega^{\rm c}(X;W)=\omega(XW)-\omega(X)\omega(W)$.
We prove
$$
 \boxed{\left|\omega^{\rm c}\big(
       A_{1,z}(A_{2,z}-D_{2,z})-B_z\,\big;W\big)\right|
   \le C_W P_q^C M_{0,q}^{-\varpi-1+7\epsilon/2}.}                 \tag{2}
$$
Uniformity holds over compact ranges of centers
with that margin. The coefficients of $B_z$
may be chosen bilinear for each fixed pair
of shapes. A common finite collection of input
shapes and orders is allowed.

## 2. Keeping the exterior field unchanged

First take $z=o=0$ on the level $q$ lattice.
Use the scalars of Products for the uncentered
fields in this section. Keep the reflection
plane on a level-zero link plane far enough
below the origin. Use the uncentered inputs
$U_i=O^{[q]}(V_i;\varphi_{i,o})$.
By Short (8)–(9) each is a finite linear
combination of the thin fields of Generation (3).
Indeed apply $E_q^{-1}$ to $V_i$ in its
whole filtered space. A coordinate with
multi-index $\gamma$ then uses
$a_q^{|\gamma|}\partial^\gamma\varphi_{i,o}$
which is exactly the scaled shape
$(\partial^\gamma\varphi_i)_o$. All such
terms cost $P_q^C$ in total. This step does
not assume that the field of highest input
dimension has no lower coordinates in the
thin basis.

In Generation (4) use the same assignment
to the single root for every summand.
Choose
$$
   \varpi_1=w_0-1,\qquad \varpi_2=w-1,\qquad
   \varpi_{12}=\varpi,\qquad
   \theta_1=w_0-\epsilon,\quad
   \theta_2=w-\epsilon,\quad
   \theta_{12}=\varpi+1-3\epsilon .                                 \tag{3}
$$
The first tuning space is zero. In particular
a stress field can have a bilinear component
and **no part of that component is subtracted**
from the first field. For the second use
Generation Lemma 3 on the sum defining $U_2$
with its one profile $\psi_2$ and order
$\varpi_2$. Its forcing in (4) of Generation
is zero. Denote the resulting subtraction
by $D=O(d_2,\psi_2)_o$, using (3) of Generation.
It costs $|d_2|\le P_q^C$ and depends on the
second input alone. By the filtration of $E_q$
it has top at most $w-1$. In particular this
is an application of the inverse in Lemma 3,
not an assertion that the free lower part of
each summand is zero.

For the arrays of $U_1$ and $U_2-D$ at $s\le q$
we obtain, respectively, from Lemma 1 there
$$
             P_q^C M_{s,q}^{-\theta_1},\qquad
             P_q^C M_{s,q}^{-\theta_2}                              \tag{4}
$$
as norm bounds. For the first entry with empty
tuning space this is precisely its lowest
dimension estimate. In both rows of (1)
$$
     \theta_1+\theta_2-\theta_{12}=2+\epsilon .
$$
Hence the forcing of the pair in Generation (4)
is at most $P_q^C M_{s,q}^{-\theta_{12}}$.
Here the two bounds at $s+1$ instead of $s$
cost $L_{s+1}^{\theta_1+\theta_2}$, absorbed
in $P_q^C$ by Short (1) and the schedule.
At $q$ the bound on the paired input is $P_q^C$
by Short Lemma 1 and reanchoring in Generation
§3. The support margin applies also to $D$.
Use Generation Lemma 3 again, now on the pair
with $\psi_{12}$ and $\varpi$. Its subtraction
is $F=O(d_{12},\psi_{12})_o$, with
$|d_{12}|\le P_q^C$. Lemma 1 gives
$P_q^C M_{s,q}^{-\theta_{12}}$ below $q$.
In field order this is the tuning in
$$
                        X_o=U_1(U_2-D)-F-N_{12},                    \tag{5}
$$
where $N_{12}$ is the extracted pair scalar.
The order is Generation (14) for two labels.
Equivalently one can tune in source order,
multiplying the whole paired equation back
by the sign of moving the second source
past the first operator. This leaves the
same sign on the field and scalar subtractions
in (5) when both are expressed in field order.

## 3. Limit and centering

For clarity, the volume estimate of Generation
Proposition 1 has the following inputs here.

* The one-cell arrays below $q$ have the three
  bounds of §2, with (3) satisfying both
  inequalities of Generation (15). Above $q$
  the largest single dimension is at most
  $\varpi$. Short Lemma 1 applies to the
  finitely many decomposed shapes, with the
  two positions at fixed positive relative
  distance in every actual product. $F$ is
  a single subtraction. The upper weight
  $(\rho M_{q,s}^{-\varpi-1})^{|I|}$ of
  Generation (18) thus applies also to the
  subtraction with both labels.
* For $s<q$ the weight on the group of labels
  $I$ in one cell uses
  $M_{\max(s,l_0),q}^{\theta_I-\epsilon/2}$
  with the exponents (3). Its change is
  bounded by a fixed power of $L_{s+1}$,
  and the weights of the two singletons
  dominate the pair weight by the difference
  $2+\epsilon/2$ of the exponents. This gives
  Generation (19) with a possibly larger
  fixed power of $P_q$.
* The other groups consist of the individual
  marks of $W$, at fixed positive separations.
  The cover gain and scalar estimates of
  Generation (20) are unchanged. The number
  of labels per group is at most two.
  Choose $\rho=P_q^{-C'}$ as there, after
  paying for the finite sums. A reflected cell
  uses the reflected coefficients and the same
  bound. The scalars of (5) within a cell
  are removed with the original one-label
  subtractions and $N_{12}$ before applying
  the filled estimate.

Thus after the cutoff limit at fixed period
and then the volume limit, Generation (17)
gives
$$
             \|[X_o W]\|\le C_W P_q^C
                       M_{0,q}^{-\theta_{12}+\epsilon/2}.           \tag{6}
$$
This use of Proposition 1 needs the tuned
bounds, without the free spanning assertion of
Generation §7. The auxiliary choices in (5)
are made at fixed $q$. The $d$'s have the above
bounds and $N_{12}$ is bounded at fixed $q$ by
the scalar estimate following Generation (16).
Choose convergent coefficients in that order
of limits on the finite bases for the shapes,
then diagonally for all the $q$ used. This
keeps the first selected functional fixed.
The same method chooses the one-label scalar
values of Products at the origin as in
Generation §6. The maps giving $D$ and $F$
are linear and bilinear respectively by the
linear tuning equation and the bilinear
forcing with two labels. The diagonal choice
therefore also applies with varying bounded
input vectors.

Pair (6) with the vacuum, and also use it with
$W=1$. Subtracting the latter times $\omega(W)$
eliminates $N_{12}$. For an insertion $X$ write
$\overline X=X-\omega(X)$. Put $Y=U_2-D$.
The identity
$$
  \overline{\,\overline U_1\,\overline Y\,}
      =\overline{U_1Y}-\omega(U_1)\overline Y
                          -\omega(Y)\overline U_1
$$
uses only even numerical means since the means
of odd fields vanish. Hence we may take
$$
       D_{2,o}=\overline D,\qquad
       B_o=\overline F-\omega(U_1)\overline Y
                          -\omega(Y)\overline U_1 .                 \tag{7}
$$
Both means here are those with the one-label
subtractions of Products. Their bounds are
$P_q^C M_{0,q}^{-14/5}$ by Short (11) with
one label and the same estimate on $D$.
Every nonzero single field in (7) has the
indicated parity and top at most $\varpi$,
since $w\le\varpi$ and both first tops
are below $\varpi$. The bound in (6) is
exactly the one in (2). Changes between the
two prescriptions for one-label numbers in
external $W$ only expand it into subwords
with fixed coefficients.

## 4. Arbitrary centers

The transfer to general $z$ is made **after**
(7). All terms in (2) now use centered fields
and therefore commute with continuous translations
by Translations (1). For a particular $z$ use
the estimates at the origin against $W$ translated
by $-z$. In (7) the numerical means are kept
at the origin. We never translate an uncorrected
scalar from an individual cell.

For a compact set of centers with the stated
margin the translated supports have bounded
union, away from a small fixed ball about the
origin. The plane for (6) can be chosen below
that union. Cover the center set by finitely
many neighborhoods on each of which the
translated spectator supports lie in fixed
disjoint compact sets away from this ball.
Use a common sufficiently large $q$ threshold
on each such neighborhood. All the rates in
(6) are uniform in these translated tests.
One way to see the uniformity without any
choice of test constants is to use the argument
of Lower generation §5 on (2) at the origin.
Take fixed bases for the inputs. The proof
of (6) has a fixed exponent of $P_q$ for fixed
orders and supports, independent of the test
values. The differences in (2) divided by
$P_q^C M_{0,q}^{-\varpi-1+7\epsilon/2}$
are continuous multilinear forms of the spectator
tests by Limits §§1, 4 and (8) with the extension
of Short §1, pointwise bounded by (6).
On the product of the smooth test spaces supported
in the indicated compact sets, the closed sets
where their supremum is bounded by an integer
cover the product. One has interior by Baire.
Taking successive differences in all variables
gives a bound on a product of neighborhoods of
zero. Thus the forms are uniformly bounded on
the compact family of translated tests. This
proves the asserted uniformity and (2).

The term $A_{1,z}D_{2,z}$ still occurs in the
original product. It has one lower second field
and the **entire original first field** when the
first coefficients are recombined. Dropping this
term or using the limit of a free coefficient in
its place would not follow from (2).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
