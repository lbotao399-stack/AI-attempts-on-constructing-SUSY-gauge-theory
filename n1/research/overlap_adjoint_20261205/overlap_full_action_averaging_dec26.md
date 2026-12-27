# A small insertion with several profile arguments and its numerical contacts at the original mesh

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08, D09, E12.2, E14.2, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **be3af37076c8dea55c7fe2ef6dc6b8e6380e25fe**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Proposition 118.6 and Lemma 118.7 on pp. 954–955
and (126.22)–(126.25) on pp. 1038–1040. In the donor
the different sites in (126.22) have a separation.
The estimates at coincident positions below use
the adjoint extension in Products, with all its
hypotheses.

* [Products (1)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Columns §§1–4, (1)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Breaking §1 and (16)–(17)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Breaking estimates (7)–(8) and §4](overlap_physical_current_breaking_dec26.md)
  **477bdb1d3696b666bd5bb1da8248c4c04b4c15c4**.
* [Step §§1–2, (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Fixed marks §§1–3](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Reflection §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Translations §§1–3](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Limits §§1–4, (1)–(8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Short §1 and Theorems 1, 3](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Alignment §§1–2](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.

## 1. A block of profile positions as one occurrence

Use the common schedule for massless SU(2) Majorana
adjoint overlap, periodic links, antiperiodic spin
on all axes and trivial center background, with
the one original vacuum denominator in the sum
over all sectors. We extend Breaking estimates §4.
A distinguished occurrence can now have **many**
profile arguments, its own dimension of either
parity, and a scalar before the first integration.
A further term independent of fields can be kept
separate throughout.

Write $A$ for its nonempty set of positions,
$I$ for a subset of the remaining positions, and
$$
   w_{A\cup I}=w_A+\sum_{\substack{i\in I\\\mathrm{labels}}}
                      (\Delta_i-4).
$$
Here $w_A$ is the assigned top of the occurrence.
It can be below the lowest field dimension in that
parity. The $\Delta_i$ include all profile derivatives.
Write $a_s$ for the spacing, $M_{i,s}=a_i/a_s$,
$M=M_{0,N}$ at cutoff $N$,
$\omega_s=M_{s,N}^{-1/20}$, and $G$ for the raw
insertion on $A$. It is translation covariant under
the microscopic translations with their original spin
signs. Its coefficient and support data are placed
covariantly in the sense of Products §2. All
descendant addresses are included. At $N$ it uses
one admissible occurrence in the adjoint estimates,
with an optional extracted number on its original
support. Suppose its arrays alone, including
extracted scalars at each step before subtraction,
have per-root cost at most
$$
     C_{\epsilon,A}\,K_N M_{0,s}^{w_A-4+\epsilon}\omega_s            \tag{1}
$$
for every $0<\epsilon\le1/10$, with $K_N\ge1$.
Use the per-position test norm of Columns with
$\rho_s=b_s^2a_s$, the required cover reserves
and enough fixed test derivatives for each finite
list. Keep the spin sheet and all positions in a
joint test. $K_N$ can grow with $N$.

Let $S$ be the starting exponent of Products with
the correction of Translations and the ordinary
labels outside $A$. Use a separate square-zero
variable of the parity of $A$ for $G$, or the ordered
product of the sources in $A$. All identities of
coefficients below use the full source order, with
Reflection (13)–(14). There are additional exponent
coefficients $H_{A\cup I}$ such that in the vacuum
expectation
$$
     \left(G+\sum_{\substack{I\\\mathrm{incident\ subsets}}}
                  H_{A\cup I}\right)e^S                            \tag{2}
$$
has each coefficient bounded by $C_{d} K_N M^{-1/20}$.
In (2) each term includes its sources and the sum
includes $I=\varnothing$. This holds for smooth
tests on fixed boxes at fixed period $d$ beyond
the vacuum onset. It also holds beside the centered
observations of Limits §2, with bounded functions
of their fixed history. Constants may use their
norms, the fixed list, and a finite test seminorm.
We need this estimate only before the period limit.

For each $B=A\cup I$ the coefficient $H_B$ is
local on the full diagonal of $B$, independent of
the other labels. Its field part is zero for $B=A$.
For larger $B$ its field part is the lift of Products
(4) at $N$, of weight $w$ with at most $w_B-w$
test derivatives and raw cost
$C_{\epsilon,B}K_N M^{w_B-4+\epsilon}$.
Its scalar part, allowed only for even $B$ with
$w_B\ge0$, is a linear combination of
$$
       a_N^4\sum_{\substack{z\\\mathrm{microscopic\ sites}}}
             (\partial^\gamma\Phi)(a_N z,\ldots,a_N z),\qquad
       |\gamma|\le w_B,                                            \tag{3}
$$
with coefficients bounded by
$C_{\epsilon,B}K_N M^{w_B-|\gamma|+\epsilon}$
in physical derivative units. Here $\Phi$ is the
test in the $B$ variables, with any other arguments
held fixed. The expression for a scalar uses the
common lift on the diagonal, and includes the sign
of its source permutation.

## 2. Propagation

First divide $G$ by $K_N$. Every term incident
to it uses it exactly once. In Products (4)
start at the original cutoff, prescribe the
array on $A$ by hypothesis and use $Q_N=0$
for $B$ with $I\ne\varnothing$. At the reference
of $B$ put $v_{r_B}=0$ for these sets. One
can use the first index large enough for the
whole set of addresses, the required positive
weights and every subset reference, as in
Products (2), using the original individual tops
when $w_A$ was obtained from such a list. For
other fixed assigned tops enlarge this threshold
using the sum of positive excesses over four
including $\max(w_A-4,0)$. Keep that choice on
every larger list. This does not affect the
references or exponent of any ordinary product.

For a product in the forcing of (4) of Products
exactly one factor contains $A$. Across the parts
$B_i$ the exponents $w_{B_i}-4$ add to $w_B-4$.
Use (7) of Products with loss $\epsilon/(8p)$
in each input, $p$ at least the number of original
addresses. The concatenation of derivative
lists there applies since the lists of addresses
are disjoint. Their *values* can agree. The cost of
changing $s+1$ to $s$, including
$\omega_{s+1}/\omega_s=L^{1/20}$ at ratio
$L=L_{s+1}$, and that of the local polynomials
fit another $M_{0,s}^{\epsilon/8}$ times a constant
by Step (3)–(4). Thus the forcing costs
$C_\epsilon M_{0,s}^{w_B-4+\epsilon/4}\omega_s$.
For the zero-reading part, Columns (3) with
the child count gives the following multiplier
in units $M_{0,s}^{w_B-4+\epsilon/2}\omega_s$,
with $w_0=3$ or $7/2$ the lowest field dimension.
$$
   C_j L^{4-\max(w_B+1,w_0)+w_B-4+\epsilon/2+1/20}
                 \le C_j L^{-1+\epsilon/2+1/20}\le1/4 .            \tag{4}
$$
This is Breaking estimates (7) with the actual
joint reading and includes the empty reading.
The index $j=J_{s+1}$ and the pre-ratio constants
are those of Products. Hence the downward
recursion has the claimed bound with
$\epsilon/2$ for $Q_s,z_s$. In the upward sum
use Columns (8) with $\epsilon/4$ and
$\omega_i\le\omega_s$ for $i\le s$. The sum
of $M_{i,s}^{-\epsilon/4}$ for $i<s$ costs
at most $(3^{\epsilon/4}-1)^{-1}$.
The lift, the scalar map, and the finitely
many steps below the reference give (1) at
weight $w_B$ for the completed arrays and their
scalars, still with the divisor $K_N$ taken out.
One can run this proof with smaller losses
before applying each endpoint estimate.
The starting lift for $B$ is the field part
claimed in §1.

At the original end this construction adds
no occurrence of $G$ to itself. It inserts
either the distinguished term or a single
compact counterterm, followed by the ordinary
product on the unused labels. Thus the startup
payment is that of the given occurrence and
Fixed marks §2 for the other stencils.

## 3. Numerical terms before and after averaging

For every scalar extracted on $B$, including
one present at $N$, use the Taylor rule of
Products (8) through total order $w_B$ when
nonnegative on the short lift, zero otherwise.
For $B=A$ we use this same rule even though
there is only one occurrence. In particular
we do not subtract an arbitrary function of
distinct arguments. On a support of cover $n$
the remainder for $w_B\ge0$ has norm at most
$C(1+n)^{w_B+1}\rho_s^{w_B+1}$ on unit smooth
tests of sufficient order. For a long support
use $(1+n)\rho_s\ge c$ as in Products §4.
With its root count and (1) at weight $w_B$
the sum of the remainder costs is at most
$$
 C\sum_{\substack{0\le s\le N\\\mathrm{levels}}}
          M_{0,s}^{-9/10}\omega_s
       \le C(1-3^{-17/20})^{-1} M^{-1/20}.                         \tag{5}
$$
Use $\epsilon=1/20$ and absorb
$b_s^{2(w_B+1)}$ as in Products.
Negative scalar top means $w_B\le-1$,
giving (5) directly. For a derivative of
order $k\le w_B$ in the Taylor part the total
variation of the coefficients on a fixed box
is bounded by
$$
        C_{\epsilon,B}\sum_{\substack{0\le s\le N\\\mathrm{levels}}}
                 M_{0,s}^{w_B-k+\epsilon}\omega_s
           \le C'_{\epsilon,B} M^{w_B-k+\epsilon} .                \tag{6}
$$
This uses the full root count, with
$\rho_s^k$ on that coefficient and the
remaining powers of the cover paid as in
Breaking estimates (8).

First use the unaveraged scalar subtractions,
including the original ones on ordinary subsets.
At any fixed observing level every partition
of a coefficient containing $A$ has one part
with the bound (1) at that level, a pending
lower local scalar with that bound or an
already extracted remainder of (5). All
other parts are bounded in the calculation
of Limits (1). Thus the complete density has
bound $C_{s,d}M^{-1/20}$ there, including the
one original division by the vacuum. This
estimate holds for every microscopic translate
in the terminal cell. The same bound holds
after evaluation at any permitted fixed
history observation, by Limits §2.

Apply Translations (2)–(6) to the enlarged
source list. To check applicability, its
unsubtracted scalar convention means omitting
the numerical **subtractions**, with the
original $G$ still present. This list is
microscopically translation covariant. For
the new field counterterms this follows from
the root covariance in Products §2 applied
to (4) there with the translated $G$ inputs.
The assigned ancestors and lifted polynomial
readings move together. The numerical
subtractions are covariant at spacing $a_0$.
Hence, writing $Z$ for the already subtracted
integrated source polynomial with no auxiliary
test, $\mathcal C$ for the numerical terms
subtracted and $P_N$ for the microscopic
translation average modulo that spacing,
$$
        \mathcal C-P_N\mathcal C=P_N\log Z-\log Z .                 \tag{7}
$$
In the finite logarithm each term incident
to $A$ contains a coefficient of size
$C_dM^{-1/20}$ at each translate. All its
other factors are bounded. This holds also
for (7). Consequently multiplying the full
answer with any allowed observation by
$\exp(\mathcal C-P_N\mathcal C)$ gives the
same order estimate. There is no translation
of the observation in this step. Its proof
uses the logarithm only of the polynomial
without the observation.

The negative of the averaged new subtractions
is the scalar part of $H_B$. At each fixed
level the Taylor terms at the central sites
are on the original microscopic mesh. Each
derivative coefficient is periodic under
translations by $a_0$ before averaging.
Averaging gives the uniform mesh in (3)
and dividing the total bound on a full
translation cell by its fixed volume gives
(6) on the density. This also follows by
using one period in (6) and dividing by its
volume. We did not put the weight of a
microscopic site on a coarse point mass.
Restoring $K_N$ proves (2) and (3).

## 4. Joint tests and derivatives along the diagonal

For a compactly supported smooth joint test on
a lifted box, use tensor Fourier series after
smooth localization as in Limits §4. In detail,
when the needed derivative counts on the
positions are $m_i$, integrate by parts in a
largest frequency component through order
$\sum_i m_i+4p+2$ in a box with $p$ positions.
The weighted series is absolutely summable,
including the fixed bumps in the factors. Use
finitely many boxes with the prescribed
exterior margins. This proves the estimate
for (2) also on joint tests. A numerical
operation on a subset of positions commutes
with derivatives in the others, with the
same estimate using the correspondingly
higher joint seminorm. In particular the
error of (5) remains small on multiplication
by completed ordinary products, even if
their positions overlap those of the
numerical test.

For later use, (3) can be replaced in this
calculation by its continuum integral with
error $C_{d,l}K_N M^{-l}$ for any prescribed
$l$. Indeed for a smooth periodic diagonal
function $h$ the error of the mesh sum in
(3) is bounded by $C_{k,d} a_N^k\|h\|_{C^k}$
for integers $k>4$. Only nonzero Fourier
modes with all frequencies multiples of the
mesh size in sites survive the difference,
and their inverse $k$th powers sum. Take
$k>l+\max(w_B,0)+5$ in view of (6).
The spin signs for a scalar give a periodic
function. Hence a total derivative in the
common coordinate gives zero in the integral
and a controlled error at the mesh. When
the integral replaces a number beside
unresolved labels, take the extra derivatives
in those labels as above. This statement is
only about numerical insertions. Nothing here
removes derivatives on the field coefficients
or bounds a bare variation separately.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
