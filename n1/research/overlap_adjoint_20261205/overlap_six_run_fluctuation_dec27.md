# A centered clover average against microscopic currents before any gauge projection

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E16.2, with E13.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **90fea1775eabfbdaac46c0332da21eeb9945d029**.

Use the fitted massless SU(2) adjoint Majorana half-overlap,
periodic links, spin antiperiodic in all four directions,
zero angle, trivial imposed center, prescribed collar and
Majorana orientation. Keep the full component sum with
its saturations, one vacuum denominator and the original
physical calibration. Assume the hypotheses of the cited
adjoint estimates, including their inputs from the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
§§7–16, 116.5 and 118–120, in particular the substitutions of
Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Edge §2 (source convention)](overlap_edge_target_dec23.md)
  **73cfa5305660856a9575bb1f6826729fc9cf01fb**.
* [Retained (1)–(2)](overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Paired (1)–(5)](overlap_microscopic_marks_paired_dec26.md)
  **ab01574607e252b655977924dda45d43c00c6ace**.
* [Local §§2 and 5](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Marks §§2–3](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Columns §2](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products (7)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Step (3)–(4)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Moments §2](overlap_spectrum_moments_dec25.md)
  **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.
* [Table §4](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.

## 1. Mixed variation estimate

The elementary curvature of Edge is transported in the adjoint.
The same-site projection of two such entries can therefore leave
a scalar gauge average beside *summed* microscopic currents.
Local (3) bounds the fluctuation with the unmarked ket. A small
integral against that norm alone gives no comparison in a term
with saturating letters. Here the fluctuation is estimated with
all the current letters and arbitrary additional fixed slots in
the norm.

Fix the physical period $d$ and stop $s$. Write $a=a_N$,
$M=M_{0,N}=a_0/a$, $y=x_N$ and use the history measure $d\mu$
and vacuum $\mathcal Z$ of Paired. Use its list $I$ of ordered
centered microscopic currents and any fixed number of unscaled
centered coordinates. Include also the disjoint set of current
labels $D$ evaluated as individual entries
$e_i=(u_i^T C^{-1} B_s^T)_{k_i}$. The current profiles and
couplings obey Paired §1, in particular the site coefficient
including $a^{1/2}/g$ is bounded by $C_\delta M^{-1/2+\delta}$
for every $\delta>0$. Require physical distance at least
$\ell>0$ between the supports of any two different current labels
in the two lists taken together. The additional coordinates have arbitrary
sites, with coincidences allowed. Use the complete exterior
Hilbert norm of $T_{I,s}$.

Take a gauge singlet in the form
$$
       U=a^4\sum_v f_v H_v,\qquad
       \bar U_0=\mathbb E_0 U,\qquad |f_v|\le1 .                    \tag{1}
$$
Here $\mathbb E_0$ is the empty-coordinate reading in the
same microscopic vacuum. The bar with subscript zero denotes
a mean. Use deterministic $f_v$ and the same fixed-stencil
invariant Borel hypotheses as in the first case of Local (3),
including the envelope $C(1+y)^C$. In particular take
$H_v=F_p(v)\cdot F_q(v)/(3g^2)$ with the four leaves of
Edge on independently specified planes and the original
Euclidean color metric. There is no separation from the
stencil of any other occurrence. We prove for every
$\epsilon>0$
$$
 \boxed{\displaystyle
 \frac1{\mathcal Z}\int |U-\bar U_0|
      \prod_{i\in D}|e_i|\,\|T_{I,s}\|\,d\mu
          \le C_{d,s,\ell,\epsilon} M^{-2-|D|+\epsilon}.}            \tag{2}
$$
The bound includes the fixed list and stencil data. It allows a
further bounded multiplier depending on the entire history, at
the cost of its supremum norm. No rate uniform in the separation
as $\ell\downarrow0$ is claimed.

## 2. Reduction to positive readings

Split the currents and coordinates into chiralities as in
Paired §2. Write $P_s(A)$ for the full positive reading of
Retained (1) for $A\subset I$. With
$Y=\prod_{i\in D}|e_i|$, Cauchy–Schwarz gives
$$
 \mathcal Z^{-1}\int |U-\bar U_0| Y P_s(A)\,d\mu
 \le
 \left(\mathcal Z^{-1}\int |U-\bar U_0|^2 P_s(A)\,d\mu\right)^{1/2}
 \left(\mathcal Z^{-1}\int Y^2 P_s(A)\,d\mu\right)^{1/2}.
$$
The second integral has bound $C_\delta M^{-2|D|+\delta}$
by Paired (2). It suffices to bound the first by
$C_\delta M^{-4+\delta}$ for each $\delta>0$. Indeed applying
Retained (2) to the nonnegative multiplier $|U-\bar U_0|Y$
then gives (2) by a finite sum. In the first integral no
external $B_s$ entry remains. All its output pairs are those
of the full linear reading at $s$.

Bound each assigned coordinate pair by its sum over color,
using positivity with the other pairs present. Call this
expanded positive reading $\widetilde P_s(A)$. It has the
fixed site singlets and the two active occurrences per assigned
current of Paired §2. Both active occurrences from one current
are of the same chirality, with total charge two modulo four.
Use two distinct commuting square-zero variables for $U$ and
its complex conjugate $U^*$. Their product gives $|U|^2$ on
the same history. Extract the mixed coefficient after multiplying
by the exponential of the negatives of both means. This gives
exactly the first integral with $\widetilde P_s(A)$. All its
evaluations, including those with no fixed site, use the same
unmarked integration.

## 3. The extra factor retained through the integration

For $s\le r\le N$ set $m_r=M_{0,r}$ and $H_r'=M_{r,N}=M/m_r$.
The prime distinguishes the ratio from the stencil in (1).
Use the connected costs, evaluated profiles and anchor convention
of Paired (3). Let $q$ count active occurrences and $h\in\{0,1,2\}$
count the new gauge labels. Write $b=1$ if there is any fixed
site singlet in the connected term and zero otherwise. Use the
total sum over anchors when $b=1$, the per-anchor bound otherwise.
We claim that each nonempty connected increment and each
newly extracted scalar at $r$ costs at most
$C_\delta M^\delta R_r(q,h,b)$ for every $\delta>0$, where
$$
 \begin{aligned}
        \sigma_r&=m_r^{-4}(H_r')^{-3}=M^{-3}m_r^{-1},\\
        R_r(q,h,b)&=\sigma_r^h
              \begin{cases}
                  m_r^{-q/2},& b=0,\\
                  1,&b=1 .
              \end{cases}
 \end{aligned}                                                      \tag{3}
$$
A scalar is charged at its extraction step and kept separately
thereafter. The means used in centering enter only at restoration.

At the start $\sigma_N=M^{-4}$, as required by (1).
The first push of Local §2 holds the entire fixed stencil
in the joint density, including the first choice windows.
It permits overlapping Borel factors with the odd insertions
and fixed site pairs. The gauge singlet adds no letter. Its
value bound at a failed stencil and the multiplicity cost
from the two extra labels obey Marks §2 and Local (5).
The numerical profiles are evaluated at the sites. No
derivative falls on them or on a Borel factor. Products
at the first step have the product of the input units up
to a fixed product of one-step costs. Initial constants
split at the identity have the same singleton bound.
This also handles a fold of the original support across
a seam.

For an interior linear step put $L=L_{r+1}$ and $j=J_{r+1}$.
Each added gauge label gives the ratio
$\sigma_{r+1}/\sigma_r=L^{-1}$. With $b=0$ and no active
occurrence, the even bound of Local §2 after the child count
is $C_j L$ on the remaining increment. Its multiplier in the
units (3) is $C_j L^{1-h}$, with $h\ge1$. With one original
current support the possibilities $q=1,2$ still have the
multipliers before changing units $C_j L^{1/2}$ and $C_j L$
by Paired (4). The gauge insertions have even parity and
charge zero. Thus the singleton remains odd and the pair
has no scalar by the same charge rule. Changing units
gives at most $C_j L^{-h}$ in both cases. For $b=1$ use
the total cost of Paired §3 with no external entries,
so the multiplier is at most $C_j L^{-3-h}$ for at most
one support. In all cases an endpoint extraction bound
with an additional scale polynomial is harmless since
it is used only once on that interval.

For two or more original supports spend the spare cover
of Paired (5) at the output. The parent records still
include those of the currents even if a gauge insertion
is the chosen root. This gives the factor
$\exp(-c_\ell m_r^{19/20})$ in the bound relative to the
larger reserve. It pays all fixed powers of $L$, the
one-step polynomials and the change of units for late
steps. The same proof applies at a nonlinear extraction
or linear endpoint requiring this distance gain. Only
one spare cover unit at that output is needed.

At a nonlinear step use Products (7) on evaluated arrays,
rooting at a part with a fixed site whenever present.
For each remaining part its total anchor cost dominates
its individual anchor cost if it also has a fixed site.
The product of incoming units is at most the unit of
their union at $r+1$. The powers of $\sigma_{r+1}$ add
exactly, and dropping a factor $m_{r+1}^{-q'/2}$ upon
joining a fixed part costs nothing. Passing from $r+1$
to $r$ only decreases this ratio. These estimates include
all choices of which part contains which gauge variable.

On maximal linear intervals apply the same pre-ratio
bound as in Paired §3, where $\log C_j/\log L(j)\to0$
for the required estimates. In particular a bounded
number of factors per step must be combined *before*
summing their logarithms. The local constants for the
first push, nonlinear steps and endpoints are each
$O_\eta(M^\eta)$ for every $\eta>0$ by Step (3)–(4)
and Local (5). There are at most $k-1$ nonlinear steps
and $2k-1$ linear intervals on a tree with $k$ input
labels. The choices of steps cost at most
$(1+\log M/\log 3)^{k-1}$ per shape. Taking smaller
exponent losses on this finite list proves (3).

## 4. Scalar accounting and the common mean

At $s$ the number of sites and the output dimension are
fixed. Each remaining increment with $h\ge1$ costs at most
$C_\delta M^{-3h+\delta}$. The same bound holds on summing
scalars containing a fixed site over all steps, by
$\sigma_r^h=M^{-3h}m_r^{-h}$. For a scalar with at least
two original supports and no fixed site use the gain of
§3 at extraction. The cost of the anchor sum at a step
is then bounded by
$$
 C_\delta M^{-3h+\delta}
        m_r^{4-h-q/2}\exp(-c_\ell m_r^{19/20}).
$$
The remaining series converges uniformly. A scalar with
one original support and no fixed site is forbidden by
parity or charge, including with either or both gauge
labels. This accounts for every scalar involving an old
label. At $h=0$ use the original bounds of Paired §4.

Two pure gauge labels give for the sum of connected
scalars, without any separation,
$$
          C_\delta M^{-6+\delta}\sum_{r=s}^N m_r^2
                    \le C'_\delta M^{-4+\delta}.                  \tag{4}
$$
For a pure singleton, write $w$ for the accumulated
scalar. Its bound from the anchor sum would only be
$C_\delta M^\delta$. However the singleton restriction
of the connected integration is independent of any
other label in the word. Apply the empty-coordinate
reading to it with all other labels absent. The
vacuum term has value one and the sole remaining
contribution has a stopped increment of size at most
$C_\delta M^{-3+\delta}$. Indeed the empty coordinate
is preserved under the remaining substitutions, and at
$s$ the original unmarked majorant and vacuum bound of
Paired §4 apply, as in Local §5. Hence
$$
                   |w-\bar U_0|\le C_\delta M^{-3+\delta}.         \tag{5}
$$
Use the same argument for the conjugate. This centers
with the common microscopic mean, even in the presence
of every other mark. In particular no reading divided
by the expectation of a marked product has been made.

In restoration the signed exponential and packing on
the old labels have the bounds of Paired §4. Centering
changes only the two pure singleton scalars as in (5).
Every term with the two gauge variables now contains
one factor bounded by (4), one remaining object carrying
both labels of cost at most $C_\delta M^{-6+\delta}$,
or two objects each of cost at most $C_\delta M^{-3+\delta}$.
The finite choices of sublists and the fixed output evaluation
permit the losses to be chosen so their total is less than
any prescribed $\delta$. Thus
$$
 \mathcal Z^{-1}\int |U-\bar U_0|^2 P_s(A)\,d\mu
          \le C_\delta M^{-4+\delta}.
$$
This proves (2). The argument retains the exact common
draws even if a gauge root is also a current site, a
prescribed coordinate or both. A bound on distinct sites
alone would leave out the mixed extractions of (3).

## 5. Consequences for the six planes

For the divided clover product in §1 write
$$
 K_{pq,N}=\frac1{3g^2}\mathbb E_0(F_p(0)\cdot F_q(0)).
$$
Translation uses the spin seam change of determinant one
of Table §4. Thus the mean in (1) is
$a^4\sum_v f_v K_{pq,N}$ exactly. Moments (2) with
the pressure comparison of Table §4 gives
$$
               K_{pq,N}=\kappa\,\delta_{pq}+O_d(y^{-1/60}),         \tag{6}
$$
where, for $p=\mu\nu$, $u_\rho=4\sin^2(k_\rho/2)$,
$$
 \kappa=\int_{[-\pi,\pi]^4}
   \cos^2(k_\mu/2)\cos^2(k_\nu/2)
   \frac{u_\mu+u_\nu}{\sum_\rho u_\rho}\,
   \frac{d^4k}{(2\pi)^4}>0 .
$$
The integrand is bounded and positive on an open set.
The factor three in the clover part of Moments cancels
the dimension of the adjoint. In (2) we use the exact
$K_{pq,N}$ first. Substituting an inverse-logarithmic error
beside an arbitrary subpower current cost would fail to
give the asserted estimate.

For any fixed finite collection of these averages, telescope
the product once per factor. Bound the other averages and
their means by their envelopes on the fixed box. Their
cost is at most $C_\delta M^\delta$ for every $\delta>0$.
Thus the product differs from the product of the means
with the same estimate (2) after choosing smaller losses.
Site profiles of subpower size cost their envelopes in
this assertion. A smooth compact joint profile can be
expanded in absolutely summable product Fourier modes
after a smooth extension to a larger box. For $j$ position
variables, $4j+2$ bounded derivatives suffice for absolute
summability by integration by parts in a largest frequency.
The estimates are uniform on those modes. Cell restrictions,
equal-position evaluations of profile arguments and marked
site indicators can be applied to the modes before summing.
Each independently averaged root keeps its own quadrature.
If several local factors are prescribed at one root with
a single quadrature, they form one stencil with its own
joint microscopic mean. This use of
separation between different currents can be enforced by a
finite partition into product boxes preserving a smaller gap.

The proof is at fixed period and fixed retained level under
the indicated integration estimates. It gives a mixed
concentration bound for a local scalar. It leaves the projection
of the transported rows and the normalization of their Ward
incidences as separate questions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
