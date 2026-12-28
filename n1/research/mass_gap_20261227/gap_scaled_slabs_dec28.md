# Energy bounds at the scale of the collision

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · overlap-adjoint-20261205 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root.
Input main **07c65e7e41363a459b2837a376ac0c879980350d**.
Adjoint overlap, D08, D09 and F05. The target is the energy
estimate in [Xu v2](https://arxiv.org/abs/2612.20720v2), Appendix B,
with the energy allowed to increase as the sites approach one another.

## 1. Result

Keep the original massless $SU(2)$ adjoint Majorana half-overlap,
one physical denominator, all components with saturation,
periodic links, antiperiodic spin in all four directions, zero
angle, trivial imposed center and the original smooth collar.
Use the common schedule, including its choice of constants before
the delays, with cutoff removal first at fixed period $d=3^i$.
Use one of the selected four-space limits with zero vacuum energy.
We take the estimates of the cited construction with their
hypotheses, including the [November inputs](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
The bounds below precede the mass gap and do not use a positive
lower edge of the spectrum.

Write $H\ge0$ for the Hamiltonian on the full reconstructed space,
$P_E=\mathbf 1_{[0,E]}(H)$. For a product $A_r$ of $k$ centered
point fields at $(0,r\mathbf c_i)$ in real time use the conventions
of Expansion (1) and Energy (1). The spatial vectors lie in a bounded
set with a fixed positive lower bound for their pairwise distances.
Allow both parities, let $w_i$ bound the dimensions including all
derivatives, and put $\Sigma=\sum_i w_i$. Keep the fields in bounded
sets of their respective finite-dimensional spaces. Choose an allowed
order $\varpi$ of the product parity and put
$$
     U=\varpi+1,\qquad U>\Sigma .
$$
The step of one is in a **fixed** parity. Take $D_r$ as in Expansion
(2) with its component bounds and put
$$
 R_r=A_r-\omega(A_r)1-\overline O(D_r;\delta_0).
$$
Use the estimates for this coefficient at arbitrarily small positive
loss, or choose the loss sufficiently small for each assertion.
As in Expansion §6 we may work in a filtration-preserving complement
to the null space.

**Theorem.** For each $\eta>0$ and $0<r\le r_0$, with $r_0$ sufficiently
small, we have
$$
 \begin{aligned}
 \|e^{-tH}\overline O(V;\delta_{\mathbf x})e^{-tH}\|
    &\le C_\eta |V|\,t^{-w-\eta}
      &&(0<t\le1,\ V\in\mathcal V_w),\\
 \|e^{-tH}A_r e^{-tH}\|
    &\le C_\eta \min(r,t)^{-\Sigma-\eta} &&(0<t\le1),\\
 \|e^{-tH}R_r e^{-tH}\|
    &\le C_\eta r^{-\Sigma-\eta}(r/t)^U &&(r\le t\le1).
 \end{aligned}                                                       \tag{1}
$$
In particular
$$
 \boxed{\quad
 \|P_E R_r P_E\|\le C_\eta r^{-\Sigma-\eta}(rE)^U
                    \quad(1\le E\le r^{-1})\quad}                    \tag{2}
$$
and at the endpoint energy power,
$$
 \boxed{\quad
 \|(1+H)^{-U} R_r (1+H)^{-U}\|\le C_\eta r^{U-\Sigma-\eta}.\quad}      \tag{3}
$$
All statements about unsmeared fields and products are statements
about forms with the displayed operators on each side. In particular
(1) does not assert that a field at a point acts on the vacuum as a
Hilbert space operator. The norm in (3) tends to zero for
$\eta<U-\Sigma$.

The earlier estimate Energy (3) takes $t\ge r^{1/6}$ and has a
power $t^{-K}$ depending on the list and order. Energy (5) takes
sufficiently large energy powers. Here the point estimate uses
the weight of the field. In (2) the order of the first omitted
field gives the power of $rE$. For example the chiral pair has
$\Sigma=6$ and one can take $U=7$.

### Proof inputs and strategy

All short names refer to files in the adjoint directory at the
input above. The last column gives the Git blob.

| Source | Used here | Blob |
|---|---|---|
| [Small boxes](../overlap_adjoint_20261205/overlap_division_small_dec24.md) | §1 | f96d956f87a57a263ab083e8f49b8460e0f8896c |
| [Fixed vacuum](../overlap_adjoint_20261205/overlap_order_vacuum_dec26.md) | (1) | 1ef67351493cd6eb3b4f2c9c4fcc570035972204 |
| [Schedule](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md) | §1, (3) | c07cdcd69795530093b3566ba10ce8640ca61923 |
| [Stationary](../overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md) | §1 | 2aed01970a66f66d323d33ed362d1e66aabe5280 |
| [Step](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md) | §1, (3)–(5) | 6733e4b85872a5f19ef58c725d7b51242c4d2bd8 |
| [Reflection](../overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md) | §§1, 4–5 | beb174559c379ad9e4ffc9b8e89671e49aeee1ba |
| [Columns](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md) | (2), (8), (10) | 0af3494e8e99bbc22130965f8848da43fbe0af50 |
| [Products](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md) | §§2–4 | 6e9b4c707fe61b3e652d119cd70eb058fc749b41 |
| [Limits](../overlap_adjoint_20261205/overlap_schedule_limits_dec26.md) | §§2–5 | 6cb1cb6755310124994ad9b99596bf95b2c66336 |
| [Translations](../overlap_adjoint_20261205/overlap_schedule_translations_dec26.md) | §§1–4 | 5f988c639db34254db83b538ce41e709b3d2a66e |
| [Symmetry](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md) | §§1, 9 | 3d37f7dc1b91786a7556e9a66f32785911267f97 |
| [Short](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md) | (3)–(4), Lemma 1 | 405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2 |
| [Generation](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md) | §§3, 6 | 702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1 |
| [Operators](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md) | (11), (14), (19), §§5–6 | 5fdc4007b02847b5bae766d53876d553a19fee4e |
| [Expansion](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md) | §§2–6 | d30933e9051322c756825cefb24e514532ac7276 |
| [Energy](../overlap_adjoint_20261205/overlap_schedule_expansion_operators_dec27.md) | §§1–6 | f372b94642123f4cdaf66743b9c0386515359e29 |
| [Sectors](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md) | Theorems 3–5 | 6796a9758621aeedf3eb7ae0f3dc992f681d19de |

In particular we use the local connected estimates, tuning of
one cluster and point comparison of Expansion. We use the proof
of Energy up to the one-group bounds and local coefficient comparison.
We do not assume the new exponents in (1)–(3). The field and
locality statements of Operators are used to pass from one field
to products at distinct spacelike sites.

The difficulty is that a column of insertions spaced by $a$
only fills one direction. A volume bound at mesh comparable
to $a$ charges four powers of $a^{-1}$. We first reflect the
column in the **three other directions**. The end tests may be
very irregular at scale $a$. Their costs will disappear in the
limit of long columns at fixed $a$. We then expand the factors
at their actual new positions. Only at that point do we apply
the fixed large-cell chessboard inequality. Within the filled
torus we stop integrating just on the coarse side of the
separation scale. For an even factor we use the difference
between two independent copies. This removes the scalar that
would otherwise have to be followed down to level zero.

[November, Lemma 125.5](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf),
pp. 1020–1022, gives the slab argument for bounded eligible even
tests. In this application the physical labels include odd
ones and the dimensions are unbounded as the choice of word
varies. Below we use the adjoint reflection comparisons and
prove the needed slab bounds for each fixed list of dimensions.

## 2. Stop the integration near the separation scale

We detail the change to the filled torus estimate of Energy §2.
Use
$$
 M_s=M_{0,s}=a_0/a_s,\qquad M_{i,s}=M_s/M_i,\qquad
 V_s=(d/a_s)^4 .
$$
Write $L=L_{s+1}$ for the ratio in one step. By Step (3)–(4),
$L$, the local constants $C_j$ at the incoming index $j=J_{s+1}$,
the scale polynomial $p_s$ of Products (7), and each fixed power
of the range $b_s$ are $M_s^{o(1)}$. Here and below this means
bounded by $C_\epsilon M_s^\epsilon$ for each fixed $\epsilon>0$.
Also $x_s=x+c\log M_s$ and $\Xi_s$ of Expansion (5) have this
property. For the fixed orders used below all the additional
cover reserves are chosen as in Step §1 and Energy §2.

Use a reciprocal length $Q\gg1$, and a small number $0<\delta<1/20$.
For the rest of this section let
$$
 b=\min\{s:M_s\ge Q^{1+\delta}\},\qquad
 u=\max\{s:M_s\le Q^{1-\delta}\}.
$$
The index $b$ has no relation to the ranges $b_s$. The adjacent
ratios give
$$
 Q^{1-2\delta}\le M_u\le Q^{1-\delta},\qquad
 Q^{1+\delta}\le M_b\le Q^{1+2\delta},\qquad
 M_{u,b}\le Q^{4\delta}.                                             \tag{4}
$$
For example compare the preceding level at $b$ to $Q^{1+\delta}$
and use $L_b\le C_\delta M_{b-1}^{\delta/2}$. Use the next level at
$u$ in the other direction.

### 2.1. Unmarked cost at $u$

In the absolute density bound at $u$, including division by
the physical vacuum, the logarithmic cost of the unmarked factors
is bounded above by
$$
                    C_\epsilon V_u M_u^\epsilon .                    \tag{5}
$$
For division take the **first** lower bound of Reflection (10).
Its logarithmic loss is at most
$C V_0+\sum_{i<u} C'_{J_{i+1}}(1+\log x_{i+1})V_i$.
Use Step (3) and $V_i/V_u=M_{i,u}^{-4}\le3^{-4(u-i)}$.
For the numerator use the absolute estimates of Small boxes §1
and Fixed vacuum (1) as in Reflection §4. The direct price costs
at most two per plaquette before the inverse coupling, whose modulus
is at most $C x_u$ by Stationary (1) and the trial disks. The
remaining classical and loop sums, stationary scalar and sum of
absolute graph entries per root use the local bounds of Stationary
§1 and Step §1, with the clipped masks and repaired links. Their
constants at the given indices are among the finite stationary,
recovery and one-step constants in Step (3). The factor from
the gauge coefficient is at most $C x_u$. The projected slots and
the reference wedge have norm at most one. The absolute graph
exponential uses the sum of absolute entries, the regular
exponential the sum of rooted costs and the disjoint packing at
most the unrestricted exponential of its hit sum. These last
two costs are bounded per root by the corresponding unmarked
norms. This proves (5) for the majorant used **before** any
cancellation of its terms. It does not estimate a marked
coefficient by the actual unmarked density at the same links.

The distinction matters since the last constant $C_l$ in
Reflection (10) is stated only at fixed level $l$. The proof
above tracks its inputs instead. With $\epsilon=\delta$, (4)
bounds (5) by $C d^4 Q^4$. The onset in depth is allowed to
depend on $d,Q$.

### 2.2. Labels and positions

Use the short clusters $X_c$ of Energy §2, with no smooth
external fields in this part of the proof. Here $c$ denotes one
cluster, $k_c\le k_*$ the number of its admissible labels,
$q_c$ its interior level, $o_c\in\Lambda_{q_c}$ the assigned point,
and $\varpi_c$ its order. We allow finitely many orders,
including the order one below the lowest weight of its parity.
All actual cluster expressions used here are finite combinations
of smooth fields, separated inside each product, and numbers.
Keep the common constants of admissibility in Expansion (8).
Each cluster is supported within $C a_{q_c}$ of its point.
Assume
$$
       M_{q_c}\ge Q^{1+2\delta},\qquad
       \operatorname{dist}(o_c,o_{c'})\ge c_0/Q\quad(c\ne c')          \tag{6}
$$
on the torus, for some fixed $c_0>0$. In particular $q_c\ge b$.
At large $Q$ we have the same separation for the supports
with $c_0/2$. There are at most $C d^4 Q^4$ groups by packing.

If $X$ is odd use $X$ itself. For even $X$ on two independent
copies of the selected theory use
$$
                   \Delta X=X\otimes 1-1\otimes X .
$$
The two copies at finite depth use identical parameters and
independent integrations, each with its original normalized law.
This is an identity on products of functionals. There is no
replication limit. We only need lists of even differences, or
lists of odd clusters in one copy.

Put $\epsilon_0=1/100$ as in Expansion and
$$
       \theta_c=\varpi_c+1-\epsilon_0,\qquad
       \Theta_c=\theta_c-\epsilon_0/2 .
$$
We claim that the absolute value of a filled expectation in
either case is bounded by
$$
     \exp(C_\delta d^4 Q^4)
       \prod_c C_\delta Q^{16 k_c\delta}\Xi_{q_c}^{C}
                 (M_b/M_{q_c})^{\Theta_c}.                           \tag{7}
$$
The claim applies at fixed $d$ in the cutoff limit and uniformly
at each fixed finite list before that limit beyond the necessary
start levels. It includes all choices of cells on a torus filled
by the fixed-grid reflections of Limits §4.

### 2.3. Estimates above $b$

Here are the details needed for (7). At first consider any subset
of the original clusters in one copy. Suppress the free numbers
of the full clusters until §2.4. Write $K_*$ for a fixed bound
on dimensions, orders, numbers of labels in one cluster and the
constants in (8) of Expansion. All bounds can depend on $K_*,c_0$.

An entry touching $m\ge2$ groups has to reach $m$ separated
neighborhoods. Since for $s\ge b$
$$
       \frac{M_s}{Q b_s}\ge c M_s^\nu,\qquad
               \nu=\frac{\delta}{2(1+\delta)}>0 ,
$$
a connected cover at level $s$ has at least
$c(m-1)M_s^\nu$ balls. Indeed follow a traversal of the
connected cover of length at most $C n b_s a_s$ for $n$ balls
and charge the successive visits of distinct neighborhoods.
The bounded enlargements at the ends can be absorbed at
large $Q$. For a given root at cover $n$ there are at most
$C(1+n)^4$ possible single groups by packing. These statements
use the full recorded support before any scalar is erased.

Apply the change of variables of Expansion, Lemma 2, at the
level of each cluster exactly as in Energy §2. We recall the
bounds and check their dependence on $Q$. Put
$\rho_c=\Xi_{q_c}^{-B}$ with fixed $B$ sufficiently large.
Above the change a label of cluster $c$ has weight
$\rho_c M_{q_c,s}^{-B'}$, with $B'$ larger than its fixed growth
exponents. After the change the weights at $b\le s\le q_c$ are
$$
 \rho_c^{k_c} M_{s,q_c}^{\Theta_c}\ \text{on }\zeta_c,\qquad
 \rho_c^{|S|}\ \text{on }\sigma_{c,S},\qquad
 \rho_c M_{q_c}^{\theta_c}\ \text{on }\eta_{c,j}.                     \tag{8}
$$
The variable $\zeta_c$ records the full tuned insertion. A
$\sigma_{c,S}$ records a proper group of slots. The remaining
$\eta_{c,j}$ outside this group can occur only in terms also
meeting another cluster. Take products of the weights and keep
the sum over the sets inside each rooted bound.

For a single group the weighted bounds before and after its
change, respectively, are
$$
 \rho_c\Xi_{q_c}^C M_{q_c,s}^{-1/2},\qquad
 \rho_c\Xi_{q_c}^C
       \big(M_{s,q_c}^{-\epsilon_0/2}+M_{s,q_c}^{-2}\big).
$$
The first follows from Expansion (8) and Lemma 1 and the choice
of $B'$. The second uses the one-root bounds (13) and (14)
of Expansion. All proper subsets together cost a constant at
fixed $k_*$. A spare unit of cover sums over the possible
single groups at a root. As in Energy §2 the scale polynomial
at $s\ge q_c$ is bounded by $P_{q_c}M_{q_c,s}^{1/4}$ and below
by $P_{q_c}$, with $P_q$ the envelope in Short §1. Thus $p_s g_s$
is small for the one-group norm $g_s$ by the choice of $B$.

For the sum $h_s$ of sets meeting at least two groups, the
bound of Energy §2 before a change of variables now reads
$$
 h_s^{\rm pre}\le
 \sup_{m\ge2} L^{Cm}e^{-2c(m-1)M_s^\nu}
   \big(C_j L h_{s+1}+p_s(g_{s+1}+h_{s+1})^2\big).                  \tag{9}
$$
This is the connected step, Limits (4), with the new separation
and the weight ratios of (8). It needs $p_s(g_{s+1}+h_{s+1})$
at most $1/2$. A monomial from one group has bounded degree,
so $C$ in the exponent does not grow with the number of
clusters. At the change itself a mixed term is reweighted by
at most $M_s^{Cm}$. For the new exceptional entries use the
tree sum for the connected collections of Energy §2, as in
Expansion §4. The unmarked hits in the prescribed cover reserves
are bounded by $w_s/1000$ by Step (5), hence remain small after
multiplication by each fixed power of $b_s$. Use this bound
independently of the index-dependent Gaussian rate. Bound
the new one-group clumps by $\rho_c\Xi_s^C$ for $q_c=s$ and
the other single groups by the bounds above. As in that proof
the hits including the required fixed powers of $b_s$ are
small. A spare cover on the output pays for the full distance
between the groups, also for a clump carrying its assigned point.
Thus these mixed terms have the same exponential gain with a
decreased constant. More explicitly, $m\le2(m-1)$ and
$\log M_s=o(M_s^\nu)$, so any fixed number of factors of
$M_s^{Cm}$ costs at most half the gain for large $Q$. Starting
with no cross-group array at the bare end gives
$h_s\le\exp(-c' M_s^\nu)$, with the smallness in (9) maintained.
No bound on the cardinality of a full torus word enters.

For scalar extraction at $s\ge b$ use directly the final weights
at $b$ on the mixed scalar. The change costs at most
$M_{s+1}^{Cm}$ as in Limits §3. In particular for a cluster
already changed at a much finer level, the large constant
$\rho_c M_{q_c}^{\theta_c}$ on $\eta_{c,j}$ is unchanged, and the
ratio on $\zeta_c$ is only $M_{b,s+1}^{\Theta_c}$ when $s+1<q_c$.
For a cluster still to change, $M_{q_c}\le M_{s+1}$ in this
comparison. This too is paid by the exponential. The total
mixed scalar cost is bounded by
$C_\delta\sum_{s\ge b}V_s e^{-c'' M_s^\nu}\le C_\delta d^4$.

### 2.4. The remaining scalars and the coarser steps

The scalar of a **proper** one-group variable is harmless.
The numbers $n^J$ before merging are bounded by $\Xi_{q_c}^C$
by Expansion, Lemma 1(c) and (9)–(10). This includes the
unperformed part of a one-label subtraction. There are boundedly
many inner partitions. Below the merge the one-root arrays of
$\sigma_{c,S}$ use Expansion (13). For a scalar at the step
$s+1\to s$ use the scalar part of Columns (2) on that one root.
The scalar contribution of that step is at most
$C_j L^{-3}\Xi_{q_c}^C M_{s+1,q_c}^{-29/10}$ by (13) of
Expansion. The first factor is bounded and the last one
sums geometrically since $M_{s+1,q_c}\ge 3^{q_c-1-s}$,
as in the last paragraph of the proof of Expansion, Lemma 1.
Thus for each $c$ the total absolute cost of these numbers
after (8) is bounded by a constant. This does not require
cancellation between different $\sigma$ variables.

For a **full** insertion, at each position, include in its
number all the pure $\zeta_c$ scalars down through the step
ending at $u$. A prescribed subtraction may also contain terms
from below $u$. We can discard the whole resulting pure number
at $u$ in the following precise sense.

* For odd $X_c$ it is zero by parity.
* For even $X_c$ the subtraction in both copies can be changed
  by any common number at this position before expanding the
  product of differences. In particular choose it to cancel
  this number at the stop. It is independent of which other
  clusters occupy either copy. This follows by setting all
  other variables to zero in the connected step, including
  the exceptional part. More directly, a scalar on the full
  set of slots multiplies the exponential by $1+\alpha\eta_c$
  where $\eta_c$ is the product of those variables. Multiplying
  its nonconstant term by a term touching $c$ gives zero. After
  the change of variables the same statement holds with
  $\zeta_c$ and the extraction map of Expansion, Lemma 2.
  Thus it cannot alter a mixed entry. The adjustment may
  depend on both regulators.

The subtraction is used only inside the difference. Expanding
the list of differences now gives at most $2^{\#\{c\}}$ choices
of two complementary sublists. Each copy uses the same majorant
for its subset. There is no need for a lower bound on the
vacuum integral in any charge sector separately.

For the steps $u\le s<b$ multiply every final weight in (8)
at $b$ by
$$
                         \lambda=Q^{-16\delta}
$$
once, then use the same weights throughout these steps.
Every nonempty monomial gains at least $\lambda$. Thus the
norm $H_b'$ of the active arrays is at most $C\lambda$. The
fixed-numerical-profile recursion of Operators (14) gives
$$
 H'_s\le C_j L H'_{s+1}+\sum_{k\ge2}p_s^{k-1}(H'_{s+1})^k
       \le L^2 H'_{s+1},\qquad
 H'_s\le C\lambda M_{s,b}^2\le C Q^{-8\delta}.                       \tag{10}
$$
For this use $C_j L^{-17/20}\le1/4$ as there, and
$p_s\le C_\delta Q^\delta$ on this interval. The last estimate
closes the induction with $p_s H'_{s+1}\le1/4$.
All changed variables enter the arrays with even total parity
including their slots. The product test is applied to the
already evaluated arrays. Its bound is independent of the
number of distinct labels. The scalar map has the same upper
bound per root. Including the remaining marked cost at $u$,
the total logarithmic loss from (10) is at most
$$
       C\lambda \sum_{u\le s\le b}V_s M_{s,b}^2
       \le C d^4\lambda M_b^4
       \le C d^4 Q^{4-8\delta}.                                     \tag{11}
$$
The middle inequality uses $\sum_{s\le b}M_{s,b}^{-2}\le9/8$.

To recover all slots of cluster $c$, a monomial uses either
$\zeta_c$, a proper $\sigma_{c,S}$ with the missing $\eta$
variables, or just the $\eta$ variables. For a proper subset
at least one $\eta$ is required. Each case in (8) therefore
has weight at least
$$
                    (\lambda\rho_c)^{k_c}M_{b,q_c}^{\Theta_c}.
$$
We used $\theta_c\ge\Theta_c>0$ and $\lambda\le1$.
Apply (5), the scalar bounds, (11), and the absolute exponential
and packing estimates to the marked density, still with the
weights. Take out the inverse weights above and integrate
against the remaining reference probabilities, with the
original bra of norm one. The two copies and the choices of
sublists cost only a change in the constant in the volume
exponent. This proves (7).

For subsequent use let $\kappa(X_c)$ denote the product factor
in (7). For all allowed orders and a constant $C_*$ independent
of $\delta$, enlarging $C_\delta$ if necessary,
$$
   \kappa(X_c)\le C_\delta Q^{C_*\delta}
                   (Q/M_{q_c})^{\varpi_c+1/2}.                      \tag{12}
$$
In fact $\Xi_{q_c}^{C}\le C_\delta M_{q_c}^{\delta}$,
$M_b\le Q^{1+2\delta}$ and
$\Theta_c-\delta\ge\varpi_c+1/2$. One may use
$16 k_*+2\max_c\Theta_c+1$ for $C_*$.

## 3. A column with its end tests attached

We now work at infinite volume. Write $\mathcal D$ for the
span of the classes $[F]$ of separated smooth words strictly in
positive time. Time translation by $v\ge0$ acts there by
$e^{-vH}$. For a centered expression $Y$ of fixed parity supported
in a ball of radius $a/16$ about zero let
$$
             B_a(Y)[F]=[(T_{a e_4/2}Y)T_{a e_4}F] .
$$
Start with finite combinations of separated products of smooth
fields and numbers. The adjoint form on $\mathcal D$ is given
by reflection of $Y$ about its center, by translation and
reversal of field order, as in Operators §3. This identity
also proves descent on the null space by testing against
$\mathcal D$. It first holds on representatives and needs
no norm bound. Both maps preserve $\mathcal D$.

We require the following representation for $Y$ and its reflected
and translated copies at each center $z$. Up to a scalar, in
four-space expectations with all other factors away from that
ball, write it as a linear combination
$$
                 \sum_i b_i X_i,\qquad
                 \sum_i |b_i|\kappa(X_i)\le K .                      \tag{13}
$$
The $X_i$ are clusters as in §2 with $Q=1/a$, of the same parity,
and live within $a/16$ of $z$, including their output tests. Their
assigned points may move with $z$. Require the representations
only on separated words. Require that for each finite list of
positions and reflected images the representations can be
chosen together on a common further cutoff-then-period
selection, with the same cost bound. For example we can use the quotient
by $\mathcal N$ here. Each occurrence of (13) is a finite
combination for the fixed smoothing of any point masses.
An odd expression has no scalar. We allow the constant to
depend on the position in the even case.

**Column estimate.** For $\ell=1/2$ and $a=\ell/m$,
$m\in\mathbb N$ sufficiently large, the preceding conditions imply
$$
                        \|B_a(Y)\|\le C_\delta K .                   \tag{14}
$$
In particular no power of the reciprocal length is lost in
going from (13) to (14).

### 3.1. The two-copy form

For odd $Y$ work in the original space. For even $Y$ work
with $\Delta Y$ in the tensor product, on the span of products
of representatives. Reflection positivity follows for every
finite list by positivity of the tensor product of the two
Gram matrices, then restriction to the given combinations.
Fermionic end tests in one copy are allowed. There is no
odd interchange between copies in the differences. With
$S=e^{-aH}$ the two-copy slab operator is
$$
                     B_a(Y)\otimes S-S\otimes B_a(Y).
$$
Compress to the second vacuum to get $B_a(Y)$, since
$\omega(Y)=0$ and $S\Omega=\Omega$. When taking moments of
this difference we may test on $\psi\otimes\Omega$ throughout
as the starting vector. We need an upper bound for the
difference on those vectors only. In every use of (13) in
this product space the scalar disappears, leaving
$\sum_i b_i\Delta X_i$.

Let $T$ stand for the resulting operator in one or two copies,
and $T^\sharp$ for its reflected form adjoint on the common
representatives. Put $B=T^\sharp T$. For $n$ a power of two,
repeated Cauchy–Schwarz gives
$$
       \|T\psi\|^2\le
           \|\psi\|^{2-2/n}\langle\psi,B^n\psi\rangle^{1/n}.          \tag{15}
$$
We have suppressed the second vacuum. The moment is a sum
of words with two end tests and $2n$ alternating copies of
the insertion and its reflection, centered at times
$(j+1/2)a$, $0\le j<2n$. Use homogeneous end words in each
term, leaving the differences in the column unexpanded.
The left end lies strictly below zero and the right end
strictly above $2na$.

### 3.2. Reflections transverse to the column

Choose $h\ge0$ and $p=2^h$ so that $b'=\ell/p$ satisfies
$a\le b'<2a$. The column initially occupies the interior
of one transverse cube of side $b'$. In each spatial direction
use a grid of this pitch. In time use pitch $a$. Choose
the spatial offsets to place the column center within $b'/8$
of the middle of the initial intervals. Choose the temporal
offset within $a/8$ of zero. Every copy then has distance at
least $a/4$ to the corresponding faces. On each axis take
every $p$-th spatial or $m$-th temporal face to form the
larger grid of pitch $\ell$, starting at a face of the initial
box. Its spatial cell can be filled from that box by $h$
successive doublings in each spatial coordinate.

For precision the end words need not be disjoint from
the smaller grid. First partition each of their test functions
into a finite sum of functions supported in cubes of side
$\rho$, preserving the separations within each word.
Choose $\rho$ so small that for each resulting pair of words,
with at most $k_F$ little boxes in total, $3k_F\rho<a/8$.
On each axis a box excludes at most $3\rho$ of offsets if
we require margin $\rho$. The offsets above have available
length at least $a/4$. Thus for each term we can choose offsets
satisfying every margin. The final translation $2na$ is an
integer number of time pitches. The choices are independent
of $n$. Each spatial reflection in a small-grid face preserves
the grid and its margins.

Cut at the spatial face of the column box on the side to be
extended. Reflection Cauchy–Schwarz bounds the square of the
absolute expectation by the product of two absolute expectations.
One consists of end factors only with their images. The
other contains the entire column and its reflected column,
as well as the end factors on its side and their images.
Every factor lies strictly on its chosen side. Graded reversal
or regrouping gives only phases of modulus one. Use positivity
on arbitrary coordinate planes from Translations §4 and
the centered separated prescription of Symmetry §1.
If the two half parities disagree the original term vanishes.

The end-only expectation is bounded independently of $n$ by
Limits §5 and Translations §3, or a polynomial bound in $n$
would suffice. The tests belong to fixed boxes translated to
the two ends. Reflected images on opposite sides have the
positive margin just arranged, so no new collisions appear.
Apply the same operation at the new outer face, and complete
all three directions. The number of operations is $3h$, fixed
at fixed $a$. Calling an original term $W$ and the final term
$W_{\rm full}$ we get
$$
       |\omega(W)|\le C_{F,a}\,|\omega(W_{\rm full})|^{1/p^3}.        \tag{16}
$$
Here $\omega$ denotes the tensor product when appropriate.
The constants can include the finite sums over little boxes.
The new column contains $2np^3$ factors in a transverse
cube of side exactly $\ell$. Its end words are finite at
fixed $a$ and do not grow with $n$. We used **one-sided**
doubling on infinite space only when every column factor
was on the same side of the cut.


### 3.3. Expand after the reflections

Translate the full expression, still with the physical centered
fields, so that all larger faces lie on common link planes
of Limits §3. This is possible because $1/a_0$ is 32 times
a power of three. The infinite-volume expectation is unchanged.
Mark as exceptional the large cells that contain end pieces.
Their number is bounded independently of $n$. In them keep
the original smooth expressions, for now with fixed profiles.
Each such cell meets at most $mp^3$ column factors.

In the remaining occupied cells apply (13) at the new positions.
These expansions are legitimate successively since every other
factor is outside the expanded ball, also after earlier replacements.
They are identities in the common four-space functional. No
null representative has been set to zero on a finite torus.
The assigned points in distinct little boxes are separated
as in (6), including across adjacent large cells. We use
(13) for the physical translates and images. We do not
translate the tuned arrays by a fraction of their grid spacing.

Here is the large-cell estimate for any one term after these
expansions. Approximate its expectation by the original cutoff
limits at periods $d$ tending to infinity. For each finite
$n$ the list is finite. The numbers and tuning vectors of
the $X_i$ can be taken along the further selections of
Expansion §3, simultaneously for that list. For a reflected
cell take the coefficients reflected along with the expression.
They give exactly the same tuning and estimates at the reflected
points by the grid covariance used in Energy, Lemma 1.
We need compatibility for this one list, including all alternatives
in each finite sum. Separate choices of subsequence for its
individual positions would not suffice.
The choices of $d$ large compared with this fixed configuration
are made after $n,a$ are fixed. No quantitative rate of convergence
in $d$ or in the depth is invoked.

Apply the fixed-period chessboard inequality of Limits §4
on the grid of pitch $\ell$. This uses positivity of the
cutoff **limits**. Finite coefficient combinations can be
taken at those limits, with the coefficients obtained by
the preceding selection. The same inequality holds on the
two copies by the tensor product argument. For a cell containing
only the expanded factors use (7) on its reflected fill and
take the root of order $(d/\ell)^4$. The result is at most
$$
                 e^{C_\delta\ell^4 Q^4}\prod_{i\text{ in cell}}\kappa(X_i).
$$
For an exceptional cell the corresponding root is bounded by
a constant depending on the end tests, $a$ and the original
smoothed $Y$. Indeed expand just this cell into its finitely
many ordinary subwords. For its full fill use the fixed-cell
estimate of Limits §§3–4, with each separated field in its
own group, or Operators (11) with its fixed positive distance.
The cost of summing finitely many choices in each reflected
copy survives the root as just that finite sum. Centering
uses bounded numbers for these fixed tests by Limits (8)
and Translations. The two-copy version follows by expanding
the assignments to the copies as in §2.4. At fixed $a$ these
constants are bounded independently of $n$. Indeed the end
cells have only finitely many possible patterns up to
translations by multiples of $\ell$ and reflection. The empty
cell contributes one. This argument also supplies a way to
treat vanishing constant fills by the limiting rescaling
in Limits §4.

Return to four-space and sum the bounds of (13). The number
of occupied large cells in the column is at most $2na/\ell+2$.
At most $C_{F,a}$ factors have been omitted from the cost $K$
by the exceptional cells. For $K>0$ this gives
$$
 |\omega(W_{\rm full})|
    \le C_{F,Y,a,K}\exp\big(C_\delta\ell^4 Q^4(2na/\ell+2)\big)
                              K^{2np^3}.                             \tag{17}
$$
A zero cost can be treated by any positive upper bound.
Use (16), sum over the fixed end terms, and use (15).
The logarithmic volume cost after the roots is bounded as
$n\to\infty$ by
$$
          2C_\delta\ell^3 Q^4 a/p^3
             =2C_\delta Q^4 a(b')^3\le16C_\delta .
$$
All constants for the ends disappear. This proves (14) first
on $\mathcal D$ and hence by density. In particular the estimate
has no dependence on derivatives of the end vectors or on
the number of summands in (13) beyond the indicated sum.

## 4. One point and the remainder far from the boundaries

We use (12)–(14) with the local algebra of Energy §3.
Constants $C$ in exponents such as $C\delta$ below can be
chosen independently of small $\delta$. Multiplicative constants
may depend on it. We spell out the changes because estimates
with a fixed large power of $Q$ would lose (2).

The common-selection condition in §3 is used as follows.
Fix the finite configuration *before* choosing any limits of
the tunings. Use the bounded finite-dimensional vectors and
numbers of Expansion §3 for all positions at each needed level.
Include the countably many maps for the chains to arbitrarily
fine levels below. At each retained period take nested further
depth subsequences and diagonalize, then do the same along the
periods. If a basis is needed, take the finitely many basis
choices together and use multilinearity. The estimates used
below hold for every such joint limit. The original physical
expectations and the prescribed $D_r$ are unchanged. Only
the local representatives of the expansions are being chosen.

### 4.1. Cost of one field

Let $s_*$ be the first interior level with
$M_{s_*}\ge Q^{1+2\delta}$. By Expansion (6)–(7),
$M_{s_*}\le Q^{1+3\delta}$ for large $Q$. Take the smoothing
$\psi^{m,z}$ of Expansion §6 for any interior $m\ge s_*$.
For a field of weight at most $w$ we claim the bound
$$
     K\big(\overline O(V;\psi^{m,z})\big)
                     \le C_\delta |V| Q^{w+C\delta}                 \tag{18}
$$
in (13). Here $K(\cdot)$ means an achievable upper bound.

First project along the null space as in Expansion §6. The
projection does not raise the largest weight. For a unit vector
of weight $v\le w$ use the telescope Energy (14), now beginning
at $s_*$. In a given position this is
$$
 \overline O(V;\psi^{m,z})
    =\overline O(V^{[s_*]};\psi^{s_*,z})
                       +\sum_{s_*\le n<m}\mathsf Y_n
                    \quad\text{modulo numbers}.                     \tag{19}
$$
Here and below sums over successive interior levels omit the
intervening levels. The bounds for the maps in Expansion
(21)–(24) do not require any choice of the first interior
level except that it be sufficiently large. The components of
$V^{[n]}$ at weight $v'$ are bounded by
$C_\delta\min(1,a_n^{v'-v-\delta})$, using the backward chain
from the smoothed test. Thus the first term of (19) in thin
units is a sum with total absolute coefficient at most
$C_\delta M_{s_*}^{v+C\delta}$. This is the conversion of
Expansion, Proposition 2, and (25), including the factor
$a_n^{-|\gamma|}$ on derivatives of the rescaled profile.
Use one-label clusters of the lowest allowed order $w_0-1$
for this term. Their output vector is zero. Their numbers
disappear in (13).

For $\mathsf Y_n$ use the one-label clusters of order $v$
from (21)–(24) in the space through weight $v$. As in Energy
(14)–(15) their total absolute coefficient is bounded by
$C_\delta M_n^{v+C\delta}$. In fact the contribution of weight
$v'$ costs at most $C_\delta a_n^{-v'-\delta}|V^{[n^+]}_{v'}|$
up to powers of $\Xi_n$, where $n^+$ is the next interior level.
Bounds involving $a_{n^+}$ instead of $a_n$ lose only an
arbitrarily small power by Expansion (7). These are local
statements about smooth expressions at the indicated place.
All supports fit within $a/16$ at large $Q$ since
$a_{s_*}/a\le a_0 Q^{-2\delta}$.

By (12), dropping a nonpositive power of $M_{s_*}/Q$ on
the first term, the total cost is at most
$$
 C_\delta Q^{C\delta}\left(
     M_{s_*}^{v+C\delta}+
       \sum_{n\ge s_*} M_n^{v+C\delta}(Q/M_n)^{v+1/2}\right)
   \le C'_\delta Q^{v+C'\delta}.
$$
For this use $C\delta<1/4$ and $M_{n^+}\ge3 M_n$. This gives
(18) with the same estimates at every reflected position.

Use (14), then take $m\to\infty$ at fixed $a$. The matrix
elements on representatives converge by Expansion, Proposition
3. The bound extends to the whole space. The operator at the
center of the slab is $e^{-aH/2}\overline O(V;\delta_0)e^{-aH/2}$
by the time translation convention of Operators, Lemma 2.
For $t$ small choose $a=\ell/m'$ with $t\le a\le2t$ and
use the contractions $e^{-(t-a/2)H}$. For larger $t$ keep
one admissible width. Spatial translations are unitary.
Taking $\delta$ small proves the first bound of (1).

### 4.2. The subtraction at a prescribed position

Let $0<\alpha<1/4$ and take $t\ge r^{1-\alpha}$.
Use $a$ as above and $\delta<\alpha/8$. For large $t$ fix
a small admissible $a$, using the extra heat outside. Let
$q=q(r)$ be the interior level of Expansion (7). Then
$$
             M_q\ge Q^{1+2\delta},\qquad
             r\le a_q\le C_\delta r^{1-\delta} .                    \tag{20}
$$
Indeed $M_q$ is at least $c_\delta r^{-1+\delta}$ and
$Q\le C r^{-1+\alpha}$. After decreasing $r_0$ there is room
in $a/16$ for the entire configuration and all the output tests
used below.

At a fixed center $z$ let $A_r^{(m)}$ and $R_r^{(m)}$ be the
approximations with each point replaced by $\psi^{m,x}$ at
that point, including the point on $D_r$, and subtract the
mean of the smoothed product. For $m$ sufficiently large at
fixed $r$, use the local identity of Energy (16) with order
$U=\varpi+1$. In the notation of (13) this writes the product as
$$
     \sum_j b_j X_j + \overline O(D^z;\psi^{q,z})
                               +\text{a number},
$$
where the $X_j$ are of order $U$ at $q$,
$\sum |b_j|\le C_\delta\Xi_q^C a_q^{-\Sigma-\delta}$
and $|D^z_v|\le C_\delta r^{v-\Sigma-\delta}$ for $v\le U$.
These bounds use the admissibility of the fine labels of
Expansion (24)–(25) and the summable weights of their levels.
For the same physical product at a new center we make this
choice again. This is why the expansion was postponed until
after all the short translations and reflections in §3.

Run the forward chain in Energy, Lemma 3 from $D^z$ at $q$
to $D^{(m)}$ at $m$. The component bounds are
$|D^{(n)}_v|\le C_\delta r^{v-\Sigma-C\delta}$. At each step
there are one-label clusters of order $U$ at $n$, with total
absolute coefficients bounded by
$$
          C_\delta\Xi_n^C
             \sum_{v\le U} r^{v-\Sigma-C\delta}a_n^{-v-C\delta}.
$$
The final difference is the field on
$E=\Pi(D^{(m)}-D_r)$ plus a number, with
$$
                         |E|\le C_\delta r^{U-\Sigma-\delta}.        \tag{21}
$$
We recall the quantifiers in (21). Extend the chain for this
fixed initial **smoothed** product to infinite level and call
its limit $D'$. Its tail at $m$ is at most $C_r a_m^{1/2}$,
uniformly in the position. The finite separating tests in
Expansion §6 applied to $D'-D_r$ give the difference of the
two product covariances integrated against those fixed tests,
plus $O_\delta(r^{U-\Sigma-\delta})$. This follows by (2)
of Expansion for the original product and the higher order
comparison for the smoothed product, as in Energy, Lemma 3.
The product covariance difference is independent of the choice
of the local grids after translating the product and detectors
together. It tends to zero at fixed $r$ by Expansion,
Proposition 3(c). Thus we may choose $m_0(r)$ uniformly in
$z$ before the column length is allowed to grow. Only the
detector separation in the physical quotient has been used.

Now apply (12). The first sum costs at most
$$
       C_\delta Q^{C\delta} \Xi_q^C a_q^{-\Sigma-\delta}
                        (Q/M_q)^{U+1/2}.
$$
The forward chain costs at most
$$
 C_\delta Q^{C\delta}
     \sum_{v\le U} r^{v-\Sigma-C\delta}
         \sum_{n\ge q} M_n^{v+C\delta}(Q/M_n)^{U+1/2} .
$$
In both estimates bound powers of $\Xi$ by an arbitrarily
small power of $M$. For $C\delta<1/4$ the inner sum is bounded
by a constant times its first term. Use $Q/M_q\le1$ to drop
the extra half power, then (20) and $v\le U$. Both estimates
are at most $C_\delta Q^U r^{U-\Sigma-C'\delta}$, where $C'$
depends only on the finite weight and order bounds. In this step
$Q^{C\delta}\le C r^{-C\delta}$, and replacing $a_q^{U-v}$
by $r^{U-v}$ loses at most $C_\delta r^{-(U-v)\delta}$.
Finally (18) and (21) give the same bound for the last field.
The very same calculation holds after reflection, with the
transformed fields and coefficient, since the separated
estimates and component bounds are covariant with common
constants.

Apply (14) and then the point limit of Expansion, Proposition
3(c) at fixed $r,t$ on separated matrix elements. With the
extra outside heat this proves
$$
        \|e^{-tH}R_r e^{-tH}\|
           \le C_{\alpha,\eta}t^{-U} r^{U-\Sigma-\eta}
              \qquad(r^{1-\alpha}\le t\le1) .                       \tag{22}
$$
Here $\alpha$ is any fixed small positive number and $\eta$
can be arbitrarily small, by decreasing $\delta$ afterwards.
The smoothed estimates use the slab operators before the
point limit. The notation on the left is justified by the
identification of the product in the next section or by Energy
(4) on the common dense representatives.

## 5. Products at separated points

We give the argument bridging large and small external energies.
Its use of spacelike locality concerns the actual fields on their
common smooth energy domain, including odd fields. The one-point
bound alone would not justify multiplying forms at equal times.

For $k\ge2$ choose $-1<s_1<\cdots<s_k<1$ with gaps bounded
below in terms of $k$. Use $U(x)=\exp(\mathrm i x^0 H-
\mathrm i\mathbf x\cdot\mathbf P)$ for translation in this paragraph.
Temporarily smear each field by a nonnegative, real, smooth
unit-integral spacetime mollifier centered at $(0,r\mathbf c_i)$
and supported within distance $\epsilon$ of it. We write $\Phi_i$
for this real-time operator. For $z=x+\mathrm i y$ with $y>0$ put
$$
 F_+(z)=e^{-(t+s_1 y)H}\Phi_1(s_1x)
    e^{-(s_2-s_1)yH}\Phi_2(s_2 x)\cdots
    e^{-(s_k-s_{k-1})yH}\Phi_k(s_kx)e^{-(t-s_k y)H},
$$
where $\Phi_j(v)$ is the real time translate. This is the ordered
product with complex time parameters $s_j z$ between two copies
of $e^{-tH}$. In the lower half-plane reverse the order and
include the graded reversal sign. In that order the internal
heat lengths are again positive. Work in a disk of radius
$2b_0$, $b_0=c\min(t,r)$, choosing $c>0$ sufficiently small
for the exterior heat lengths to be at least $t/2$ and for
all the real shifts to preserve strict spacelike separation
when $\epsilon<b_0/4$. The choice only uses the given lower
bound for the distances of the $\mathbf c_i$.

These products are weakly holomorphic on their respective half
disks. In the factored expression the real parts combine with
the adjacent heat factors to give complex exponentials with
strict decay. On compact subsets their spectral derivatives
absorb every fixed graph power. For fixed mollifiers the
fields are continuous on the smooth energy domain with
polynomial graph bounds by Operators, Theorems 1–3. The
exterior heat maps into this domain and the inner heat tends
strongly to the identity in every graph norm. Thus the matrix
elements extend continuously to the real interval. The two
values agree there by graded locality of these smeared operators.
Morera's theorem joins them to a single holomorphic function
on the disk, in each matrix element.

On $|z|=b_0$, $y\ne0$, split each intervening heat factor in
half. Every field has at least $c_k |y|$ of heat on each side,
with $c_k>0$. By the first line of (1) and unitary translation
covariance the norm is at most $C_\eta |y|^{-\Sigma-\eta}$.
Indeed the field between these heat factors is the integral
of the translated point form, by Operators, Lemma 2(a) and
the real-time smearing prescription there. This costs the
$L^1$ norm of the mollifier only. Extra heat is a contraction.

Use Cauchy's formula on this circle for
$(1-z^2/b_0^2)^J F(z)$ with an integer $J>\Sigma+\eta$.
On the circle the absolute value of the extra factor is
$(2|y|/b_0)^J$. It gives an integrable bound independent of
$\epsilon$ at both points on the real axis. At the center the
factor is one. Taking matrix elements on unit vectors gives
$$
                         \|F(0)\|\le C_\eta b_0^{-\Sigma-\eta}.
$$
There is no uniform graph bound assumed for $\Phi_i$ as
$\epsilon\to0$.

For clarity, in the open half disks the smeared products have
a limit for each $z$ as the mollifiers shrink. Each single
field with strictly positive heat on both sides is norm
continuous in its translations. This follows by reserving
half the heat and using $|\mathbf P|\le H$ for the remaining
translated semigroups. Split the inner factors as above.
The same Cauchy integrals therefore converge on $|z|<b_0/2$,
uniformly on compact subsets, after division by the nonzero
polynomial there. The value at zero is independent of the
mollifiers. On the positive imaginary radius the limiting
matrix elements between separated Euclidean representatives
have the distinct ordered Euclidean times $s_i y$, by Operators
(26) and the intervening semigroups. At $y=0$ they are the
equal-time separated product by continuity of the Schwinger
function, Operators, Lemma 2(b)–(c). One can first use end
words in strictly ordered Euclidean times and then use
density as in Operators §6. This identifies precisely the
form in Energy (4), without imposing a new prescription for
coincident fields. For $k=1$ use the single-field statement.
This proves the second line of (1) and, by taking vacuum
matrix elements with $t=r$, the estimate
$|\omega(A_r)|\le C_\eta r^{-\Sigma-\eta}$.

## 6. Interpolation in the two lengths and the endpoint

Let $V_*=\max(\Sigma,U-1)<U$. For each sufficiently small
$\zeta>0$ the point and product bounds just proved and the
component bounds
$|(D_r)_v|\le C_\zeta r^{v-\Sigma-\zeta}$ imply
$$
 \|e^{-tH}R_r e^{-tH}\|
 \le C_\zeta r^{-\Sigma-2\zeta}
 \begin{cases}
   1 & r\le t\le1,\\
   (r/t)^{V_*+\zeta} & 0<t<r .
 \end{cases}                                                        \tag{23}
$$
For each component use
$r^{v-\Sigma-\zeta}t^{-v-\zeta}
=r^{-\Sigma-2\zeta}(r/t)^{v+\zeta}$.
In particular the distinction between $U-1$ and $U$ remains
visible above the collision energy.

For $r\le t\le r^{1-\alpha}$ the cost of inserting the factor
$(r/t)^U$ on the first line of (23) is at most $r^{-\alpha U}$.
Choose $2\zeta+\alpha U<\eta$, and combine with (22).
This proves the third line of (1). To obtain (2) take $t=1/E$,
using $\|P_E e^{H/E}\|\le e$ twice.

Finally decompose the spectrum of $1+H$ into the intervals
$[2^j,2^{j+1})$, $j\ge0$, with projections $B_j$.
For blocks $B_j R_r B_l$ with $l\le j$, insert $t=2^{-j}$
and absorb a factor at most $e^2$ per side. The same bound
holds for the other triangle, interchanging $j,l$ and using
the larger index for $t$. With both powers $(1+H)^{-U}$,
the smaller index contributes the summable factor $2^{-lU}$.
For the larger index at $2^j\le r^{-1}$ use the third line
of (1) with loss $\eta/2$. The remaining factor is at most
$C_\eta r^{U-\Sigma-\eta/2}$. Summing over those $j$ costs
$O(1+\log(1/r))$. At $2^j>r^{-1}$ use the second line of
(23). The remaining sum is bounded by
$$
 C_\zeta r^{U-\Sigma-2\zeta}
      \sum_{2^j>1/r}(2^j r)^{-(U-V_*-\zeta)} .
$$
Choose $\zeta<\min(U-V_*,\eta/4)$. The sum is geometric,
and the earlier logarithm is absorbed by the reserved loss.
Thus the block series converges absolutely in operator norm,
agrees on finite energy vectors with the original weighted
form, and proves (3). This proof uses a single logarithmic
loss at the transition. Using the far bound up to arbitrarily
high energy would give a divergent sum.

## 7. Application and scope

For the chiral square at order six, (2) gives
$$
             \|P_E R_r P_E\|\le C_\eta r^{1-\eta}E^7 .
$$
It vanishes for a growing energy window $E=r^{-\beta}$ whenever
$0\le\beta<1/7$ by choosing $\eta<1-7\beta$. More generally
any $\beta<(U-\Sigma)/U$ is allowed. The power in (3) works
for the point remainder itself. Derivatives that increase
the weights require the corresponding new order.

The constant in the operator norm is common before
disintegration. Under Sectors, Theorem 3 and the identification
of decomposable heat matrix elements, the same inequalities
hold in almost every sector for each fixed list. For a countable
collection take one common full-measure set. If extending a
parameter family further, require the continuous versions,
as in Energy §6. At a spectral endpoint one can take decreasing
rational energy cutoffs and use strong convergence of the
projections together with (3) on each bounded energy subspace.
The centering in (1)–(3) is the one of the **common** theory.
Shifting a field by its individual sector mean requires
expanding the products with that shift.

These estimates address the local expansion in the mass-gap
argument. They do not give small-energy suppression of the
unsubtracted physical fields. In particular the powers for
dilations to long distances, the existence of a supersymmetric
vacuum, chiral nonvanishing, and the hypotheses of the input
integration and reflection estimates remain separate questions.
No unconditional mass gap or grading change follows here.

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
