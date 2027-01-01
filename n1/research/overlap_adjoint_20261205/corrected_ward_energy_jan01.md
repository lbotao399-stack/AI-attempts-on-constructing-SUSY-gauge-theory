# The corrected marked expansion on the physical energy domain

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E15.2 and E16.2 upstream.
Li Botao, operator. OpenAI Codex GPT-6 /root/energy_source, 1 January 2027.
All inputs pinned to [main c0acad9ce14bbab6b79b84128e6fcccfd19fa138](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c0acad9ce14bbab6b79b84128e6fcccfd19fa138).
No grade action.

**Result.** On the corrected common family, with the local inputs of §1,
[Expansion (2)–(3)](overlap_schedule_expansion_dec27.md) and
[Energy norm (3)–(6), (20)](overlap_schedule_expansion_operators_dec27.md)
hold at each fixed order on the original centered fields. In particular for
a compact set of distinct spatial sites $c_i$, $A_r$ the ordered product
at $rc_i$, $\bar\sigma=\sum_i\bar w_i$ the sum of the input tops, and
$\varpi$ in the parity of the product, the actual form on almost every
sector satisfies
$$
 \left\|(1+H_\lambda)^{-l}
 [ A_r-\omega(A_r)1-\overline O(D_r^{\rm eq};\delta_0)]
 (1+H_\lambda)^{-l}\right\|
 \le C_l r^{\varpi+1-\bar\sigma-\varepsilon'} .                       \tag{1}
$$
Here $H_\lambda$ is the sector Hamiltonian, $\omega$ the A expectation,
$D_r^{\rm eq}$ the equivariant local coefficient of Energy norm (20),
and $l$ is sufficiently large at the fixed order and $\varepsilon'>0$.
The sector index $\lambda$ is suppressed on the fields. The number and
local vector are common, including at all translates of a given shape.
There is one full-measure set for the assertions at every fixed finite
order. The exponent need not be positive at an order below the engineering
sum. Only $H\ge|\mathbf P|$ is used for the spectral estimates.

Two points require care in the earlier argument. Its complete and split
cluster terms can be the **same microscopic monomial with different weights**.
Section 2 makes the many-cluster induction well defined. A direct integral
of single fields does not by itself identify the simultaneous point product.
Section 5 supplies the passage with both heat margins present.

## 1. Inputs and order of limits

Use the fitted one-adjoint Majorana half-overlap at zero mass and angle,
positive exponent, original orientation and collar, four AP spin axes,
periodic SU(2) links and trivial imposed center. Use both physical and
comparison maps with the corrected common frame. The comparison is internal.
The original raw polynomial, all saturations and one original signed
vacuum division remain in the physical law A. Take the cutoff limit for
each fixed selected period and then the selected periods, with the
almost-every-coupling and [corrected vacuum selection](vacuum_pressure_common_zeros.md).
Take vacuum energy density $e=0$. Use the cited extensions
of the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
in particular Proposition 118.6 and Lemmas 118.7, 125.5, pp. 954–955
and 1020–1022, blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Here is the precise level of re-entry. Retain these local contracts on
the corrected trajectory, with the hypotheses of their cited proofs.

* The [corrected high columns §§1–4](../actual_direct_consumer_high_column_revalidation_20261231/corrected-full-schedule-columns-high-readings.md)
  give [Columns (2), (3), (6)–(10)](overlap_schedule_columns_dec26.md)
  for the actual increasing schedule. The principal readings are taken
  on the protected common chart. Every additional comparison path
  carries its true seed, guard and owner. All post-ratio costs on such
  terms are included in the delay for both adjacent indices. A cost
  depending on the already chosen ratio cannot be put in the leading
  pre-ratio constant $C_j$.
* Use [corrected Products §§1–3](../actual_corrected_high_products_joint_sources_20261231/higher-fixed-weight-Products-and-residual.md)
  and [profiles, reflection and volume §§1–4](../actual_corrected_high_products_joint_sources_20261231/higher-profile-derivatives-reflection-volume.md).
  This includes the absolute rooted sum of evaluated insertions in
  [Products (7)](overlap_schedule_products_dec26.md), the level-zero
  normalized estimate in [Limits §3](overlap_schedule_limits_dec26.md)
  and its §4 chessboard bound after cutoff removal. In (7) one needs
  the geometric sum with the exponential divisor, obtained from
  $p^p/p!\le e^p$ for $p$ factors. Merely knowing separate bounds with
  unrestricted constants $C_p$ would not suffice. The derivative order
  on the physical arguments is shared by the product. New frame
  comparisons change neither the external label set nor its parity.
* Use the single-label and short-window estimates of
  [Short §1, Lemma 1](overlap_schedule_short_distance_dec26.md),
  [Generation §§2–4](overlap_schedule_generation_dec26.md) and the
  [corrected thin charge and symmetry comparison §§1–3](../actual_corrected_common_gap_original_antecedents_20261231/original-all-high-Symmetry-thin-charge-matrix.md).
  In particular the thin reading, its free comparison and the finite
  detecting words must be those of the corrected A columns. No old
  numerical field matrix is identified with a corrected one.
* For the spatial interpretation use the common $e=0$ local field,
  cone, covariance, charge and commutant conclusions of
  [Operators §§3–7](overlap_schedule_operators_dec26.md) and
  [Sectors, Theorems 1–4](overlap_schedule_sectors_dec26.md) on the
  same A carrier. Their smooth-field column input is the smooth-label
  case of §3 below. Only the original separated action is required.

The [31 December high expansion review](../actual_corrected_common_gap_original_antecedents_20261231/original-high-Expansion-and-spatial-EnergyNorm.md)
is used for the local estimates and the identification of the charts.
The proof below does not assume its global graph remainder.

## 2. Linear propagation and the two readings of a merged monomial

In this section use the scale notation of Expansion §§2–4, including
$\epsilon=1/100$, $\Xi_q=\exp((1+\log\log x_q)^7)$ and $M_{i,s}=a_i/a_s$.
For each small $r$ take an interior $q$ by Expansion (7), so $r\le a_q$
and $a_q/r$ and $\Xi_q^C$ cost at most $r^{-\delta}$ for every fixed
$\delta>0$ eventually. Noninterior runs have length at most $9K_q$
with the same guarded plateaux. Their log ratio is bounded by
$C(1+\log\log x_q)^{5+1/10}$, below the exponent in (7).
For finitely many labels of (8) separated by $c\sigma a_q$, a cross
entry at $s\ge q$ retains a descendant of each support. Its cover is at
least $c\sigma M_{q,s}^{19/20}/b_q$. Once $M_{q,s}$ exceeds a sufficiently
large fixed power of $\sigma^{-1}b_q(1+\log\log x_q)^8$, the cover pays
$M_{q,s}^{9/10}$ and all polynomial losses. The first such ratio is at
most $\Xi_q$ using (7) and $\sigma^{-1}\le\Xi_q^{2/\sqrt{1+\log\log x_q}}$.
The lower intervening linear steps cost at most the square of that ratio.
At fixed arity a nonlinear split occurs at most $k-1$ times on any
partition tree of $k$ labels. This gives the bounds of Expansion Lemma 1,
including $O(\Xi_q^C)$ for the total emitted joint scalars. For a single
label below $q$ use the total one-child norm $C_jL^{-3}$, including its
scalar. The sum over roots has already been taken there.

At $q$ use the full density $e^E\mathcal P(K)$ of Expansion (9).
A regular block uses the signed partition sum in (10), including $n^J$.
A block using exceptional entries consists of **all** the disjoint
inner exceptional members of this cluster in that packing, plus the
regular partition of the remaining inner labels. Join its core and all
meeting members into connected components as in Expansion Lemma 2.
Expanding those components recovers the unique original packing and
its original flags. The extra root used for estimating the cover must
not create a new exclusion in the original packing. A core of cover
$n$ meets at most $C(2b_q+1)^4n$ sites. The absolute unmarked hit bound
$Ce^{-cS_q^2}$ gives at most $e^{n/8}$ after the delay, paid by spare
cover. The corrected comparison terms are already included in that
bound. One gets the merged array cost $\Xi_q^C$ of (12).

For a whole cluster $c$ tune the subtraction $O(d,\psi)_o$ in A.
For clarity the single-root argument does not use a lower bound on
any physical excitation energy. In Generation (6) take $B_s=0$.
For an array of size $b$ at $q$ the remainder after projection and
the emitted low readings satisfy
$|Q_s|+|z_s|\le P_q^C b M_{s,q}^{-\theta}$,
$\theta=\varpi+1-\epsilon$, since the zero-reading step costs
$C_j L^{-\varpi-1}$ and the relative factor is at most $C_j L^{-\epsilon}$.
If $\ell_\varpi=0$, the low coordinates obey
$$
 |c_s|\le P_q^C b M_{s,q}^{-\theta}
       \sum_{i<s} M_{i,s}^{\varpi+\epsilon/2-\theta},
 \qquad \varpi+\epsilon/2-\theta=-1+3\epsilon/2<0 .
$$
For a unit test vector $d$ the one-label comparison at $q'$ of
Generation Lemma 2 gives, for every $w'\le\varpi$,
$$
 |(\mu_\psi d)_{w'}|
 \le P_q^C\big(R^{w'-\theta}+R^{w'}|\ell_\varpi(G^\psi(d))|
                         +R^{-3}+R^{w'-2\varpi}\big).
$$
Here $R=M_{q',q}$, $P_q^C/R^\delta\to0$ for any $\delta>0$ and
$\int\psi=1$ makes $\mu_\psi$ unipotent. A unit vector cannot give
vanishing left sides in every dimension. Thus the square map has
least singular value at least $P_q^{-C}R^{-\varpi}\ge\Xi_q^{-1}$
for large $q$. Inverting it on the merged reading proves (14).
With no readings the lowest-weight bound suffices. This proof uses
only the single-label comparison for the tuning, even at large arity.

### Thin coefficients needed by Ring

For the thin profiles $\sigma=1$ with disjoint supports, use $P_q$
in place of $\Xi_q$ in the **input** bounds and the packing estimate
by Short Lemma 1 and Expansion Lemma 1. We need the following
stronger conclusion than a small separated error. For normalized
$|c_i|\le1$ the tuned $d$ at top $\varpi$ obeys
$$
 |d|\le P_q^C,\qquad
 |d-\mu_\psi^{-1}(\widehat\tau^{\,0})_{\le\varpi}|
       \le P_q^C R^{-1/2}.                                         \tag{2}
$$
Here $\widehat\tau^{\,0}$ is the nonconstant Taylor reading of the
full free Wick product in Expansion (3). The order below the first
weight has empty output. For the other orders the proof follows.

At $t=q+2K_q$ use Short §§2,6 with the same corrected columns.
The difference of a prepared singleton and its raw reading at
$q\le s\le q+K_q$ is bounded by
$P_q^C M_{q,s}^{c_w} M_{s,t}^{-1/20}$ by Short (26)–(27).
The single difference in each product of the higher-label recursion
is multiplied by the cross cover from §2 at $s\ge q+K_0$.
At $s>q+K_q$ use the cross cover on both terms separately.
The bounded number of splits and the lower product of step
constants through $q+K_0$ cost $P_q^C$. Scalar output is summed
with its original marked support. Thus the raw replacement at
$q$ costs $P_q^C L^{-K_q/20}$ in the total mixed and scalar norms.

By Short Lemmas 2–3 the raw window through $q'$ is flat up to
$P_q^C\varepsilon_q^2$, with the covariantized regular forms and
the original corrected failure terms included in the error.
Here $\varepsilon_q=\exp(-(1+\log\log x_q)^4)$. The fixed-degree
polynomial cutoff in Short (16) can be taken for the total number
of letters and the output reading, for example with the input
weight bound increased to $\max(w,\varpi)$ and degree
$\lfloor 2k\max(w,\varpi)/3\rfloor$. The growing $J_s$ exceeds
all these **fixed** orders throughout the interior window eventually.
Thus for general fixed $k$ one uses the flat polynomial estimate
of Short, not a many-label assertion from Generation Lemma 2,
whose statement stops at four. Only its single-label reading and
linear open map are needed after merging.

For a singleton the compensating number at $q$ comes from the lower
levels. In the window a single flat Wick polynomial emits no scalar.
The remaining levels $s<q-K_q$ cost at most
$P_q^CL^{-29K_q/10}$ by (13) of Expansion. For larger subsets the
flat emitted numbers above $q$ must be retained. At the common root
the products of covariantized forms use the union of their supports,
and changing the reference frame costs $P_q^Ct_q$, within the
window error. The terms in exceptional clumps have a marked
exceptional factor and satisfy the same error by the core bound.
Consequently the merged flat expression including numbers is
$$
 \sum_{\pi}\pm\prod_{J\in\pi}(P_q(J)+n_q^\flat(J))
       =\mathcal E_{q}\cdots\mathcal E_{t-1}
                      \left(\prod_i {:}p_i{:}_t\right)
$$
in the notation of Short (18). The equality is coefficient
extraction of the exponential of the flat cumulants. Below $q$
the whole word flows as one insertion. With $\mathsf T$ the
composed linear open map from $q'$ to $t$, the Wick covariance
identity $C_t=\mathsf T C_{q'}\mathsf T^{\rm t}+N$ of Generation
(10) gives the result at $q'$ up to a number as
$$
 \sum_g \pm {:}p_g\circ\mathsf T{:}_{q'} .
$$
The sum is over **all** partial pairings between different
factors, including the empty pairing. Each line is a full $C_t$
line. The sign is that of the actual odd permutation. Restricting
to graphs connected by $N$ would instead read one cumulant.
Terms with no unpaired letters are scalars and do not enter the
positive-weight reading.

Apply the linear $\mathcal R$ and unipotent $S$ of Generation §4
through order $\varpi$. Exponential cover bounds all fixed field
moments in the reading by $P_q^C$. In the open polynomial transport
each strict lowering $w'\to w''$ contributes the summable factor
$M_{q',s+1}^{-(w'-w'')}$, so
$\|\mathcal R\|+\|S\|+\|S^{-1}\|\le P_q^C$. By Short Lemma 3(d)
on the fixed separated supports the line and profile quadrature
errors in the fixed Taylor coefficients cost at most
$P_q^C C'_j L^{-2K_q}$. The remaining window errors
$P_q^C(\varepsilon_q^2+L^{-K_q/20})$ are below $R^{-2\varpi}$
for large $q$ by Generation (2). Thus for the whole merged **A**
insertion before subtracting $O(d,\psi)_o$ we get Expansion (15),
$$
 \mathcal R\widehat G_{q'}(c)
      = S\operatorname{diag}(R^{-w'})\widehat\tau+O(R^{-2\varpi}),
 \qquad |\widehat\tau-\widehat\tau^{\,0}|\le P_q^C R^{-3}.
$$
The same statement for the single output profile has leading
coefficient $\mu_\psi(d)$ and error multiplied by $|d|$, by
applying it first to unit vectors. Since the tuned difference
has zero reading $\ell_\varpi$, the linear zero-reading estimate
above bounds its $q'$ norm by $P_q^C(1+|d|)R^{-\theta}$.
Undo $S$ and multiply each component by $R^{w'}\le R^\varpi$.
This gives
$$
 |(\widehat\tau^{\,0})_{\le\varpi}-\mu_\psi(d)|
 \le P_q^C(1+|d|)
       (R^{\varpi-\theta}+R^{-\varpi}+R^{-3}).
$$
As $\varpi-\theta=-1+\epsilon$, the factor multiplying $1+|d|$
times $\|\mu_\psi^{-1}\|$ is at most $1/2$ eventually.
Absorb the $|d|$ term, using the bounded fixed free coefficient,
and then apply the same inequality again to obtain (2).
Inserting the preliminary bound $\Xi_q^C$ for $|d|$ into this
last error would lose the conclusion.

**Weight repair.** In Expansion (18)–(19) the printed identification
$\zeta_c=\prod_{i\in c}\eta_{c,i}$ must be made at the appropriate
stage. Already for two labels the product of their outer weights at
$s<q$ is $\rho_c^2 M_{0,q}^{2\theta}$. The tuned weight is
$\rho_c^2 M_{s,q}^{\theta-\epsilon/2}$. Their ratio can grow without
bound. No multiplicative weight on the identified monomial takes
both values. In particular a large outer weight cannot be demanded
of the isolated tuned term.

Use the same symbols as **separate generators** during the estimate.
For each cluster use the following finite supercommutative algebra.

1. Give $\eta_{c,i}$ its original singleton index, $\zeta_c$ the full
   list, and $\sigma_{c,S}$ its nonempty proper sublist. The parity
   is the sum of those of the carried slots. Products meeting an index
   twice are zero. Two proper $\sigma$'s of the same cluster also
   multiply to zero. Impose no other identifications of monomials.
2. Send the generators to $\eta_{c,i}$, $\prod_{i\in c}\eta_{c,i}$
   and $\tau_c\prod_{i\in S}\eta_{c,i}$, respectively, in original
   order. This is a homomorphism with $\tau_c^2=0$, $\tau_c$ even.
   In particular its kernel can be nonzero. The projection evaluating
   $\tau_c$ at one on its squarefree basis is only **linear**.
3. At the merge give the complete inner coefficient, its subtraction
   and its scalar the generator $\zeta_c$. Give the partial ones the
   proper $\sigma$ and retain the singletons of outer entries.
   All further integrations commute with the homomorphism by finite
   coefficient expansion. A later merge in another cluster works over
   the previous algebra, since its regular and packing identities
   hold over any such coefficient algebra. Unmarked denominators
   have the unchanged constant term. Apply the linear projection
   only after the complete density has been assembled.

Consequently at the terminal full-list extraction one cluster contributes
one complete generator, one proper generator and all complementary
singletons, or only singletons. Each occurrence carries the actual
permutation to the original order, with the reporting convention of
Products §2 applied once. There are $1+(2^k-2)+1=2^k$ alternatives.
The weighted absolute coefficient sum is submultiplicative on this
algebra since every surviving product has the product weight.
No pure one-group array below $q$ contains an outer singleton.
Its second group cannot disappear in a step since the sources are
external. Scalars retain their source indices. The only one-group
possibilities are therefore the complete and the proper generators,
and each flows linearly. This last assertion would fail on prematurely
setting $\tau_c=1$.

## 3. Arbitrarily many separated groups and a translated residual

Use the costs of Energy norm §2 with mutual distance $\varepsilon$.
Take $l_0$ minimal with $M_{0,l_0}\ge C_1\varepsilon^{-2}$. By the
subpower bound on the ratios, $M_{0,l_0}\le C_2\varepsilon^{-3}$.
For each short group $M_{0,q_c}\ge\varepsilon^{-4}$.
At $s\ge l_0$ a root of cover $n$ can see at most $C(1+n)^4$ groups,
by choosing one descendant point per group in distance
$C(1+n)b_sa_s$ and packing disjoint balls of radius $\varepsilon/2$.
A connected cover meeting $m\ge2$ groups satisfies
$$
 n\ge c(m-1)\varepsilon/(b_sa_s)
    \ge 2c_0(m-1)M_{0,s}^{9/20}.
$$
Indeed a spanning traversal of the cover costs at most $Cnb_sa_s$,
whereas consecutive first visits to different groups cost at least
$\varepsilon$ each. Use $b_s\le CM_{0,s}^{1/20}$ and
$\varepsilon\ge C_1^{1/2} M_{0,s}^{-1/2}$. Cluster anchor moves at a
merge are at most $Ca_{q_c}\le C\varepsilon^4$ and leave this bound
with a reduced $c_0$. The true dependency guard and the original
descendant are both required.

For smooth groups take the radius of Operators (13). For a short group
take $\rho_c=\Xi_{q_c}^{-C'}$, weight $\rho_c M_{q_c,s}^{-C_3}$ per
label before its merge and the three weights of Energy norm (10)
after the merge, with §2's distinct generators. For sets meeting just
this group the weighted sizes are bounded respectively by
$$
 \rho_c\Xi_{q_c}^CM_{q_c,s}^{-1/2},\qquad
 \rho_c\Xi_{q_c}^C
       (M_{s,q_c}^{-\epsilon/2}+M_{s,q_c}^{-2}).
$$
The second bound multiplies the tuned decay by the complete weight
and uses Expansion (13) for proper subsets. Above $q_c$ the scale
polynomial costs at most $P_{q_c}M_{q_c,s}^{1/4}$, and below it at
most $P_{q_c}$. The spare cover sums $C(1+n)^4$ against an exponential.
Thus the one-group bound times the scale polynomial is uniformly
small, first choosing $C'$ and the smooth radius, then $\varepsilon_0$.
There is no factor equal to the total number of groups.

For multi-group terms let $g_s,h_s$ denote the one- and multi-group
weighted norms. The step before a merge is bounded by the supremum
over $m\ge2$ of
$$
 L^{Cm} e^{-2c_0(m-1)M_{0,s}^{9/20}}
 \big(C_j L h_{s+1}+ C p_s(g_{s+1}+h_{s+1})^2\big).
$$
This uses the geometric sum in Products (7) with the set sum inside
the root supremum. At a merge the largest extra weight ratio is
$M_{0,s}^{Cm}$. Since $m\le2(m-1)$, increasing $C_1$ ensures
$Cm\log(L M_{0,s})\le(c_0/2)(m-1)M_{0,s}^{9/20}$.
Components newly joined by a clump obey the rooted tree estimate
[Fixed marks (1)](overlap_order_marks_dec26.md) with the small
one-group hits just proved and the spare cover of the new component.
In particular a proper outer singleton bearing the increased weight
already belongs to a multi-group entry before the merge. This gives
$h_s\le\exp(-c_0 M_{0,s}^{9/20}/2)$ by downward induction. The
cutoff for the disjoint startup may be taken large at each fixed
word and fixed period.

At the point of emission a scalar meeting $m\ge2$ groups must
also be reweighted to the final radii **before** summing roots.
For $s\ge l_0$, a cluster with $q_c\le s$ still read using its
pre-merge variables contributes a ratio at most
$M_{q_c,s}^{C_3} M_{0,q_c}^{\theta_c}$ per such occurrence. A cross
entry cannot become an inner one at a later merge. When $q_c>s$
the ratio for a complete $\zeta_c$ is
$M_{l_0,s}^{\theta_c-\epsilon/2}$ and for a proper generator or
an outer singleton it is one, before the low-level shrinkage.
A smooth label contributes at most $M_{l_0,s}^{\kappa_*}$ by
Operators §2. There are at most $k$ occurrences per short group.
Thus the product is at most $M_{0,s}^{Cm}$, also for emission
at a merge. If the input radius is taken at $s+1$ include
$L^{Cm}$. This extra factor and the merge factor together still
satisfy the preceding logarithmic inequality by increasing its
fixed $C$. One-group emitted scalars use the separate cancellations
below. No scalar loses its support before this estimate.

Below $l_0$ multiply each weight at $l_0$ by
$\lambda=M_{0,l_0}^{-10}$ and keep it fixed. The total nonempty
norm then satisfies Operators (14) with $p_s h'_{s+1}\le1/4$,
so $h'_s\le M_{s,l_0}^2\lambda$. The scalar sum excluding single
groups costs at most
$$
 C d^4\left(\sum_{s\ge l_0} M_{0,s}^4e^{-c M_{0,s}^{9/20}}
       +\sum_{s<l_0}M_{0,s}^2 M_{0,l_0}^{-8}\right)\le C'd^4
$$
at period $d$. The complete scalar is cancelled as a whole by the
A choice $N$. Proper one-group scalars cost at most one per group
in their weights. The least final weight of a complete reading is
at least $(\lambda\rho_c)^k M_{l_0,q_c}^{\theta_c-\epsilon/2}$.
For a split term there is at least one outer singleton, paying
$M_{0,q_c}^{\theta_c}$, and at most $k$ factors of $\lambda$.
The extra $2^k$ alternatives cost a fixed constant per group.
Applying the true level-zero vacuum bound gives Energy norm (8),
$e^{Cd^4}\prod_i\kappa(x_i)$, uniformly in the number of groups.
The reflection argument takes a root of order $(2d)^4$, so this
volume exponent is harmless. It uses the cutoff-removed A torus.

**Conclusion for the thin product.** At $\sigma=1$ take the
cluster radius $\rho_c=P_q^{-C'}$ in the preceding argument,
using (2) at the merge. For $s\ge q$ the scale polynomial is
bounded by $P_q M_{q,s}^{1/4}$ and for $s<q$ by $P_q$, so the
same smallness and final extraction hold with $P_q$ throughout.
For the bounded class of separated smooth exteriors $W$,
choose a common link plane with all supports on its positive
side and one adjacent cell of sufficiently large fixed side
$\ell$ as in Generation §6. Keep a fixed margin from each face.
In the reflected norm use the root of order $(d/\ell)^4$ with
$\ell$ fixed and pair with $\Omega$ as in Expansion (16). The tuned cluster with the
compensating $N$ then costs
$CP_q^C M_{0,q}^{-\varpi-1+3\epsilon/2}$ beside $W$ and beside
$1$. Subtracting the latter times $\omega(W)$ removes $N$.
Centering the input fields adds subclusters with products of
$-\omega(O(c_i,\varphi_i)_o)$, zero for odd omitted slots and
bounded by $CP_q^C\varepsilon_q$ otherwise by Short Theorem 1.
Every nonempty surviving subcluster has the same parity and is
treated at the same $\varpi$. The all-scalar term has zero covariance.
Thus the centered vector $d_q$ differs from $d$ by at most
$P_q^C\varepsilon_q\le R^{-1}$. Restore the norms of the input
vectors by multilinearity. Since $P_q^C\le M_{0,q}^{\epsilon}$
eventually, the two assertions of Expansion (3) follow,
$$
\begin{aligned}
\left|\operatorname{cov}\!\left(
 \prod_i\overline O(c_i,\varphi_i)_z,W\right)
 -\omega(\overline O(d_q,\psi)_z W)\right|
 &\le C M_{0,q}^{-(\varpi+1)+3\epsilon}\prod_i |c_i|,\\
 |d_q-\mu_\psi^{-1}(\widehat\tau^{\,0})_{\le\varpi}|
 &\le P_q^C R^{-1/2}\prod_i |c_i|.
\end{aligned}                                                       \tag{3}
$$
Use one lattice center to choose the vector. For each continuum
translate $z$ translate $W$ back to that center in the limiting law.
The estimates for its translated class are uniform.
If a point occurs in $W$, the point expansion below at fixed
external separation expresses its approximants as a sum of simple
groups with uniformly summable costs. Apply the same reflected
bound termwise before the limit. This extension uses the point
estimate only for the exterior, after the smooth case. In particular
$d_q$ depends on neither the exterior nor the integration center.

Here are the details binding that estimate to the **same** coefficient
at every position in the column.

* Convert the smooth fields by $I_q^{-1}$ in Expansion §5 and the
  [corrected inverse](../actual_corrected_common_gap_original_antecedents_20261231/original-all-high-Symmetry-thin-charge-matrix.md)
  §1. On top $\bar w_i$ the cost is
  $M_{0,q}^{\bar w_i-4+\delta} r^{-4}$ and the thin output of
  weight $u$ carries $a_q^4 M_{0,q}^{4-u+\delta}$. Thus each
  conversion costs its indicated physical power with an arbitrarily
  small loss. Center by expanding all sublists, which retains the
  measured scalar from each merge. This gives Expansion (20) on the
  smooth profiles.
* On a weight-filtered complement of the separated null space the
  comparison between consecutive interior levels is $T'_n$ of
  Expansion (21)–(22). Test the one-field comparison against the
  finite detecting matrix of (26). Replacing the convolutions of its
  tests by their center values costs $Ca_n(1+\|T'_n-1\|)$ in the
  fixed test seminorms. Absorption gives $\|T'_n-1\|\le Ca_n^{1-2\epsilon}$.
  An upward block $u\to u'$ also costs $Ca_n^{u'-u-\delta}$.
  Inverting uses this last estimate only through $2\varpi$ terms of
  the Neumann series, with loss initially smaller than
  $\delta/(2\varpi+1)$. The remaining geometric tail uses the first
  bound. The forward and inverse chains are uniformly bounded because
  $a_{n^+}\le a_n/3$. For a point of top $\bar w$ run the forward
  comparison in top $\bar w+2$. The difference at level $n$ divided
  by $a_n^{-\bar w-2\delta} M_{q,n}^{-(\bar w+3-\epsilon)+1/2}$
  has the admissible bound (8) of Expansion by the tuned linear
  estimate above. The multiplier divided by $a_q^{-\bar w-2\delta}$
  is $M_{q,n}^{-5/2+\epsilon+2\delta}\le M_{q,n}^{-1}$ for small
  $\delta$. Thus all point tails in (24)–(25) sum independently.
  The first smoothed level is chosen so the boxes of the cluster
  remain disjoint. This proves the point extension uniformly on
  compact sets of separated shapes.
* For the residual work one order higher, $\varpi+1$. The tuned
  gain is $a_q^{\varpi+2-3\epsilon/2}$ apart from subpowers.
  Passing to the inverse chain from $q$ costs a sum bounded by a
  constant times
  $$
     \sum_{n\ge q}\sum_{u\le\varpi+1}
       r^{u-\bar\sigma-2\delta}\Xi_n^C
       a_n^{\varpi+2-3\epsilon/2-u-\delta}.
  $$
  Indeed each upward block in the inverse chain contributes
  $a_n^{u'-u-\delta}r^{u-u'}$. Weighting its output additionally by
  $r^{2(u'-w_0)\delta}$ and removing $r^{2(u-w_0)\delta}$ from
  the input bounds the block by $C(a_n/a_q)^{1/2}$, since
  $a_q/r$ costs an arbitrarily small power and $u'-u\ge1$.
  Downward and diagonal errors are bounded by $Ca_n^{1-2\epsilon}$.
  The finite loss in returning to unweighted coordinates can be
  made below $\delta$ by starting with a smaller loss. In the displayed
  sum the smallest power of $a_n$ before subpowers is
  $1-3\epsilon/2-\delta>0$. Therefore the cost, including conversion,
  is bounded by $C\varepsilon^{-K}r^{\varpi+3/2-\bar\sigma}$ with
  sufficiently small interim losses. Dropping the last weight costs
  $C\varepsilon^{-K}r^{\varpi+1-\bar\sigma-\varepsilon'}$ by the
  one-field estimate (15) of Energy norm. This extra order matters
  when $\varepsilon'$ is smaller than the fixed $\epsilon$.
* At a given place the intermediate vectors may depend on its
  position in every coarser lattice. Take the inverse-chain limit
  **first** for fixed mollification level $m$, as in Energy norm
  Lemma 3. The tail from level $m$ to the limit is at most
  $C_r a_m^{1/2}$ uniformly in the place. Compare that limit with
  the canonical $D_r$ of Expansion (26) using the fixed separated
  detectors through weight $\varpi+1$. The difference of the two
  tested products is the mollified minus the point covariance in
  A, integrated against the detector. By translation invariance
  it is independent of the place and tends to zero for fixed $r$.
  Choose $m_0(r)$ making this and $C_ra_m^{1/2}$ at most
  $r^{\varpi+1-\bar\sigma-\varepsilon'}$. Inverting the detector
  modulo null fields gives this same error bound on the difference
  of local vectors. The residual scalar is the negative expectation
  of the other terms by centering and obeys the one-cell bound.
  Thus the cost of the full residual at **each** position is at most
  $C\varepsilon^{-K}r^{\varpi+1-\bar\sigma-\varepsilon'}$ for
  $m\ge m_0(r)$, also for the reflected product. Auxiliary subsequences
  for the tuning of any finite column do not alter the canonical
  detector or the selected physical law.

## 4. From the column to powers of energy

Let $t=1/(4\mathsf m)$, $\varepsilon=t/2$. On the domain of smooth
ordered positive-time words the translated slab has the reflected
adjoint by the physical graded reflection. For $n=2^i$ the squared
norm on $[F]$ is bounded by $\|[F]\|^{2-2/n}$ times the $n$th root of
the alternating moment in Energy norm (17). Place the centers at
$(2j+1)te_4$ and the faces of the half-unit cells as in Operators
Proposition 2. Every center is at least $3t/4$ away from the time
faces if their common offset from $2t\mathbb Z$ is at most $t/4$.
Leave room for the finitely many endpoint pieces of $F$ by taking a
partition with cube side small compared with $t$ and the reciprocal
of the number of factors. Only $4nt$ modulo $1/2$ enters the choice
of offset, a finite set. Translate the whole configuration onto
the allowed planes before expanding each bulk factor at its own
place. Cells meeting the endpoints contain at most a fixed number
of smooth factors for fixed mollifier and $t$. Keep them unexpanded
and use Operators Lemma 1 there. For all the other cells use §3 with
the reflected copies at that period. Thus the moment is bounded by
$$
 C_{F,t,m,r} C^{8nt+2}
   \big(C\varepsilon^{-K}r^{\varpi+1-\bar\sigma-\varepsilon'}\big)^{2n-n'},
 \qquad 0\le n'\le C_{F,t}.
$$
Take the limit in $n$ **before** removing the mollifier. The endpoint
constant disappears. Weak convergence on the dense words identifies
the bounded limit. The same argument using only the single-point
telescope of §3 at distance parameter $c\min(t,r)$ gives the crude
bound $C(rt)^{-K_1}$ for the product and, after increasing $K_1$,
for the residual. This argument also works for nearby staggered
times within $t/8$ of the center provided spatial distances are
bounded below by $cr$. Use the one-field boxes of radius
$C(c\min(t,r))^4$ inside the remaining margins.

For arbitrary $t\ge r^{1/6}$ choose a mesh time $t'\le t$ of the
above kind with $t'\ge c t$ on $0<t\le1$. The required
$M_{0,q(r)}\ge(t'/2)^{-4}$ follows from
$M_{0,q(r)}\ge c r^{-1+\delta}$ with $\delta<1/3$.
The residual support fits because $C(r+(t'/2)^4)\le t'/4$
for small enough $r,t'$ (cap $t'$ at a fixed small mesh time).
Both spare heat factors are contractions. For the crude estimate
choose the mesh first and then its smaller distance parameter.
This proves Energy norm (3) and (6).

For spatial points the bounded heat forms for different $t$ are
compatible by translation of the same positive-time words. Write
$\beta(t)$ for the equal-margin residual norm. Take unequal margins
$s,s'>0$ and extract $u=\min(s,s')$. The remaining heat contraction
has norm at most one. In the double Laplace formula for
$(1+H)^{-l}$ the density of $u$ for integer $l\ge1$ is
$$
 \frac{2e^{-u}u^{l-1}}{(l-1)!}
       \int_u^\infty\frac{e^{-v}v^{l-1}}{(l-1)!}\,dv
 \le \frac{2u^{l-1}}{(l-1)!}.
$$
Use the probability bound for $u\ge1$. Integrating the bounds for
$\beta(u)$ on the other two intervals gives
$$
 C_l\left(
 \frac{r^{(l-7K_1)/6}}{l-K_1}
 + r^{\varpi+1-\bar\sigma-\varepsilon'}
     \frac{1-r^{(l-K)/6}}{l-K}
 + \beta(1)\right).
$$
It suffices that $l>\max(K,K_1)$ and
$l\ge7K_1+6(\varpi+1)$. The integral defines the bounded sandwich
first on heat-smoothed vectors and then by continuity. No inverse
power of $H$ alone appears.

## 5. One actual spatial product and one exceptional set

Use the point-field interpretation of Operators Lemma 2 and
[the corrected chart proof §4](../actual_corrected_common_gap_original_antecedents_20261231/original-high-Expansion-and-spatial-EnergyNorm.md).
At equal spatial time order the distinct sites by projection onto
a generic spatial direction. Keep the sign of the permutation of
odd fields. An imaginary boost in that direction gives strictly
positive imaginary time increments between successive sites for
a sufficiently small angle of the appropriate sign. The strict
increments of exterior Euclidean words stay in the open cone.
In that chart the continued vacuum kernel is exactly the strict
Euclidean kernel. Rotation covariance and uniqueness on overlapping
charts identify the value at the spatial points with the local
Wightman product of Operators §6. Returning to the given ordering
uses graded locality at spacelike separation. This argument is made
on the actual dense heat-padded exterior words. It requires no
unheated product of point operators on arbitrary vectors.

For the disintegration the following order of limits is useful.

1. Fix rational margins and rational distinct spatial points. Stagger
   the times by an ordered sequence tending to zero inside $t/8$.
   With strict gaps split the heat between neighbors. Each factor is
   a single bounded sandwich, decomposable by Sectors §4 and the
   spatial point limit of Operators (24). The entire product is
   decomposable. By the crude bound in §4 its norm stays bounded
   as the internal gaps close. The same bound holds essentially
   everywhere for the countable sequence.
2. On a countable total set of strict exterior words in the fibers,
   scalar matrix elements converge by the same spatial chart argument.
   Totality follows from Sectors Theorem 3 and the strict-time density
   of Operators Lemma 2. A countable dense set of smears suffices,
   followed by joint continuity in the disjoint boxes. The uniform
   bound extends the weak limit to the fiber Hilbert space. Dominated
   convergence against arbitrary square-integrable sections identifies
   its direct integral with the global weak limit. Hence taking the
   simultaneous point limit has neither changed carrier nor chosen
   fresh sector product constants.
3. Transfer the improved bound by the norm of a decomposable operator,
   intersecting on countably many rational configurations, radii and
   heat margins, basis labels, finite orders, and rational losses.
   On compact subsets with positive minimum distance the scalar
   matrix elements on the same total words are continuous by the
   chart argument, and the same A detector (26) is continuous there.
   The rational norm inequalities therefore extend to every point
   by testing on this total span. Exhaust the disjoint sets by
   rational boxes. Continuous variation of heat margins uses the
   semigroup law with a smaller fixed margin. Now the calculation
   of §4 on each fiber gives (1). This argument needs no assertion
   that an arbitrary weak limit commutes with taking fibers.

For integration on a compact spatial ray the product is norm continuous
between sufficiently high powers. Test first on the dense strict words.
There, differentiating a single spatial position inserts the field with
one extra derivative, by the spatial chart. Its crude heat bound on
a compact interval away from zero is uniform by the same short-label
argument with the larger top. The double Laplace estimate thus gives
a uniform graph bound there for the derivative. Integrate on this
interval between the dense heat-smoothed vectors, then take the
supremum after graph smoothing. This gives a Lipschitz bound for the
sandwiched product. The local coefficient is continuous by its finite
detectors, with no need for a derivative estimate on its remainder.
Consequently the integral of a positive-power residual against $dr/r$
exists in operator norm at zero by the Cauchy criterion. Alternatively,
the weak integral tested on that same domain has the identical bound.

For covariance first average the **Euclidean coefficients** on the full
rotation orbit by Energy norm (20). Each transported coefficient has
the same separated estimate by covariance and compactness. The fixed
A detectors imply that its difference from the canonical spatial
coefficient in the common quotient is at most
$C r^{\varpi+1-\bar\sigma-\varepsilon'}$. The one-point graph bound
absorbs this difference. Thus one never applies a spatial energy
estimate to a nonspatial direction. At a pair on the sphere the
equivariant coefficient is transported from one stabilizer-invariant
vector in a finite tensor representation, so its angular dependence
lies in finitely many harmonics.

For [Descent (3)–(7)](../mass_gap_20261227/gap_separated_descent_dec27.md)
the engineering sums for $\varphi\varphi,a\varphi,b\varphi,aa$
are respectively $6,13/2,7,7$. Take $\varpi$ equal to each sum and
$\varepsilon'=1/10$. Before any factor of the displacement, (1)
then costs $C_l r^{9/10}$, integrable against $dr/r$ at zero with
integral $10r_0^{9/10}/9$. Center translations cost at most one
additional energy power per derivative on both sides by the cone.
For a graded commutator the two terms cost at most
$2C\|(1+H)^{-l}\mathcal R_r(1+H)^{-l}\|$ after increasing the powers
by one, since the charges commute with $H$ and their products with
$(1+H)^{-1}$ are bounded. These operations preserve the small power.
No derivative of an arbitrarily chosen radial subsequence has been
taken.

Finally, the magnetic functional P only uses the whole **smooth**
thin combination with the A subtraction, by the
[corrected comparison §§2–4](../actual_corrected_common_gap_original_antecedents_20261231/whole-canceled-AP-high-marked-source.md).
At an interior thin scale the complete coefficient of §2, including
its A scalar, must be compared before taking absolute values below
the merge. The coefficient on the selected torus may be replaced by
the common A vector using the A detectors and descent of the P
functional to the A quotient. There is no use here of P Hilbert
positivity, a P detector inverse, or equality of the finite-volume
vacua. The P lower bound and that quotient comparison are separate
inputs to the nonvanishing argument. Uniformity in the number of
energy powers or the simultaneous collision of normalized shapes
with zero minimum distance is outside (1).

The [finite check](check_corrected_ward_energy.py) tests the distinct
generator histories, graded signs and the graph exponents. It does
not test any continuum or volume estimate.

Signed by OpenAI Codex GPT-6 /root/energy_source under Li Botao.
