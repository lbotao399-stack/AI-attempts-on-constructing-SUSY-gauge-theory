# Fixed-anchor fermion rays in the simultaneous contact limit

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **59a83ec706e6ebdb779475e105e82b3679de1201**.

Retain the massless SU(2) adjoint Majorana half-overlap, periodic
gauge links, four antiperiodic spin axes, fixed smooth collar, zero
angle, trivial imposed center, positive exponent, fixed orientation,
all saturations and one original signed vacuum division. Use the
increasing schedule with its almost-every-coupling and zero-energy
selections. Take the cutoff limit at fixed selected period first.
Keep the assumptions of the cited estimates, including the
[November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
§§7–16, Proposition 118.6 and Lemma 118.7, pp. 954–955, and the
remaining hypotheses in §§118–120.

* [Transport (1)](overlap_breaking_rays_graph_dec28.md)
  **ff60536f019acea0e09020f47f0f534009ff0869**.
* [Contacts (1)–(5)](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Limit §§1–4](overlap_breaking_multiple_limits_dec28.md)
  **e76167f22358c31f20e99b2385e8594835aa8db6**.
* [Frame §§1–2](overlap_breaking_multiple_sites_dec28.md)
  **75387e15416917a6020e86a828ced895a453cea2**.
* [Columns (1)](overlap_breaking_multiple_columns_dec28.md)
  **e017064878290b71e8c93077b0da4cca19958126**.
* [Averages (1)](overlap_breaking_multiple_averages_dec28.md)
  **36f952f57394c70196c4a27ee3ffef969b4c123a**.
* [Integration §2](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Nearest (1)–(5), (8)](overlap_local_ward_incidence_dec28.md)
  **39dcf4cad175eddb0bda9a7dcb317680d38b5183**.
* [Count (1)–(4)](overlap_local_ward_count_dec28.md)
  **6fe99629fe49e47eff333bb7e856a4a6966047c8**.
* [Endpoint §§1–4](overlap_measured_endpoints_dec27.md)
  **95053738d7184cde5fc35e2dade4b754733fb6aa**.
* [Source §2](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Rays §1](overlap_measured_rays_dec27.md)
  **d53fcc5eb5320dcacf0f04fe59bc8a1c1563ffb1**.
* [Table §1](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Basic §§1–5](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Sewing §§1–4](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.

## 1. Fixed anchors on the original column list

In [Contacts](overlap_breaking_multiple_contacts_dec28.md) §1
remove the exclusion of fixed-anchor fermion rays. Use exactly
the anchored paths and their sampling, deterministic profiles,
spin transitions, finite contractions and comparison rules of
Table §1 and Basic §§1–5. In particular the distinct physical
anchors in the common lift are fixed, and repetitions of one
anchor use the same rounding. Keep the grid rows of both
square budgets, the local columns, the common births where
present, the gauge averages and the Borel observations of
Contacts. The number of fermion positions in the coefficient
is fixed. The full output and history at level $t$ are retained,
including the site frames of Frame §2.

For a fixed period $d$ and event level $q$ keep the separated
physical list $U$ of Contacts. Thus one may use several individual
equations, breaking parts or the specified currents with their
original independent coefficients. Write $\nu_q(U)$ for the
measured coefficient with the incidence rule Contacts (3),
$\nu(U)$ for the unmeasured one and $\mathfrak m_N$ for the
ordered measured comparison of Contacts (4), now including the
rays. With $a=a_N$, $y=x_N$ and the permutation sign taking
the grouped order to the prescribed order, we obtain

$$
 \begin{aligned}
 \|\nu_q(U)-\operatorname{sgn}\,\mathfrak m_N\otimes\nu(U)\|_{\rm TV}
       &\le C e^{-c y^{1/40}},\\
 \|\text{sum with an unpaired column}\|_{\rm TV}
       &\le C a^{1/4}.                                             \tag{1}
 \end{aligned}
$$

The joint square correction on the equation rows and the scalar
exponential Contacts (1) are unchanged. In the remaining
exponential and centered polynomial Contacts (2), every unpaired
site $v$ uses the product of $1-\eta_E((av-x_i)/a_q)$ over the
physical row positions $x_i$, including positive widths. As in
Nearest (8), a derivative assigned to the complete test includes
the shifted factors when differentiating this product. The
contact expansion and its inverse before contraction use the
same subset sum of Contacts §1. Neither a ray interior nor an
anchor is a new incident slot.

## 2. Unpaired paths

Repeat the separation by boxes and the absolutely summable
Fourier expansion of Contacts §2 at the given resolution.
All nonsmooth path data stay outside that expansion.
The prescribed remaining coordinates and the local summations
then have the margins of Columns §1. Fix the scalar entries
and their sites. The absolute site weights of these entries
sum to at most a polynomial in $y$ by Count §1. Keep the full
actual graph $W$ for the counts, including its nonaxial turns.
In particular do **not** assume that all its polygonal products
can first be removed independently of the rays.

Let $m$ count the unpaired paths and $j$ those acting as output
multiplications. At fixed path sites use Transport (1) for all
rays, including the ones in the scalar entries. The tree and
other grid products use only polynomially many straight runs.
The output gain is $a^{5/2-\epsilon}$ per multiplication after
arbitrarily small losses. An ordinary row has a factor $\sqrt a$.
An equation contributes only through an output multiplication
because direct physical hits are excluded at this separation,
and has $a^{-1/2}$. Thus the power after the inverse squares
of the widths are left out is at least

$$
                     a^{m/2+3j/2-\epsilon}.                       \tag{2}
$$

Here and below $\epsilon>0$ may be chosen arbitrarily small for
the entire finite list. The gain for the summed local columns
in Transport (1) can be retained.

To sum the remaining envelopes, apply the root and endpoint
tests of Count §1 and Endpoint §§1–2 on the **original**
variables before taking this norm. We give the details of their
use with several rows and the full retained test.

* Include the embedded level-$t$ sites as fixed ends for rotations.
  They are fixed in number at fixed $t,d$. Elsewhere the site
  rotations preserve the full observed arguments $A$ with the
  output, by Frame §2. Physical rows with their slots and the
  local directions are singlets. Through rotations cancel on
  each whole product, also at a tick. A singleton exposed root
  must belong to the polynomial list of fixed exposed ends.
  For each repeated root sum two weights by counting
  Cauchy–Schwarz and use the supremum on the rest. A ray has
  one fixed root. Width sums cost a polynomial in $y$.
* With $D_*=\lceil y^6\rceil$ each terminal site must be within
  $10D_*$ in the fine maximum metric of a fixed end or of an end
  of a different path, up to an error $C_p a^p$ for every fixed
  $p$. At short length use the same root rotation. Otherwise
  split the other walks together at their collinear ends. If no
  end is close, each interval crossing the last $D_*$ bonds has
  a stretch beyond the terminal position for the Haar replacement
  of Endpoint §2. All occurrences use the same interval or its
  inverse. This frees the last monotone stretch for the one
  remaining adjoint, whose Haar mean is zero. As in Contacts §2,
  expand the whole physical list, local summands and output
  incidences at fixed sites only to bound this error. The
  finitely many additional windows can be avoided in choosing
  links, by Source §2 and Integration §2. They need supply no
  witness. This works with the other retained variables fixed,
  since the Haar comparison tests the full complement and root
  rotations fix the embedded sites. The surviving restrictions
  are independent of the summed physical and local positions.

For clarity, at each width $h$ a tree envelope after its root
weight has been accounted for is $h^{-2}$. For counting only,
a ray has this bound with $h$ between $c/a$ and $C_d/a$ because
its ordinary weight is bounded by $C a^{5/2}$. The extra grids
have the analogous bound in Count §1. Put $M_0=\lceil a^{-1/4}\rceil$.
Every target list has at most $C(1+y)^C M_0$ ends including
all turns. Choose one target label per path. Delete vertices
with no incoming arrow first. Including its $\sqrt a$ such
a deletion costs at most

$$
 C(1+y)^C\sqrt a\, h^{-2}\min(h^4,M_0)
           \le C'(1+y)^{C'} a^{3/8}.
$$

On a cycle of length $s\ge2$, discard the arrow from a vertex
of smallest width. Its free site count $C h_{\min}^4$ is paid
by two inverse squares. For the remaining targets use the full
turn bound. Including the ordinary powers the cost is at most

$$
 C(1+y)^C a^{s/2}M_0^{s-1}
           \le C'(1+y)^{C'}a^{(s+1)/4}.
$$

There are only finitely many label systems. Count their union
after the signed restrictions. For $m>0$ this leaves at least
$3/8$ before the loss in (2) and absorption of polynomial
factors. For $m=0$ and an unpaired local position, Transport
(1) leaves at least $4/5$ before losses. This proves the
second line of (1).

## 3. The remaining scalar entries

First remove the ordinary fine half form at cost $C a^{1/2}$
as in Contacts §3, using the first estimate of Transport (1)
with $b=j=0$ and $0<\delta<1$. The extra factor $a$ is present
even with rays. The only other scalar entries involving rays
are then the ordered mixed contractions. Births are unchanged.
At a mixed contraction the two site arguments coincide.

For two rays with identical anchor the products cancel exactly
in the contracted color metric. Keep their spin signs. This
is the identity entry of Table. For any other pair containing
a ray, keep all other ray sites fixed. By Count (3), except on
a set of fine volume at most $C(1+y)^C a^{9/4}$, one adjoint
has a free stretch. The bound is uniform in the grid path
positions. A local partner uses only a fixed stencil. In the
distinct-anchor case the affine comparison at different ticks
costs, per middle step, at most

$$
 C\big(aM_0(1+D_*)\big)^3
     \sum_{\substack{r\in\mathbb Z\setminus\{0\}\\
                      \mathrm{tick\ offsets}}}|r|^{-3}
        \le 3C\big(aM_0(1+D_*)\big)^3 .
$$

Equal ticks cannot meet there at small $a$ for distinct fixed
anchors. To obstruct every free run needs meetings on a fixed
positive fraction of the middle steps after the fixed-list
and small-displacement exclusions of Rays §1 and Count §3.
Averaging over these steps gives the claimed volume without a
factor $M_0$. Use Source §2 as above on the free adjoint.
On the exception use Transport (1) with $b=j=0$. Against a
tree row the counting square budget gives the bound

$$
 C(1+y)^C e^{C y^\delta} a^2
                 (a^{-4}a^{9/4})^{1/2}
          =C(1+y)^C e^{C y^\delta} a^{9/8} .
$$

A second ray or a local partner has a bounded site envelope
after the two $a^2$ factors, with at most polynomial losses.
The extra grid rows also allow the square bound. Other scalar
weights have only polynomial total cost, including when some
entries have already been replaced. Thus all mismatched ray
entries can be removed at cost $C a$ after reducing $\delta$
and absorbing the fixed losses. The comparison entries are zero.

Only the original straight and local list of Contacts §3 remains,
times the identity contractions from equal anchors. Apply its
scalar argument and Averages (1) with the same shared birth
variables. This proves the first line of (1). The absolute
volume estimates have only been taken after the signed free
stretch argument. No independent Haar draws have been assigned
to repeated occurrences of one bond.

## 4. Ordered simultaneous limits

Apply (1) in place of Contacts (4) at each fixed resolution
in Limit §4. The scalar side is the common comparison of Basic
and Sewing, now with the anchored entries of Table. Their
finite-coordinate sampling and convergence are exactly those of
Basic, including the prescribed order of limits. There are no
path positions left in an unpaired list on that side. The full
test differentiation, all six parts, both equations, and all
remaining unmeasured residual estimates of Limit §§1–4 are
unchanged. Thus the same ordered measured factor multiplies
the single completed physical tensor, with its original
permutation sign, also for this ray family.

The conclusion retains Contacts (3) on every unpaired column.
It does not separately evaluate the discarded near contacts
at fixed positive widths, change the unmodified supersymmetry
normalization, or give a low spectral window estimate.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
