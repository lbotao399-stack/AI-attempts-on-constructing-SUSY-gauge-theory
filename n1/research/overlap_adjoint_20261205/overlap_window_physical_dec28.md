# The low and high parts of the renormalized physical two-point family

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **082b2b0098cef70eec82418b8eacf1cb24d4f04f**.

Use the massless adjoint SU(2) half-overlap of
[Four signs §§1–3](overlap_spin_limits_dec25.md),
blob **c6e4c1918bb588a343d9d1e9d32e0a35983d266a**.
Take the actual smooth gauge collar and Wilson weight,
periodic gauge links, all four antiperiodic fermion seams,
one Majorana field, the fixed positive-exponent orientation,
angle zero, trivial imposed center and the selected common
trajectory of [Common (1)–(3)](overlap_schedule_common_dec26.md),
blob **c07cdcd69795530093b3566ba10ce8640ca61923**,
on the increasing schedule, at each fixed selected period
$d=3^i$ after its onset. All heights are on the same
original matrix, before auxiliary transfer.
All estimates below are conditional
on the indicated analytic inputs, including the assumptions
of [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Diagonal (1)–(3)](overlap_window_diagonal_dec28.md)
  **d8adad42298f4da48c52a905b464f65924775871**.
* [Cuts (1)–(4)](overlap_window_contacts_dec28.md)
  **4bf5a09c6d9dd1be0739f04e8f591e97778f6e3a**.
* [Edges (1)–(6)](overlap_window_edges_dec28.md)
  **075f21161c9518960b90aede9aac5b3ad52c527c**.
* [Measured (1)](overlap_window_measured_dec28.md)
  **c0cbf87df7ad44c92be9fb75138ccce1c4e0abba**.
* [Probe (1)–(4)](overlap_window_probe_dec28.md)
  **90621c1d3cae139592526bc8cb0ccfd48105dca5**.
* [Trajectory (1) and §2](overlap_antiperiodic_common_dec25.md)
  **7b906167516995dad0b39bbe0d74309ae5ea4eb4**.
* [Selection (1)–(3) and §2](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.
* [Fixed limit (1) and §§1–5](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Table (1)–(3)](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Contacts (1)–(4)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Halves (1)–(4)](overlap_joint_schedule_halves_dec26.md)
  **9488b30ffc1686bfc4ad72498be5cf0289237307**.
* [Offsets (2) and §4](overlap_joint_schedule_offsets_dec26.md)
  **bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**.
* [Moments §2](overlap_spectrum_moments_dec25.md)
  **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.
* [Bands (1)–(2)](overlap_clover_bands_dec23.md)
  **da49f1f817f34fd9c00be9e79abc1711144bc21a**.
* [Fields §1](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Columns §§1–4](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products (1)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Derivatives (2), (8)](overlap_schedule_derivatives_dec26.md)
  **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.
* [Translations §§2–3](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Matching (1)–(7)](overlap_current_comparison_matching_dec26.md)
  **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**.
* [Matching contacts (1)–(5) and §4](overlap_current_comparison_contacts_dec26.md)
  **4672fd94a4703353106bbe6690ebfc8e80f1a6c3**.
* [Current §§1–2](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.
* [Covariance (1)–(5)](overlap_full_action_covariance_dec26.md)
  **1557853631869268666bd7bf68d3ff42cfce6106**.
* [Reconstruction §1](overlap_schedule_reconstruction_dec27.md)
  **94ec11c2a3d12f450459dac3bf0fd047211d0eaa**.

## 1. Statement

Use the existing [D01.2](../../milestones/catalog.md#d012)
and the [physical source split, §§1–2, 4](../../milestones/spectral_sources_1_11.md).
Use the assignment of physical labels and measured
observations of Reconstruction §1. The prescription
at finite cutoff is Fixed limit §1 with Diagonal (2),
**including on the purely physical sublists**.
In particular a renormalized field can be inserted by
local measurements at an intermediate resolution tending
to zero. Its fine ordinary slots are linear combinations
of the original slots by the actual composed substitutions.
Products (11) gives the physical support error
$O_I(b_t a_t)$ for the read at $t$, tending to zero.
Keep the actual masks, wave factors, subtractions,
mixing and cell data in this prescription.

**Claim on these hypotheses.** For any two physical
observables in the stated family, use compact physical
tests, in particular tests at fixed positive separation
on a common lift on a selected torus of equal side $d$.
Take the threshold on the singular height $c$ of the
original overlap to be $c/a=b$, $b>0$. On one common
sequence the spacing limit of the all-low reading is
the full renormalized two-point distribution. Each part
with at least one high line tends to zero. Both
conclusions hold as $b$ is then decreased to zero,
with the same limits. There is a common estimate on
the included contact tests. The statement allows
independent cuts on different ordinary lines, sharp
or with the profiles of Edges (3). The original
equation, birth and local renormalization terms are
included once with their prescribed signs.
The result applies also with fixed additional fields,
measured observations or internal arguments of Fixed
limit and at any fixed total degree. It concerns
the normalized functional, with all admitted kernel
saturations before taking any limits.

Here are the details identifying the family and
making the applications of Diagonal explicit.

## 2. One fit and one set of observables

In the original level numbering write $n$ for the
depth in Trajectory (1). Take its $n_0,L_1,x_*$ and
$$
 \begin{split}
 a&=(n_0L_1^n)^{-1},\qquad m_{\rm bare}=0,\qquad
 \beta_0=x_*,\\
 \beta_{\rm bare}
   &=x_*-2\kappa-\sum_{j=0}^{n-1}(u_{g,j}+u_{f,j})
                          +\sum_{j=0}^{n-1}\Delta_j .
 \end{split}                                                       \tag{1}
$$
Use its logarithmic running, including the wave
and local Ward readings. The selection and the
bare equalities of Common are as in Diagonal §2.
The increasing depth $N$ has the same spacing and
the same $\beta_{\rm bare}$ on this torus.
Use the same denominator $\mathcal Z$ as for
the unmarked integral. No auxiliary external mass,
change of link law or restriction to invertible
fields is made.

1. **Local labels.** Include every invariant
   polynomial of the radial curvature and spinor
   jets of Fields (1)–(2). Each weight uses Columns
   and Products at its fixed reference, the
   conversion $a_r^{-w}t_r^n h_r^k$ for $n$ curvature
   factors and $k$ spinors (here $n$ is a count
   of factors). In particular include all six
   alternating color-contracted spin pairs and all
   twenty-four clover–spinor components with
   the physical reference divisor $2/\sqrt{x_*}$
   where prescribed. This retains the neutral
   bilinears as well as both charged orientations,
   both Weyl spaces and all current mixtures.
   Allow higher curvature products, gluino
   invariants and covariant derivatives in
   their order before taking any field-equation
   quotient. The increasing orders reach every
   such fixed list.
2. **Measured data.** Keep (G1)–(G5) of
   Reconstruction, the additional spatial frame
   columns and first face, and the cell sources.
   Thus there are the common gauge products with
   repetitions, reversal and subdivision, the
   unblocked and prescribed shrinking gluino
   and equation profiles, rays with their actual
   fixed anchors and directions, all six
   $F/g$ and six polar columns with the zero
   prescription at rank loss, and the gauge
   averages. At every fixed width $u=3^j/32$
   admitted in Fixed limit keep all $12(d/u)^4$
   coordinates per field and the nested, four-run
   and six-run rules with their specified noises
   or noiseless choices. Use the completions
   and prescribed shrinking sequences of Fixed
   limit §§1, 5. The unblocked equation and
   ordinary site powers are $a^{3/2}$ and
   $a^{5/2}$. The mixed form in Table has the
   actual discrete weights at finite cutoff.
3. **Observations.** Keep any fixed auxiliary
   levels and raw or centered slots in their
   own prescribed units, with the same history
   even across the two groups. Use the full
   jointly Borel coefficients on fixed graphs
   and histories with the norms of Diagonal §4.
   The internal readings need not be declared
   new physical generators. The estimates apply
   before invariant contractions, hence also
   to gauge-invariant products and linear
   combinations. For reflected tests use the
   actual spin and reversal signs in Halves
   (1)–(2). Impose the extra fixed-$t$ onsets
   of Halves §2 and Offsets §4 at Diagonal §3,
   alongside those of the uncut list.

The cutoff statement is simultaneous in this
family. Its test interpretation is that of
Volume (4). For two local labels at separate
positions, for example, take any smooth joint
profile supported where the lifted distances
are bounded below by a fixed positive number.
A partition into product charts can keep the
groups disjoint. Products §5 then identifies
the limit with the ordered product on those
separated supports. For coincident positions use
the full joint distribution of §3 below. This
does not posit values of a general distribution
on point masses.

## 3. Contacts and mixing

At the two chosen observables allow each to be
a finite word. Apply Products (3)–(5) on each
subset $I$ at its own reference in Products (2).
With dimensions $\Delta_i$ the subtraction
weight is
$$
                  w_I=4+\sum_{i\in I}(\Delta_i-4).
$$
The multiple-label readings, Taylor terms and
scalar subtraction of Products (8) are kept.
Derivatives (2), (8) first resolve total
derivatives onto signed derivatives of the
test. If $k$ of them are moved to the tests,
a local output of weight $w'$ has total
test order at most $(w_I-k)-w'+k=w_I-w'$.
Apply the same microscopic scalar correction
of Translations (5) to every sublist. This
includes both singleton scalars and connected
diagonal terms. All these choices precede the
spectral cuts. They were included in the
operator bounds and sublist expansion of Cuts.
In particular no divergent bare subtraction
has been separated from a microscopic product
and multiplied by an unspecified small error.

Between measured or retained labels use
Contacts (1) on the joint list before slot
extractions. For example if $p$ is an equation
and $q$ is ordinary, the coefficient in this
order is $v_p^T C^{-1}v_q$ in source units
when the ordinary slot is elementary. Incident
on a retained argument it uses the corresponding
row of $F_{\rm eq} C^{-1} B^T$. This latter
row multiplies the entire output, with the
choice of whole subtractions stated in Cuts.
Ordinary births are assigned only once. On
$k$ odd insertions interchanged with $r$ open
slots use $(-1)^{kr}$, and from source to field
order on $p$ odd external labels use
$(-1)^{p(p-1)/2}$ once. None of those signs
depends on a positive spectral height.

The limiting contact table can be read from
Fixed limit §§3–4. In particular it uses
the surviving common corner connectors, the
two axial rules for equal extra paths, the
equal-anchor ray contact and the joint local
matrix $G$ of Moments. Repeated connectors
are integrated as the same group variable.
For each clover plane the two types have
the mixed matrix
$$
    \begin{pmatrix}
     3\kappa_{\rm cl} & \mathbb E_{\rm G}\operatorname{tr}
                         \sqrt{YY^T}/6\\
     \mathbb E_{\rm G}\operatorname{tr}\sqrt{YY^T}/6 & 1/2
    \end{pmatrix},                                                 \tag{2}
$$
with $\kappa_{\rm cl}>0$ the Fourier integral
in Moments §2, distinct here from the collar
parameter in (1). The Gaussian inputs in that
calculation are shared. Cauchy–Schwarz is
strict since proportionality of $Y$ and its
polar matrix by a deterministic factor would
force $|Y|^2$ constant. Thus the local mixed
test remains nondegenerate. Table §4 supplies
the four-seam transfer. The spectral estimate
uses the actual $Z_{\rm c}$ before passing to
this limiting table. No Haar rule is applied
to an extra filter on unobserved links.

Here are two further identifications of physical
products to which the result applies.

* On the thirty lowest nonconstant labels use
  the matrices $U_{d,N}$ of Matching (2),
  bounded with bounded inverses by (6) on
  the indicated tail. They act once on the
  singleton inputs. Use also Matching contacts
  §4. The additional nonscalar pair output for
  two odd labels is the bilinear (2) there
  on the product of their profiles, with minus
  in the left-source substitution and plus in
  the reported field order. The scalar terms
  are its (3), (5) with all partitions, including
  collapsed pairs entering scalars. One may
  use the limiting local coefficients as in
  that section. At fixed period the coefficients
  with zero tangential order converge by the
  normal tests of its §3, and terms of positive
  tangential order vanish by the Fourier bound
  there. For the latter use arbitrarily high
  orders on the smooth joint profile, after
  the finitely many derivatives for the
  complementary product. The bounds on these
  products are uniform for the filtered tests
  by Diagonal (1) and Fixed limit §5. Thus
  the same local change can be used also
  in the two-step formula. In particular
  the full current space of Current §§1–2
  is included.
* For the completed products $T$ use the
  preceding prescription. For $T^\circ$ and
  the inverse changes on null or differentiated
  labels use the finite local substitutions of
  Covariance §§1, 4 and Reconstruction §1.
  They are defined on the limiting functional.
  For a fixed list they use finite sums of
  completed products on diagonal restrictions
  and normal derivatives of the supplied test,
  with constants fixed after selection.
  Evaluate (3) of Diagonal on those summands.
  Their required derivative bounds are finite
  by the output weight plus normal order bound
  of Covariance §1. This is an identification
  after the stated limits. No finite-cutoff
  angular identity has been assumed.

## 4. The propagating part

Each term above uses a prescribed ordinary list,
possibly empty. On that list use Edges §1 and
Cuts with the original arguments. In an ordinary
opposite-Weyl pair the centered positive-height
entry is $fE_c K C^{-1}h^T$. With one row of
each chirality the two slots cannot themselves
saturate any nonempty kernel. With more slots
the determinant of the kernel restrictions
remains on the chosen sublist in Edges (2).
For example a charged pair against an opposite
charged pair in the centered word can have two
propagating entries or a compulsory $(2,2)$
quartet. A larger list can have both a quartet
and propagating entries. Terms with the same
positive height twice are included in Edges
(6). With neutral bilinears, ordered words
also have pairings within a single insertion.
Nothing in that proof uses a bipartition into
two species of endpoints or drops internal
pairings.

For the two-label elementary restriction one
can check more. With $f$ measured ordinary and
$h$ another measured or retained row, the **whole**
positive-height contribution satisfies
$$
    \left[p_0\sum_{c>0}|A_c(f,h)|\right]\le\varepsilon_N             \tag{3}
$$
on each fixed comparison interval. Use Edges
(2) with $R$ empty and the last line of (4)
there, with unit weight at all heights, then
Measured (1). The raw fine contact has total
variation at most $aP_N$ in vacuum units by
Edges (4). A nonempty kernel has at least four
complex coordinates by quaternionic pairing
and the multiple-of-four index of Trajectory
§2, hence cannot contribute to two ordinary
slots alone. Include (3) and this contact
bound in the same finite requirements in
Diagonal §§2–3. This proves vanishing on
arbitrary sharp partitions for the elementary
ordinary pair, with any shared birth retained
as a contact. It agrees with the mixed test
(2) and the zero corrected equation self-pair.
For two retained spinors of the same chirality
the positive centered form itself vanishes,
and the raw fine contact obeys the same bound.
This supplies the compatibility check on the
common two-row domain without requiring
positive mass or a separate spin comparison.

On the full family apply Diagonal (1) to the
nonempty high assignments, and separately
to the low reading. At each fixed $b>0$
the latter converges by Fixed limit (1)
to the joint law of Volume (2) with its
prescribed mixing. Thus Diagonal (3) proves
the claim. The physical marginal is the
cutoff limit of the microscopic physical
prescription by Fixed limit §4. On the
separated reflected profiles of Matching §3,
for instance, the limiting matrices on the
six and twenty-four components are strictly
positive at sufficiently large selected
periods. The all-low reading recovers these
matrices, including the opposite-Weyl
propagation. A vanishing high tail has not
been used to delete this part of the answer.

The estimates are for the chosen common
realization and the indicated subsequences.
They do not show that moving a **filtered**
composite to start $N$ preserves its spectral
law, or that a separate microscopic insertion
beside measured rows has the same contacts.
They do not bound arbitrary phases inside
the bottom of a general composite, identify
that bottom with the exact index, assert an
interchange of the volume and cutoff limits,
or prove a mass gap.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
