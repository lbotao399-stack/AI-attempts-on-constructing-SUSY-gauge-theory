# Spectral cuts with the incident terms and the shared births in place

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **ae54c19ceda77b7f1bfd8029fd8467c74e025546**.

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

* [Interval §§1–3](overlap_window_interval_dec28.md)
  **813d57fed03586e065210e45446d9dc5c73369c2**.
* [Probe (1)–(4)](overlap_window_probe_dec28.md)
  **90621c1d3cae139592526bc8cb0ccfd48105dca5**.
* [Measured (1)](overlap_window_measured_dec28.md)
  **c0cbf87df7ad44c92be9fb75138ccce1c4e0abba**.
* [Edges (1)–(6)](overlap_window_edges_dec28.md)
  **075f21161c9518960b90aede9aac5b3ad52c527c**.
* [Contacts (1)–(4)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Table (1)–(3)](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Variation (1) and §§4–5](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Joint (1)–(4)](overlap_division_joint_dec24.md)
  **a6eabf5dfdace4684494449f516d7c7c81bdc2af**.
* [Widths (1)](overlap_division_widths_dec25.md)
  **9bf16fb3d6a8b0ed05467a775553da470bc5698c**.
* [Raw (1)](overlap_mixed_raw_dec25.md)
  **1472d13a89cda7dab7835c9006bd6b5e504d0ebb**.
* [Saturation (1)](overlap_mixed_saturation_dec25.md)
  **1972710290d70692250ab243de52412510168aec**.
* [Words (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Words erratum](overlap_occupied_words_erratum_dec28.md)
  **53e2e6e1f8998d8885494506148a3c045ac32ca4**.
* [Bands (1)–(2)](overlap_clover_bands_dec23.md)
  **da49f1f817f34fd9c00be9e79abc1711144bc21a**.
* [Products (1)–(5), (8), (11)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Translations (5)–(6)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Sewing §§1, 2, 4](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.

## 1. A mark on the original matrix

Keep the notation $s,d,N,a,B,T,F,[\,\cdot\,],P_N$
of Interval and Probe. In the formulas below write
$F_{\rm eq}$ for the equation matrix called $F$
in Contacts, $Z_{\rm c}$ for the **actual**
mixed and birth exponential there, and $T_0$ for
the unmarked ket, distinct from the comparison $T$.
Use Words with $X_i\Omega_+=0$ as in the erratum.
The increasing depth $N$ is $N_2$ of Common (1).
The recurring residue condition of Interval §1
is on the corresponding original depth, which
increases by the ratio exponent at each step
of the plateau. The reference to Bands in Interval
is to §§1–4.

Use a fixed ordered list of ordinary slots with
rows $l_i$, either $\sqrt a\,v_i^T$ from the
measured observations or the original $B$ rows.
Let $\theta_i$ be their sources. Keep all
equation sources, their common subtraction
and every incident term of Contacts (1) as
prescribed there. In particular on raw slots
keep the exponential with cross terms
$$
  \xi^T F_{\rm eq} C^{-1} B^T\zeta
          +\sqrt a\,\eta^T V C^{-1}B^T\zeta ,
$$
as well as the two diagonal ordinary blocks.
The mixed equation-to-elementary entry is
$v_i^T C^{-1}v_j$. For two noisy ordinary
width components $h,h'$ the pairing from the
births is weighted by $a(\min(h,h')-1)/2$,
using the same links on the two paths. Corrected
equations have no self-pair. The alternatives
for centering and subtracting whole incident
rows are precisely those of Raw §1 and Contacts
§3. Denote the chosen generating polynomial by
$\mathcal Y_*$.

A high mark on an ordinary pair $i<j$ means
using its positive-height form
$$
           D_{ij}=\sum_{c>0}w_{ij,c} A_c(l_i,l_j),                \tag{1}
$$
with Edges (3), common $b>0,H<\infty$.
Extend by skewness. Such a mark occupies both
slots. To retain its low complement on a
chosen set of possible pairs $\mathcal P$
multiply the polynomial by
$$
            \exp\left\{-\sum_{(i,j)\in\mathcal P}
                       \theta_i D_{ij}\theta_j\right\}.            \tag{2}
$$
In fact the centered complementary exponential
in Edges §1 then has precisely weight $1-w_{ij,c}$
on those positive-height entries. No factor on
the kernel has been changed. One can require
specified disjoint pairs to be high instead,
by extracting their linear terms from separate
marks on the exponential with the corresponding
entries first deleted. Equivalently use each
specified pair once and keep (2) on the remaining
slots. No factor $1/2$ is needed in (2), since
only one order of each pair occurs.

In a raw ordinary pair the same split of the
full propagator uses $A_c+G_c$ in (1) wherever
the ordinary contact is present. This is just
$E_cD^{-1}C^{-1}$ between rows on the positive
space. The zero-height contribution belongs to
the low part. In the full raw polynomial the
$G_0$ form on all the ordinary slots wedges to
zero against the compulsory top form. This
last cancellation uses the complete form.
It need not hold term by term on a specified
slot pair. Retaining the nonspectral fine
contact separately is also allowed. Neither
convention filters a counterterm, equation
contact, independent birth or the vacuum.
In particular a cut on an ordinary **line**
does not insert a projector into the external
equation subtraction.

For one common low mask on all raw ordinary pairs
the rule agrees with weighting the complementary
pairs in Bands (2). In each positive block the
power of its skew inverse is multiplied by the
corresponding power of the mask. On the kernel
every required pair is selected, with unit
low weight. Expanding by these powers gives
exactly the grouped exterior coefficients of
Bands, including multiplicities. Separate cuts
on ordered slot pairs use the skew rule above.
This also allows two projected ends on a line,
by multiplying their scalar masks at the same
$c$. The elementary identity is
$E_c C^{-1} E_{c'}^T=\mathbf1_{c=c'}E_c C^{-1}$,
also with $K$ inserted on the positive space.
The definition is basis independent at repeated
heights.

## 2. Taking the absolute value on marked pairs

Fix $r\ge1$ disjoint pairs $J$ of labels and
delete just these $2r$ labels from the list.
Use the **whole coefficient** of $\mathcal Y_*$
on the remainder, written $Y_{\widehat J}$.
The coefficient with precisely the indicated
high factors and the complement uncut is
$$
       \epsilon_J\, Y_{\widehat J}
                          \prod_{(i,j)\in J}D_{ij}.                \tag{3}
$$
Here $\epsilon_J$ is the exterior sign moving the
ordered pairs to the front in the original
source order, including the intervening equations.
Exchanging two entire pairs gives sign plus.
In the expansion of (2) there is also $(-1)^r$.
Every term occurs once, since the $r!$ orders
cancel the exponential divisor. This proves
(3) directly with a kernel, even when deleting
the indicated slots makes saturation impossible.

Let $U_J$ replace the product in (3) by the
product of the sums of absolute values over
the indicated positive heights, with both
pieces allowed for a raw pair. Then
$$
 \boxed{\displaystyle
       [ U_J\, |Y_{\widehat J}|]\le
            C_{b,H}(1+N)^{-r\delta}+\varepsilon_N .}               \tag{4}
$$
The first term may be dropped if one of the
marked endpoints is measured. The constants
have all fixed dependencies of Interval and
Measured, including $s,d$ and list sizes.
Here is why a polynomial loss on the first
term is unnecessary.

* Pointwise $U_J\le P_N$ by Edges (4). By
  Contacts (2) on the **remaining** elementary
  labels, replace $Y_{\widehat J}$ by its
  reading on $Z_{\rm c} T_0$ with cost at most
  $C P_N a^{1/4000}$ in the brackets. This
  uses the full alternating evaluation on
  the remaining output slots. In particular
  an equation row incident on this output
  acts on its entire exterior vector before
  any coefficient is extracted. Expanding
  only one of the terms of that action and
  estimating it in isolation would not give
  this argument.
* Each remaining coefficient of $Z_{\rm c}$
  costs at most $P_N$ pointwise by Contacts
  §2. Its integrated absolute value against
  $d|\rho_s|=\|T_0\|\,d\mu/\mathcal Z$ costs
  at most a constant by Table (1) and Hölder
  at the fixed degree. These statements apply
  to every sublist with its inherited order.
* A marked $G_c$ has summed cost $aP_N$ by
  Edges (4). Otherwise use (5) there on a
  measured endpoint or a telescoping difference
  $F$ on a retained endpoint. Pay for all other
  marks and for $Z_{\rm c}$ by pointwise
  polynomials in these errors. More explicitly,
  apply the triangle inequality to each marked
  entry $|A_c(B_i,B_j)|$ by first replacing
  $B_i$, then $B_j$, with the two resulting
  errors in absolute value. The untouched
  coefficient of $T_0$ on the remaining slots
  is $W(R)$ of Edges. Thus the entire cost
  except for all-comparison pairs is rapid.
  The latter product has the pointwise bound
  $C_{b,H}(1+N)^{-r\delta}$ by Interval (2).
  Use $|W(R)|\le\|T_0\|$ and the **integrated**
  bound in the preceding item on this term.

All estimates are in absolute integral before
taking a marginal. Additional bounded functions
of the history and contractions on measured
graphs are allowed at this point. Subdivision
of each of the high bands, even with joint
selection on their heights, is bounded by (4).
The uncut remainder has been kept together.

## 3. Retained words and their operators

Choose a fixed start $t\le s$ above all physical
references in a given finite list. Include as
many lower observing levels as prescribed in
Sewing §1. Use their actual columns through $s$,
so that e.g. $B_{t,N}=B_{t,s}B$ with the same
draws. Each ordinary retained argument is now a
linear combination at $s$ with bounded row cost.
This is true also for a contact on either or
both substituted ends. One may first introduce
a separate odd label for each occurrence and
make these substitutions, then mark a pair.
In (3) the remaining slots are the alternating
evaluation of the full output at $s$. Its
norm costs at most the product of the remaining
row bounds. Apply (4) by expanding the selected
endpoints in the fixed coordinates at $s$.
This preserves the estimate with a changed
constant. The choices may include the field
units at every fixed level. In this paragraph
all these dimensions are fixed before increasing
the candidate cutoff.

For the physical operators use Products (1)–(5)
and (8) at $t$, with the actual clovers, masks
and reference factors. A centered $X$ extraction
is an ordered slot of the polynomial. Equivalently
use the matrix of the operator on the finite
exterior space at $t$ and its ordered coefficient
evaluations on the ket. For a common mask use
(2) before applying this operator. To distinguish
different physical occurrences, expand the
prescribed ordered stencils first, with their
labels, using the permutation of each elementary
extraction. Direct pairings already prescribed
by the operator remain contacts. On each
elementary list apply the slot rule (1)–(3).
In both cases the unmarked coefficient is
exactly the original operator reading. If
a mask distinguishes occurrences of a repeated
argument, use its labeled expansion, without
simplifying alternating cancellations that
would require identical masks.

The finite sums here have a uniform bound at
fixed $s,t,d$ on each coefficient and on the
absolute coefficient costs of the prescribed
operator expansion. Indeed the last estimate
in Products §5 bounds the sums of the starting
terms, multiple increments, Taylor and scalar
subtractions by the site counts and coefficient
bounds before compensation in (12). Expanding
the finitely many spin, color and stencil choices
costs only fixed factors there. Alternatively
each matrix entry on the fixed exterior basis
is bounded by (12). No such estimate is used at
$t=N$. Transfer to lower reads is bounded as
in Contacts §3. The sign from source to field
order is taken once on the whole list of odd
external labels. It does not depend on which
heights were marked.

Use the same microscopic scalar correction
$e^{D(f)}$ of Sewing §4, computed with the
**uncut** microscopic physical logarithm and
its prescribed translation average. Its coefficients
are bounded on the enlarged profile boxes by
Translations §3. Apply (4) on each complementary
sublist, with its physical scalar terms included.
Products of the gauge averages at fixed degree
are bounded by Widths (1). This proves (4)
with a changed constant after these operations,
including in variation on all retained and
measured arguments. By the expansion of (2)
the difference of the all-low and uncut
coefficients obeys the sum of (4) over nonempty
matchings. The same holds for any assignment
requiring at least one high factor, by expanding
the remaining low choices. This step compares
the **same finite-cutoff physical prescription**
throughout. The choice of one delayed start
for the whole limiting hierarchy remains to
be made.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
