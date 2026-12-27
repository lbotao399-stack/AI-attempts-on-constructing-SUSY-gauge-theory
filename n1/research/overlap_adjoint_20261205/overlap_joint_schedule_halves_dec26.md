# Reflected measured words with both parities on the four coordinate axes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **79fbd58a98704d0e04189e772203e37ee72efb4e**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use November §125, Lemma 125.1, (125.8)–(125.11)
and Proposition 125.3 for the two boundary channels
and conditional support argument. Its even-insertion
conclusion is not used as an odd-word theorem.
Plane and Reflection give the paired adjoint argument
for both parities. We include the elementary readings
and all their cross terms with the higher insertions.

* [Volume §§1–4](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Fixed limit §§1–5](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Sewing (1)–(4)](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Contacts (1)–(4)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Table §§1–4](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Ordinary §§1–4](overlap_joint_schedule_ordinary_dec26.md)
  **661f48fbbcb25b807c71b6268f17e5e6370aefa1**.
* [Variation (1), (7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Local (1)–(3)](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Products §§4–5](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Reflection (1), (12)–(14)](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Limits (1), (8)–(10)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations (5)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Hierarchy §4](overlap_antiperiodic_hierarchy_dec25.md)
  **d952bce1348f10fc89a440d6ccea41c82a26e0b8**.
* [Tags §5](overlap_antiperiodic_tags_dec25.md)
  **fdafd97543cebdd16c0a437fedc72612c0d62d51**.
* [Halves (1)–(4)](overlap_gram_halves_dec25.md)
  **3160a46dbb76bde9616eeda32082aaef2102edee**.
* [Plane (1)–(6)](overlap_gram_plane_dec25.md)
  **c278ff8605df25b6f17d1f8dacf7f1de356e0ef6**.
* [Heat §2](overlap_gram_heat_dec25.md)
  **811a954fedcb13e86aaf8f6061994c41a71e7e8d**.
* [Buffer §§1–3](overlap_gram_buffer_dec25.md)
  **14c4ebce9b5a33ac1f97f09c6948b71512718cbf**.
* [Temporal forms (9)–(17)](sources20_temporal_forms.md)
  **b556461134bc79ebd40b319440b0d72159e09b34**.
* [Orientation §§1–3](measure_and_chiral.md)
  **1fd51842e3580d4434ec28a75565c891257b1d13**.

## 1. Reflections of fields, corrections and births

Use the law, observations and two selected limits
of Fixed limit and Volume. Let $\mu$ be one
coordinate axis. First take the plane at
$q\in(\mathbb Z+\tfrac12)a_0$, with $a_0$ the
terminal spacing of the chosen integration.
The second plane at period $d$ is $q+d/2$.
Both are link planes on every finer grid by
odd divisibility. Place the spin seam at the
second one and use the lifted signs also on
the rows. Write $r_\theta$ for the real signed
site reflection and $U^\theta$ for the reflected
fundamental links, with reverse traversals
inverted as in Temporal forms (9).

Use physical antilinear reflection $\Theta_q$,
reversing field order and conjugating scalar
coefficients. In the donor spin basis set
$S_\mu=C\gamma_\mu$ for the charge matrix $C$
and Clifford matrix $\gamma_\mu$. A column of
fields reflects by $S_\mu^T r_\theta$. For
the marked operators and their profiles take
Reflection §5. Reflect every actual site,
stencil and path of a measured reading,
including choices at a rounding tie. In
particular the corresponding coordinate
of a lower corner becomes an upper one.
The six-run rule, all digit orders and
the original spin transports are carried
with their paths. We never have to identify
that image with an unreflected lower-corner
prescription.

In these coordinates $C$ is real,
$C^T=-C$, $C^2=-1$ and
$\gamma_\mu^T C=-C\gamma_\mu$ by Orientation
and Hierarchy §4. Thus
$$
 \begin{aligned}
 S_\mu^T&=S_\mu,\qquad
 \overline{S_\mu}S_\mu=1,\qquad
 S_\mu^T C^{-1}S_\mu=C=-C^{-1},\\
 D(U^\theta)&=\gamma_\mu r_\theta D(U)^\dagger
                                        r_\theta\gamma_\mu,\\
 \overline{D(U^\theta)}S_\mu r_\theta
    &=C D(U^\theta)^\dagger\gamma_\mu r_\theta
                         =S_\mu r_\theta D(U).
 \end{aligned}                                                       \tag{1}
$$
The second line is Temporal forms (13)–(15)
on the chosen axis. Taking the proper axis
exchange with one further reversal of Hierarchy
§4 acts on the operator and the spin basis.
The Wilson difference normal to the plane
changes sign, the adjoint reverses all differences
and the scalar Wilson term is unchanged. The
sign function of the Hermitian Wilson kernel
is odd. The other three seam signs are real
and equal on the two reflected slices. The
last line uses $\overline D C=C D^\dagger$.
Thus the same $S_\mu$ applies to the equation
and ordinary rows. This argument does not
permute the rules for measured paths in a
fixed background to other unreflected rules.

For two source columns $v,w$ put
$v^R=S_\mu r_\theta\overline{v(U^\theta)}$
and likewise for $w$. With $D$ taken at $U$,
(1) gives
$$
 \begin{aligned}
 (v^R)^T C^{-1} w^R
   &=-\overline{(v^T C^{-1}w)(U^\theta)},\\
 (v^R)^T D C^{-1} w^R
   &=-\overline{(v^T D C^{-1}w)(U^\theta)}.
 \end{aligned}                                                       \tag{2}
$$
For the second equality use
$(S_\mu r_\theta)^T=S_\mu r_\theta$ and hence
$(S_\mu r_\theta)^T D
=\overline{D(U^\theta)}(S_\mu r_\theta)^T$
by the last line of (1). Then use the
first line of (1).
These minus signs are the reversal of
two odd fields. This includes the equation
subtraction on the full list. The noise
columns of Contacts §1 have real coefficients
before the data and use the same transformation.
Consequently the actual common-birth term
$a(\min(h,h')-1)/2$ multiplying its ordered
pairing has exactly this reversal as well.
The determinant of a spin block is one by
the Clifford eigenvalue multiplicities and
$\det C=1$. Each site permutation or seam
sign is repeated twelve times, and reversal
of the Berezin list of length $12n^4$ has
even sign. Hence the reflected vacuum means
are conjugated with the same orientation.
The numerical local means on the reflected
side can be computed by this change of
variables before taking limits. This applies
also to the spatial frame after its **actual**
leaves have been reflected, even when $\mu$
is spatial. For clovers the plane sign is
the product of the two axis signs and the
polar columns have the same signs, including
the zero convention at rank loss.

## 2. Positive-side representatives

Take a finite collection of gauge-invariant
words in the positive half with compact
physical supports in its interior, including
the actual paths, measured cells, coefficient
arguments and stencils. At fixed period use
a physical margin $\delta>0$ at both planes.
Each auxiliary read at $l$ has the margin
$B_l a_l$ of Reflection §5 with $B_l=8b_l$.
In particular that read includes the arguments
of the relevant decisions. Use the common
$t=t(N)$ of Fixed limit. The incident
subtractions with the auxiliary output use
Contacts (1) and the indicated whole choices.
They refer to the same columns before taking
any individual coefficient. The higher
labels are at this retained start. By
Reflection §5, $b_ta_t\to0$ and
$$
              L_{l+1} B_l-b_l\ge B_{l+1}+2.
$$
Thus the pullbacks of both halves use
disjoint conditional reads at every finer
level, after including the independence
ranges. Conditional factorization (125.8)
in its adjoint version in Buffer holds for
the two regions. Within either region the
entire list uses shared draws. The scalar
correction in Sewing §4 uses no additional
gauge argument and is supported on each
incident diagonal for two or more labels.

There is still an action-dependent equation.
Use the finite polynomial of Halves (1) in
the **insertion** and the self subtraction
only, with Hermitian Wilson kernel $H$ and
chirality $\Gamma$,
$$
 \begin{aligned}
 R&=\lfloor\delta/(16a)\rfloor,\\
 D_R&=\frac12\left(1+
    \frac{\Gamma H}{16}
       \sum_{\substack{0\le j\le R\\\mathrm{binomial\ series}}}
            4^{-j}\binom{2j}{j}(1-H^2/256)^j\right),\\
 \|D-D_R\|&\le 256(511/512)^{R+1}.
 \end{aligned}                                                       \tag{3}
$$
Indeed $\|1-H^2/256\|\le511/512$ by Heat
§2, $\|H\|\le16$ on this support by its
Wilson hopping formula, and each coefficient
is at most one. The exact range in bonds is
at most $2R+1$. For large cutoffs this is
less than $\delta/(4a)$. The identity (1) holds
for the polynomial by the same odd functional
calculus. In the two words the cross block
of the $D_R$ self subtraction is zero, so
separate and joint corrections coincide there.
The ordinary fine, incident and noise pairs
between opposite supported arguments vanish
by disjointness. All contacts in one half
are kept according to the chosen prescription.

Here is the error estimate in original
vacuum units, before bounded gauge testing.
At fixed $d,t$ use either the change from
$D$ to $D_R$ or deletion of the cross block
of the $D$ self subtraction. The difference
in a fixed coefficient with both words
inserted is bounded by
$$
        C_{d,t}\, a^{-C'} (511/512)^{R+1}.                         \tag{4}
$$
Constants include the test balls and degrees.
To verify this before using Contacts (1)
for a full equation, expand the changed
reading in the original site letters. At
fixed $t,d$ there are finitely many output
slots, including every one on the retained
ket. The elementary row sums are bounded by
a fixed power of $a^{-1}$ by Contacts §2
and the $12(d/a)^4$ coordinate count.
The additional multiplication by $D$ or
$D_R$ costs a bounded operator norm. A
difference gains (3), also on the deleted
cross entries. Expand any ordinary letters
into centered words and their incident
and internal pairs as in Contacts §1 with
these actual rows. This operation requires
no equation identity for $D_R$. For each
remaining fixed coordinate list use Variation
(1) without events, bounding its distance
factors by one. It keeps the entire output
ket with no division at a zero mode. All
finite row selections, incident pairs and
the output contact exponential have the
polynomial bounds of Contacts §2. Products
(12) pays every retained coefficient operator
and Fixed limit §4 the bounded correction.
This proves (4) by telescoping. The same
estimates cover simultaneous bounded arrays
of observed links and histories in fixed
coordinate expansions.

Impose on the onsets $N_j$ of Fixed limit
§2 that (4) be at most $1/j$ for the first
$j$ data bounds, including lower bounds
on $\delta$. The exponential wins against
every fixed power for each $t_j$. This is
one further choice of onsets common to all
sublists. The regulated action and the
original vacuum remain unchanged. The two
positive-side representatives therefore
compute the same limiting pairings as
the original equations, also with separate
equation corrections on the two halves.

## 3. Factorization on the two measured regions

For a half word $P$ write $\mathcal M_+P$
for the following linear operation at the
cutoff limit of a fixed period. Bring its
measured elementary block together in its
original order with the permutation sign
of Fixed limit §4. Evaluate the block, its
gauge averages and the measured arguments
of the coefficients by $\mathfrak m_I$ of
Fixed limit §3, converting to field order.
Leave the physical and auxiliary arguments
untouched. An odd measured block gives zero.
The result has at most the original auxiliary
support and fixed bounds by Volume (1).
Use the images of these data for the
negative word.

For two such words we obtain
$$
 \boxed{\displaystyle
    \omega_d((\Theta_q P)Q)=
       \omega_d^{\rm aux}
             ((\Theta_q\mathcal M_+P)\mathcal M_+Q).}               \tag{5}
$$
The notation $\omega_d^{\rm aux}$ includes
the higher physical marks in Volume §3.
The left hand side is the limit of the
actual reflected lists, including their
upper corners. We verify that it exists
on exactly the same sequence.

* On the combined list all placement and
  profile bounds in Ordinary and Contacts
  are unchanged. The paths of the reflected
  tree are coordinate monotone in the
  opposite sense on the normal axis. The
  signed pairing test at roots, the independent
  counting variables and the stretch argument
  of Ordinary use no preferred sign. Their
  periods and caps are identical on the two
  regions. The two sets of measured roots
  are disjoint at fixed margin. The bounds
  of Local apply to the reflected stencils.
  Variances use that same retained measure,
  with conjugate vacuum means by (1)–(2).
  No extra derivative at a singular polar
  or frame column is required.
* The actual mixed and birth matrices have
  zero cross block by disjoint fine endpoints.
  A common descent is evaluated in the
  coordinates of its own half, with the
  actual spin transitions there. The straight
  single-use intervals, rejected fractions
  and unequal-anchor estimates of Table are
  preserved by the coordinate reflection.
  In particular do not interchange the
  four-run and six-run rules when reflecting
  a spatial axis. For each nonzero local
  mean use the whole reflected stencil in
  the original vacuum as in §1. This yields
  precisely the conjugate numerical pairing
  with the reversal in (2), including all
  entries between the frame and clovers.
* The moving width $h$ of Sewing satisfies
  $h\mid M_{0,N}$. Since $2q/a$ is a multiple
  of $M_{0,N}$, the reflected and original
  **vertex grids** at this width coincide.
  The occupied lower forests can have
  opposite cell orientations. For
  $ah<\delta/4$ complete each needed fine
  cell on its own side. These completed
  regions are disjoint. Use the independent
  rotations off the common grid and the
  rounded endpoints in Sewing §3. A descent
  to an interior vertex on a grid line
  is straight also for reversed normal
  digits. Each short subinterval has its
  own off-grid endpoint after removing the
  long intervals. Off-grid and nonaxial
  polygon representatives admit their free
  runs inside their respective halves. The
  extra unobserved grid edges are forgotten
  after the Haar comparisons. These steps
  use the same estimates for the full vector
  and $A$. The fixed-geometry restrictions
  of Fixed limit §2 include the reflected
  cases with the same positive lower bounds.
* After Sewing, the positive and negative
  measured factors depend on disjoint
  sets of fine Haar bonds. Their joint
  integral factors even if a rounded tie
  within one side leaves a one-bond
  subinterval. The reflection acts on the
  rounded sites themselves, so the incidence
  within the image is exactly that of the
  original word. The shrinking ratios,
  shared births and gauge averages of
  Fixed limit §3 therefore pass separately
  on each side. A pairing of $2j$ odd
  measured labels changes by $(-1)^j$
  from (2), precisely the reversal sign
  $(-1)^{2j(2j-1)/2}$. Reversing within
  the measured block gives the conjugate
  reading. Its nonzero terms have even
  parity. Moving each block past the other
  remaining half thus needs no further
  sign beyond the original permutation.
  Inside a word the opening of the output
  slots and their ordering are exactly
  those of Fixed limit §4.

The scalar correction of Translations (8)
has even coefficients and factors across
the strict halves by its diagonal support.
On the physical and auxiliary words (9)
there gives the corrected form with the
same adjoint. These observations prove
(5) with all incident and within-half
contacts. Variation on both sets of gauge
arguments permits arbitrary jointly Borel
coefficient arrays. Each measured integral
is applied with the auxiliary arguments
held fixed. For a gauge-invariant full
word its remaining word is gauge invariant.
Indeed transform the measured variables at
the same roots as the auxiliary variables.
Their Haar law is invariant, endpoint actions
transform the columns covariantly and internal
rotations telescope. Integrating the full
invariant coefficient leaves the transformed
remaining word equal to the original one.

## 4. Positivity, adjoints and the limit of the form

At fixed $d$ the right side of (5) is a
positive semidefinite matrix on any finite
list of half words. For the remaining
fields this follows from Reflection (1)
and Translations (9). The transfer in
Reflection §5 has the sign
$$
    \mathrm i^{\,k}(-1)^{k(k-1)/2}
                        =\mathrm i^{\,k\bmod 2}
$$
on $k$ odd external labels in field order.
Apply the internal reversal of Reflection
(13) on each composite type as well.
For opposite halves, the reversal of
the first word supplies the phase needed
in Plane (3). No projection onto the
even word subspace has been made. In the
presence of raw auxiliary slots first use
Contacts (2) to pass to their centered
versions. The scalar correction preserves
the reflected form by congruence. This
uses the same limiting functional on the
whole remaining list, not positivity
of an individual term of a contact expansion.

For the adjoint on a **single** arbitrary
word $F$ including coincidences or support
crossing the plane, reflect its complete
prescription. By (1)–(2) the measured
functional with reflected placements
is the conjugate, after reversing each
ordered word. This is the same calculation
within one block in §3. It uses only that
one embedding, hence needs no separation.
For gauge averages use the reflected
arguments of the stencil and conjugate
its mean. For the physical and auxiliary
words use the adjoint in Limits (10)
and Translations (8)–(9) at the grid
plane in four-space. This also follows
at fixed period by the change of variables
in (1), the determinant and reversal
calculation there, Reflection (13)–(14)
and the covariance of the shared samplers.
The incidence of $W_0$ in the reflected
copy is the image of the incidence of
$W_0$, so changing its variables and
all source order signs in Volume (2)
gives
$$
              \omega_\infty(\Theta_q F)
                         =\overline{\omega_\infty(F)} .             \tag{6}
$$
In particular there is no use of invariance
of an untransported measured grid under
arbitrary shifts. Equation (6) also holds
for finite local auxiliary reads without
the margin from this plane. The margin
in §2 is for the positivity assertion.

Pass (5) to the selected periods of Volume.
The other plane leaves any fixed compact
set. Each measured half has a limit in
variation by Volume §2 with its measured
arguments, so the two factors can be
replaced successively using the bound
of Volume (2). The remaining word
converges by Volume §3, including coefficients
depending jointly on the two histories.
Thus with $\mathcal M_+$ now formed using
$\mathfrak m_{I,\infty}$,
$$
 \begin{aligned}
   \omega_\infty((\Theta_q P)Q)
        &=\omega_\infty^{\rm aux}
              ((\Theta_q\mathcal M_+P)\mathcal M_+Q),\\
  \sum_{\substack{i,j\\\mathrm{half\ words}}}
       \overline{c_i}c_j\,\omega_\infty((\Theta_q P_i)P_j)
        &\ge0 .
 \end{aligned}                                                       \tag{7}
$$
The second assertion follows by taking the
limit of each finite quadratic form. Truncate
the row completions by Fixed limit §5 and
Volume (1)–(2). Use Volume (4) for smooth
joint tests, with cutoffs inside the open
half spaces. This proves (6)–(7) including
coincident points inside a half on every
one of the four axes.

The null space of (7) is the inverse image
under $\mathcal M_+$ of the null space
of the remaining reflected form. In the
measured algebra alone every row reduces
to a number. Its quotient is generated by
the unit of norm one. This does not decide
the dimension of the remaining space.
No positive form at finite cutoff for the
physical overlap, arbitrary nonlocal auxiliary
observations across a plane, or oblique-plane
symmetry has been assumed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
