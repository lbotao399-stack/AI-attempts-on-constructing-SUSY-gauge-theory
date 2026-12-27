# An invertible comparison of the six bilinears and the twenty-four curvature–gluino fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09, E11, E12.2, E13.2, D06.2 and D08.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **232d38767ed2b5d65f395c4dae0afffce25257f7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Theorem 8.1, §§116, 118–120 and
125–127 under the assumptions of the
pinned estimates. Keep both chiralities,
the centered convention, the fixed
Berezin orientation and the prescribed
four-axis antiperiodic massless history
of Common on periodic links.

* [Common (1)–(4)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Pairs (1)–(5)](overlap_current_comparison_pairs_dec26.md)
  **afee01fdb6a2ebaca66c442a0aa0c946d896894d**.
* [Window (1)–(5)](overlap_current_comparison_window_dec26.md)
  **30e69f27b1122fcdf20d753172373db4d7d575d8**.
* [Columns (4)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products (1)–(5)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Translations (2)–(6)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Joint limit §§1–4](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Insertions §§1–2](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Original inverse (1)–(7)](overlap_division_inverse_dec24.md)
  **f12ef0115a40495304f9fa842698258455c299b8**.
* [Original products §§1–6](overlap_composite_products_dec25.md)
  **cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6**.
* [Minimal scheme §1](overlap_coinciding_ward_dec25.md)
  **f8ccf51ae90be2654efbbb4f0c8cd2cd20f25d74**.
* [Original states §§1–3](overlap_antiperiodic_states_dec25.md)
  **29703740ecaae04097e2ee4d223ae7b8436f0ae7**.
* [Original distances (2)–(7)](overlap_short_distance_dec25.md)
  **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**.
* [Phase §§1–4](overlap_current_phase_dec25.md)
  **74ff4c73469dbef9ecc1b11e5e54a8da1c763000**.
* [Signs §§1–2](overlap_gram_current_dec25.md)
  **7ecbab3ee4ef257b869ea60f1e3562b8c0e60005**.
* [Mass and axial bases (1), (14)–(16), (21)](overlap_running_witness_dec25.md)
  **fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**.
* [Slots (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Positive halves (1)–(4)](overlap_joint_schedule_offsets_dec26.md)
  **bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**.

## 1. At the same microscopic site

Use superscripts $1,2$ as in Common for
the original fixed order and the increasing
schedule. Use respectively the minimal
scheme and the translation-corrected
Products. Write $N_1,N_2$ for the two
depths with identical microscopic
spacing $a$ and bare coupling. At each
weight $w=3,7/2$ use as coordinates the
**reading vectors per unit physical
volume** $v$ at the respective reference
level zero. Thus the conversion to these
coordinates from the physical current
is exactly Original inverse (6) at the
reference or Products (1), including
$2/\sqrt{x_*}$. The conversion from
other specified coordinates is kept
on the input side of each matrix below.

For one unweighted stencil at an individual
site take an ordered pair
$X_\alpha\cdot X_\beta$ for $\alpha<\beta$
or $F_p\cdot X_\alpha$ with increasing
plane $p$ of Insertions (1). These are
raw **centered** slots in field order.
In the two cases take $(n,k)=(0,2)$ or
$(1,1)$ respectively. Use the actual
weights of each integration. Write $M_l^i$
for the singleton matrix of Original
inverse (1) or Columns (4) at that
weight. In a common stencil basis the
map to the coefficient of the unweighted
stencil, apart from $a^4 f(ay)$ at
microscopic site $y$, is
$$
  C^i=(t^i_{N_i})^{-n}(h^i_{N_i})^{-k}
        (M^i_{N_i-1})^{-1}\cdots(M^i_0)^{-1}.
                                                                    \tag{1}
$$
In fact both raw realizations have
just these stencils. At weight three
there is only the alternating spin
pair with the invariant color pairing.
At $7/2$ there is one clover and one
undifferentiated slot. The actual
stencil maps are determined uniquely
by their readings on this basis.
There is no possibility of adding a
lower weight or a total derivative
of a positive weight at either weight.
For the lowest fields Columns (7) has
the volume factor $M_{0,N_2}^{-4}$
which multiplies $(a^2_0)^4$ to give
$a^4$. The analogous factor in
Original inverse (7) is the same.
All matrices in (1) are invertible at
finite regulators. They can grow as
the cutoff is removed.

The one-label scalar vanishes for an
odd label. For an even label the
two charged components of Mass and
axial bases (1) have charge two modulo
four. The neutral axial vector has
no fixed vector under pair flips of
the axes. The unmarked massless law
and the readings have these symmetries.
The actual bare integral of a single
such stencil is thus zero at each site
by microscopic translations. The
averaged singleton subtraction in
Translations (5) is also zero. Indeed
there is no derivative on its profile,
and the averaged density is constant
over sites and invariant in those
same representations. This uses
averaging of the **entire** subtraction
with its placement. Individual coarser
scalar placements need not vanish.
In scheme 1 the minimal scheme subtracts
the full expectation of the singleton,
so any such grid contribution already
cancels. This agrees for separated
words with Original states (1) by the
same vanishing of the cell mean.

Consequently for the two physical
singletons, including their prescribed
subtractions, set
$$
   U_{d,N}=(C^2)^{-1}C^1,\qquad
   O^1(v;f)=O^2(U_{d,N}v;f).                                       \tag{2}
$$
Here $N$ denotes the common cutoff
choice and $d$ the physical period.
This is a finite identity as an
insertion before the bare integral.
All slots use the same order and the
same contact removal of Insertions (2).
Both sets of columns intertwine the
proper signed permutations, charge
modulo four and the antilinear
reflections of Signs §1, by their
respective averaged placements and
uniqueness. Thus $U_{d,N}$ does as
well. The identity on the product
of separated single fields follows
without any comparison of two
conditional laws.

## 2. A strictly positive test in each direction

Take the fourth axis as time. We
calculate a reflected Gram matrix,
meaning the matrix of the expectations
of a reflected field followed by a field.
Use the free kernels of Original
distances (4) with Phase §1. In the
following calculation first use two
points with separation $-r e_4$ in
the order reflected then positive,
where $r>0$ and $e_4$ is the time
basis vector. The colorless spin
contraction in **source** order there
is $-\gamma_4 C^{-1}/(\pi^2r^3)$,
where $C$ is the charge matrix of
Slots. This follows by differentiating
$1/(4\pi^2|x|^2)$ with the pole
$-2\mathrm i\slashed p/|p|^2$ and
the plus rotation of Slots (1).
For a pair of odd singles it has
the opposite sign in field order by
Slots (3). Its left multiplication
by the reflection $C\gamma_4$ gives
$1/(\pi^2r^3)$ times the spin identity.
For the two bilinears the cross Wick
pairing is minus the second exterior
power of the spin contraction, since
the two pairings have signs $-,+$.
Reversal within the reflected pair
gives the other minus. The spin action
therefore gives the six-dimensional
identity divided by $\pi^4 r^6$.

For a gauge component the potential
covariance is $1/(\pi^2|x|^2)$ times
the Euclidean identity, including the
inverse color metric in the basis of
Insertions. At the two points,
$$
    -\partial_i\partial_j
             \frac1{\pi^2|x|^2}\bigg|_{x=-r e_4}
        =\frac{2\delta_{ij}-8\delta_{i4}\delta_{j4}}
                   {\pi^2r^4}.
$$
Here the indices are coordinate
directions and $\delta$ is the
Euclidean metric. For an increasing
plane the two diagonal derivatives
add, giving $4$ for a spatial
plane and $-4$ for a time plane in
units $1/(\pi^2r^4)$. Different
planes pair to zero. Reflection of
the clover negates just the time
planes. Including the three colors
on both types of singlet, the
reflected matrices are therefore
$$
               \frac3{\pi^4 r^6}\,1_6,\qquad
               \frac{12}{\pi^4 r^7}\,1_{24}.                       \tag{3}
$$
The subscript is the dimension of
the identity. This calculation uses
the uncombined stencil bases. No
Clifford trace condition on the
current is imposed.

Choose one nonnegative smooth integral-one
profile in a sufficiently small ball about
$e_4/2$ and its reflection about zero.
Both supports fit the unit ball. The two
smeared matrices have smallest eigenvalue
at least half their values at $r=1$
in (3). Indeed each matrix-valued kernel
is continuous there. Make the supremum
of the operator-norm difference on the
two supports smaller than half the
corresponding value, then integrate.
Fix this profile before choosing $q$.

Use a sequence of levels $q$ in scheme
2 as in Window §1, and the matched
levels $s(q)$ in scheme 1 by Common (4).
The profiles in physical units use the
same dilation $a^2_q=a^1_{s(q)}$ and
a common plane. At each of these
resolutions take the corresponding
columns of unit reading multiplied by
$\widehat S^n h^k$ at **that level**
as in Window (1). Use a common
selection on these countably many
matrices, scales and scalars, first
at each fixed period, then on the
periods of the original selected
four-space limit. The fixed-level
bounds for the multipliers and the
maps to and from the reference
coordinates follow from the running
bands, Pairs §1 and Original distances
(2). At fixed $q$ their inverses have
bounds uniform in both regulators.
The joint selection and any original
field limits already fixed are
preserved on further subsequences.

For scheme 2, Pairs (5) summed over
$l<q-K$ gives Window (2) including
the value at $q-K$. Hence in the
two limits the error of the matrix
entries relative to the free test
is bounded in absolute value by
$$
  p_q\left(M_{0,q}^{-14/5}
            +L^{-2K/40}+L^{-29K/10}+L^{-2K}\right)
            +p_q^{C K}x_q^{-1/2}.                                  \tag{4}
$$
This follows from Pairs (2) and
Window (1) since $\widehat S_q,h_q$
are bounded by $p_q$. By §1 the
corrected one-point functions vanish,
so the connected test suffices. For
scheme 1 use Original distances
(5),(7) with Phase §§1–3. Its
singleton error after rescaling
also tends to zero, so changing to
the centered test changes the limit
of the small-scale matrices by zero.
Both errors tend to zero on this
choice of levels. All spin and
coupling factors are included before
comparing to (3).

## 3. Keeping one finite test scale

Now fix a **single** sufficiently
large $q$ for both matrices in both
prescriptions. The finitely many
entry errors give operator norm
errors below a quarter of (3) at
$r=1$. Thus all limiting forms are
strictly positive. Returning to the
reference coordinates by the fixed
invertible matrices leaves them
strictly positive. Write $G^i_{d,N}$
for the reflected matrices on the
reference vectors with these particular
profiles, and let $G^i$ be the iterated
limits. At the bare cutoff, (2) and
its antilinear intertwining give the
exact congruence
$$
             G^1_{d,N}=U_{d,N}^\dagger G^2_{d,N} U_{d,N}.            \tag{5}
$$
This uses only disjoint supports.
The terminal cutoff matrices need
not be assumed positive. Indeed take
the Hermitian part of both sides of
(5). There are constants $0<c<C'$
so that
$$
       c\,1\ \le\ \frac{G^i_{d,N}+(G^i_{d,N})^\dagger}{2}
                                      \ \le\ C'1
$$
at all sufficiently large selected
periods and then all their sufficiently
large depths. The onset in depth may
depend on the period. This follows
from convergence in finite dimension
to the strictly positive $G^i$, in
the indicated order. Therefore
$$
          \sqrt{c/C'}\,|v|\le |U_{d,N}v|
                                      \le\sqrt{C'/c}\,|v| .          \tag{6}
$$
No uniformity in the chosen $q$ is
needed. A lower bound on just one
orientation would not suffice for
(6).

By compactness take the joint limits
of the two matrices $U_{d,N}$ of
(2) in the same order. Their inverse
matrices converge to the inverses
by (6). Denote the limiting maps
by $U$ on their respective spaces.
All their intertwining identities
pass to the limit. In particular for
every separated word one has
$$
   \omega_\infty^1\left(\prod_i O^1(v_i;f_i)\right)=
   \omega_\infty^2\left(\prod_i O^2(Uv_i;f_i)\right).                \tag{7}
$$
The products are in the original
order of the labels. This follows
termwise by expanding in the fixed
bases. The coefficients of $U$ do
not depend on any spectator, profile
or collision. We do not assert their
uniqueness across subsequences.

For mixed experiments apply the bounded
change $U_{d,N}v$ to the reference
vector in scheme 2 **before** its common
retained prescription at $t(N)$ on all
sublists. Joint limit and Volume give
convergence with arbitrary additional
fields of that scheme and its measured
list. This changes the whole polynomial
with its mixed corrections by the same
multilinear substitution. Equation (2)
identifies the microscopic physical
singleton. Equality or convergence with
that mark installed directly at $N$
in a mixed experiment does not follow.
There is no separate copy of an auxiliary
observation from the first integration.
An identification of the two original
multi-label prescriptions at coincident
supports would need their local
differences as well.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
