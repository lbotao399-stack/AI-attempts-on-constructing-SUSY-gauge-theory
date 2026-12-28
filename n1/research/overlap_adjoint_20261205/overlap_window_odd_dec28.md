# Propagation of an arbitrary odd error in the full measured step

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **cd36b96eccf16b04fd14917f0f85f0bef47785a0**.

Use the massless adjoint SU(2) half-overlap of
[Four signs §§1–3](overlap_spin_limits_dec25.md),
blob **c6e4c1918bb588a343d9d1e9d32e0a35983d266a**.
Take the actual smooth gauge collar and Wilson weight,
periodic gauge links, all four antiperiodic fermion seams,
one Majorana field, the fixed positive-exponent orientation,
angle zero, trivial imposed center and the selected common
trajectory of [Vacuum §2 (9)](overlap_order_vacuum_dec26.md),
blob **1ef67351493cd6eb3b4f2c9c4fcc570035972204**.
Use the fixed four-box scheme and fixed odd $L$, at each fixed
selected physical period $d$, throughout the chosen sequence
$N=N_j$ after its onset. All estimates below are conditional
on the indicated analytic inputs, including the assumptions
of [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Residue §§1–3](overlap_window_residue_dec28.md)
  **e08b59dfaa21e4ccb333578842df85f11ac1c89e**.
* [Isometry (1)–(3)](overlap_window_isometry_dec28.md)
  **e5e39506ee4c2425cce3bf2e9c3134696f238e59**.
* [Thread §§1–4](overlap_window_thread_dec28.md)
  **9dd6cd74c44df61fbc8a841018c1d9833b64a798**.
* [Words (1)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Rectangular (6)–(7)](overlap_occupied_determinant_dec24.md)
  **99ccc444c8cc938df7160bc6f07061d8c77ef898**.
* [Startup §1](overlap_occupied_startup_dec24.md)
  **71c4234fcddd2237c65bbe7ace0651e1700e4e4d**.
* [Integrand §§1–3](overlap_occupied_integrand_dec24.md)
  **2d7533f6e81eb64d8a9b608248764072445d4367**.
* [Components §§1–5](overlap_occupied_components_dec24.md)
  **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.
* [Inherited §§2–4](overlap_occupied_inherited_dec24.md)
  **69098102f891afa35f8f070a4ebdbe44ab4218f6**.
* [Birth §§1–2](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Insertions §2](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Local §§1–2](overlap_division_local_dec24.md)
  **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**.
* [Linear §§2–4](overlap_division_linear_dec24.md)
  **46cb5a1bb46922831f48fca12c52cc5c390f9c41**.
* [Match §§1–4](overlap_window_match_dec25.md)
  **e3d30da0d8f82675dcd1fe6be16ec830ece9209b**.
* [Running (3)–(4)](overlap_order_running_dec26.md)
  **ba6bc61899545c7db2ba84f64bdcf0d81f561da5**.
* [Mesh §§1–2](overlap_deletion_wave_dec28.md)
  **fd21d7e773e1489b33df07043e00ae9acc23fa50**.

## 1. The linear steps used here

Use the space of translation families in Residue §2,
with row convention, for a single paired odd color
index of given chirality. Include the auxiliary raw
summand $vX$, with the same spin frame as in Thread.
Use either of the measured matrices
$$
                 A_j=e^{z_j/2} S_j,\qquad
                 T_j=e^{z_j/2} T^0_j .
$$
Here $S_j$ denotes the original row without its wave.
In this note write $\mathcal L_j(V)M$ for the actual
linear integration with the **measured** row $V$ on
the free index of $M$ at $j+1$. This operation is
linear in $M$ and in $V$ separately. It outputs an
ordinary marked array with zero raw summand. It uses
the fitted substitution $A_j$ on kets even when
$V=T_j$. All choices of normalization and extraction
on unmarked entries are the original ones.

For an increment use the attachment of Thread §2.
Attach to the occurrence with the mark, in the regular
exponent or in a single packing entry. Include every
read of Isometry §§1–2 in its support for joining, while
keeping the original tests, assigned sets and disjointness
on the original support. This includes the common
cell test even if the observed child is a single site.
The output anchor is the actual coarse root used for
that site. The centered boxes can place this root a
bounded number of coarse units from its nearest parent.
The step is the sum at fixed output over the samples
of Isometry, with their actual matrix coefficients,
including the factor $L^{3/2}$ and their probabilities.
Use the unmarked input representation of Match §3
and Running (3)–(4). It is available for all coefficients
simultaneously by the additive identities there. Keep
the determined linear maps on the arrays, before any
terminal evaluation.

For $vX$ use the third list of Birth §2. It acts
on the **left** of the unmarked input. There is no
good test on this raw letter. To verify the estimate
for this convention at any level, insert its own
good-neighborhood test and the complementary test.
The first term uses the third list on a good domain.
The second has a failing flag in that neighborhood.
Fix the first such failure in a prescribed ordering,
attach it to the packing entry supplying that assigned
site and retain the other predicates and the old support
disjointness before joining. Such an entry is present
by the full coverage rule of Startup (1). This is
the procedure of Insertions §2, now with no loss of
a curvature weight. For each prescribed site there
are polynomially many possible incident reads and one
uses the hit estimate on the supplying entries.
Any link values needed at the hit are bounded
before differentiating elsewhere with the hard
arguments held fixed. The compulsory seed gain of
Local §2 applies also above the first integration,
since the assigned flag is an actual nondefault
plaquette there. Thus this costs
$p_j\exp(-c S_{x_{j+1}}^2)$ times the input norm
with $S_y=\exp((\log\log y)^2)$. Equivalently one
can leave the raw list in place throughout and use
the same split on removing a mask. There is only
one new raw slot here. It uses the pre-projection
kernels, the actual displacement and **all** sends
including those to the old exponent and packing.

The original $P_x$ path in $A_j$ is also unmasked.
Use the fixed stencil of Integrand §1 with the
bounded extension of §2 there. A failed fine guard
is handled as just described. A discrepancy or
coarse failure uses its original seed as in
Components §5. For changes of output good tests
use the difference on the old domain attached to
the supplying output entry as in Linear §2. The
extra correction in $T_j$ already has the common
test. In particular one never discards a word
because its history crosses an exceptional region.

Here are two estimates with $P^\natural$ as in
Residue (3). The choice of constants in the first
line is made before $L,h$, with a sufficiently
large delay after those choices. For $V=A_j,T_j$,
$$
 \begin{aligned}
     \|\mathcal L_j(V)M\|&\le C\|M\|,\qquad
       \|\mathcal L_j(V)M\|\le(C/L)\|M\|
                      &&\text{if }P_{j+1}^\natural M=0,\\
     \|P_j^\natural\mathcal L_j(V)M-P_{j+1}^\natural M\|
                 &\le \epsilon_j\|M\|,\qquad \epsilon_j\to0
                      &&(j\to\infty).                              \tag{1}
 \end{aligned}
$$
The convergence is uniform in $N>j$ on the fixed
physical tori. The first inequality of line one
holds without the zero condition.

## 2. The gain on a zero reading

Use the proof of Thread (3), now at every child of
each offset cell. We give the details where the
row or the domain has changed.

* Use the enlarged read at the anchor of §1. A
  constant number of new guard rectangles still
  gives cover $C(1+n/L)$ before the slot and attached
  length costs of Local (3). Fixed stencil radii
  chosen after $L$ fit by increasing delay, and
  the growing correction reads lie in a fixed
  number of radius-$b$ blocks. For the marked
  occurrence the hit and derivative bounds of
  Thread §2 and Isometry §2 give a fixed scale
  polynomial. Every additional small hit gives
  $p_j x_{j+1}^{-1/2}$ times the input cost by
  Local §2. Nonprincipal tests, flags, changes of
  masks and long attached lengths are $o_{L,h}(1)$
  by the same proof. This estimate permits the
  factor $L^{3/2}$ since $L,h$ have been fixed
  before increasing delay. There is no loss per
  step from estimating an unmarked vacuum by
  its total norm.
* For a principal singleton with three or more
  slots use the absolute matching bound in
  Linear §2. At most a constant per slot is
  charged by the cover and there are factors
  $C L^{-3/2}$ on each open end and $L^{-8}$
  per sent pair after increasing $h$. The
  resulting cost is $C L^{-9/2}$ before the
  measured prefactor, with a reserve for a
  fixed power of degree. On long input
  $n^3\ge L$ the spare exponential gives at
  least $C L^{-6}$ before that prefactor.
  These estimates refer to the leading terms.
  A varied end losing its small constant is
  in the error tending to zero. The zeroth
  cost of the added matrix is bounded by a
  numerical constant, using the identity chart
  or the original path on a failed test.
* For one slot take the short sum on a common
  good ball. The observed child has parent
  shift at most a fixed number of sites, since
  $|u+r|_\infty\le2(L-1)$. All short displacements
  and guard enlargements fit this ball as in
  Linear §2. The mask errors have just been
  accounted for. In a common axial frame remove
  the variation of the measured path, matrix
  and wave at cost $o_{L,h}(1)$. The change in
  an arbitrary short coefficient from its flat
  value, at zero derivatives, is bounded by
  $C/L+o_{L,h}(1)$ along the radial segment of
  Linear (4). At positive orders use the bound
  on the first sensitivity of the fine potential
  and the higher-order bounds there, as in Thread
  §3. Apply these bounds first about the actual
  fine child. The allowed coarse directions at
  its parent and at the observed root differ
  by a fixed factor only. The same is true of
  the second moment of the outgoing slot.
  A single open end contributes $C L^{-3/2}$.
* For the flat sum telescope the slot position
  to the actual fine child by Linear (2)–(3).
  This costs $C L^{-5/2}$ before the measured
  prefactor. The remaining common kernel acts
  on the projected reading $PM$ with norm at
  most $C L^{-3/2}$. This is also the common
  kernel for the raw alternative. At zero
  momentum the rotation in Words identifies
  the two bases exactly and the projected and
  unprojected raw templates have the same
  band component. More explicitly, subtract
  the free band projection before telescoping.
  Its complementary rows are annihilated by
  the open kernel on the incoming side of
  Rectangular (7). Equivalently apply Linear
  (3) to the projected free kernel of the raw
  slot as well, whose difference from the
  unprojected raw input on the reference ket
  is zero. Thus the norm estimate can be made
  after summing the raw and excited one-slot
  terms for the **same** child.

After averaging and multiplying by $L^{3/2}$
the bound is $C(\|PM\|+L^{-1}\|M\|)$ with
the small errors absorbed. By Residue (4)
choose $L$, $h$ and the minimum side to give
$\|P-P^\natural\|\le 1/L$ in this estimate.
This proves line one of (1). In particular a
new fixed price for all three-slot terms on
a zero reading is small by a power of the ratio.

## 3. Testing a possibly non-flat increment

For the second line one needs an error tending
to zero at **fixed** ratio. In particular one
cannot discard covers just because $n^3\ge L$,
or omit contractions that cost $h^{-2}$.
We compare the entire regular output at identity
to $\mathcal F_j M$ of Residue §3. In the latter
use the full regular input at identity, including
the raw alternative. On values at a fixed anchor
use the absolute sum with slot weights divided
by $h$. The test (3) there is bounded already
in this norm by the Gram estimate, without a
moment on the position.

Use first the small-hit and mask estimates of §2
for the nonprincipal terms. At identity the
exceptional output vanishes. For the principal
term the comparison is the singleton calculation
of Mesh §2, with one odd list, a marked anchor
and the additional measured matrix. The following
bounds make the required uniformity explicit.
Write $y=x_{j+1}$, $b=b(y)$, $g=y^{-1/2}$.
Discard input covers and total attached lengths
above $(1+b)^2$ on both sides at cost
$p_j e^{-c_L b}\|M\|$ by the spare exponents
of Inherited and Local. This includes input
covers in the preceding long range. On a remaining
list the number of distinct coordinates read is
polynomial in $1+b$. Slot duplicates on an
individual exterior list vanish and the number
of lists in a singleton is fixed. At coarse
identity the tree arguments are centered, with
noise $gZ$ where the covariance entries of $Z$
are bounded at fixed ratio. On
$$
        \max |Z|\le c_L S_y/(1+b)^{D_L}
$$
the segment to the origin lies on the common
chart, with $D_L$ sufficiently large. The same
choice works for the extra paths and short
square root of Isometry. The **normalized**
displacement of the old coefficient is bounded by
$C_L(1+b)^{D'_L}\max |Z|/S_y$, by $g/\tau(y)=1/S_y$
and the weighted directions. The first moment
of this maximum is at most a polynomial in
$1+b$. Thus even for a general increment the
value error there is at most
$C_{L,h}(1+b)^{D''_L}/S_y$ times its norm.
For variations of the regular slot kernels or
the measured matrix, use the actual unscaled
derivative bounds, costing $p_j g$ in total.
In changing a single kernel keep all geometric
gains on the others including the send weights.
They absorb the number of choices before summing
the absolute products. For the matrices depending
on a common group of children the extra cost at
fixed ratio is bounded since the group is finite.
The complementary tail and removal of any extra
interior profiles cost
$p_j g^{-C}\exp(-c_L S_y^2/(1+b)^C)$ times
the input cost by the common Gaussian marginal
estimate of Match §2. These bounds use the
original branch wherever a predicate was changed.
The flat comparison has no remaining nonconstant
sampling factor.

At flat output every good test is one. All
opposite copies used to move summands to a
common short ball cancel on taking their sum
there. The flat map includes every surviving
pairing, with $T^0_j(0)=S_j(0)$ and the wave
removed at cost $C_{L,h}/y$. These observations
apply equally to the pre-projection third list
in §1. They give, after the test, a bound for
the difference from the full finite-mesh flat
answer by
$$
       \left(C_{L,h}(1+b)^{D''_L}/S_y+
                      p_j g+o_{L,h}(1)\right)\|M\| .
$$
All terms in parentheses tend to zero, since
the polynomial in front of $1/S_y$ involves
only $1+b$. Apply Residue (5) to finish (1).
No summability is asserted for $\epsilon_j$.
It will only act on a vector already of order
$x_{j+1}^{-1}$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
