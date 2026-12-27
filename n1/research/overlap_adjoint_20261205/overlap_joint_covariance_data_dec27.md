# Preservation of the physical calibration and of local Euclidean data

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08 and D11.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November estimates of §§7–16 and 118–120 used
in the common schedule, in particular Proposition 118.6
and Lemma 118.7 on pp. 954–955, and the cited adjoint
inputs. Use the massless SU(2) adjoint Majorana overlap,
periodic fundamental links, antiperiodic spin in all four
directions, zero angle with trivial imposed center, all
saturated terms and the original single vacuum denominator.
Take the cutoff limit at fixed period before the selected
period limit at the same physical scale.
Use Selection (1)–(3) at almost every reference
coupling there, including zero vacuum energy
density $e=0$. For coincidences use the adjoint
Products. The November argument at (126.22)
on pp. 1038–1040 uses separation.

* [Selection §§1–2](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.
* [Spin declaration §§2, 4–5](../../milestones/overlap_spin_1_12.md)
  **9e1dfdac39a5b1a1a4a06d1c171c24ad33790848**.
* [Original trajectory §§1–4, (1)–(2)](overlap_antiperiodic_common_dec25.md)
  **7b906167516995dad0b39bbe0d74309ae5ea4eb4**.
* [Four signs §§1–4, (1)](overlap_antiperiodic_hierarchy_dec25.md)
  **d952bce1348f10fc89a440d6ccea41c82a26e0b8**.
* [Physical mass fit §§1–4, (4), (10)](overlap_antiperiodic_ward_dec25.md)
  **6ef50c5fd45efc5c925354a156d48a4df93dede7**.
* [Alignment §§1–2](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Kinetic readings §§1–4, (1)–(4)](overlap_joint_covariance_kinetic_dec27.md)
  **612c8fbb85fac94eef307cd577088132d65c9a2d**.
* [Products §§1–5, (1)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Derivative convention §4, (8)](overlap_schedule_derivatives_dec26.md)
  **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.
* [Limits §§1–5, (1)–(11)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Fixed limit §§1–5, (1)](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume §§1–4, (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Offsets §§1–4, (4)](overlap_joint_schedule_offsets_dec26.md)
  **bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**.
* [Evaluation §§1–4, (1)–(4)](overlap_joint_covariance_evaluation_dec27.md)
  **b05723c06ecd352845b0eed53e1d945ec387f16e**.
* [Joint covariance §§1–4, (1)–(6)](overlap_joint_covariance_joint_dec27.md)
  **9fa47ef5e44830ca1cd6a6b248637c0a923896e0**.
* [Older §§4–5, Theorem 2, (10)](overlap_schedule_older_fields_dec26.md)
  **9619a59c52f07cfea9d24405b46bfa1a675e0575**.
* [Current line §§1–5, (1)–(8)](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.
* [Matching (1)–(7)](overlap_current_comparison_matching_dec26.md)
  **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**.
* [Comparison contacts (1)–(5) and §4](overlap_current_comparison_contacts_dec26.md)
  **4672fd94a4703353106bbe6690ebfc8e80f1a6c3**.

## 1. The three physical conditions

Use exactly the massless trajectory and the
order of selection of Selection §§1–2.
In particular impose its period selection
for the energy and the deficit before
fixing a remaining reference coupling
$x_*$. Keep that choice and the physical
length $a_0^1$ of the original fixed-ratio
integration, in the superscript convention
of Alignment. At period $d=3^i$ and
original depth $N$ the lattice has
spacing $a_N^1$. Write $\mathfrak m$
for the prescribed Ward mass reading.
The three **numbers read on each fitted
regulator**, in the notation of Kinetic
(1), (3) and Physical mass fit (10), are
$$
 \left(
 \frac{G_{q_g}(-\log\langle\Psi_H,\mathcal H_0\rangle
                          - S_{\rm loop}-I_0)}
      {G_{q_g}(S_{\rm cl})},\
 W^\chi_{q_f}(E'),\
 \frac{\mathfrak m(0)}{a_N^1}
 \right)
              =(x_*,0,0).                                          \tag{1}
$$
Here the first reading uses the terminal
scalar line with the loop and occupied
subtractions. The second uses the terminal
regular remainder with the complete
wave adjustment, at the diagonal momenta
of Four signs (1). In the third take
the fixed nonnegative local weight of
Spin declaration §5 in the ball about
$\rho_0 e_4$, in the given physical units,
at every period. The determinant
$\delta(0)=-c_2(0)\tau_1(0)$ of that fit
is nonzero at these regulators, by the
exclusion in Selection. The gauge and
wave tests give the same values on every
indicated signed orbit by Kinetic.
The local soft-mass coefficient $\mu_s$
also vanishes at each step by Original
trajectory §2.

There is a useful uniform distinction
between two ways of using the last
condition. Write $m=b_Nu$ as in Original
trajectory §3 for the local calibrated
bare mass and put
$f_{d,N}(u)=\mu_0(b_Nu)/a_0^1$ there.
For the exact fit with the gauge and wave
conditions held fixed and the uniform
radius $R$ there,
$$
            \tfrac12 |u|\le |f_{d,N}(u)|\le\tfrac32 |u|
                              \qquad(|u|\le R).                     \tag{2}
$$
This is its (2) with $u'=0$. Thus a
sequence in this disk has zero limiting
local coefficient precisely when $u$
tends to zero, including after further
selection. We take exactly $u=0$. The
equality of the third entry of (1) to
zero passes as a numerical identity.
We have taken no ratio of two limiting
correlations whose denominator might
vanish. In particular (2) is not a
lower bound on $|\delta(0)|$.

On the common subsequence the increasing
integration has
$$
       a_{N_2}^2=a_N^1,\qquad
       \beta_{N_2}^2=\beta_N^1
                                                                    \tag{3}
$$
at the upper end by Alignment (1).
Here the superscript $2$ denotes that
integration. The bare shift in passing
from this coefficient to the Wilson
weight is the same prescribed shift
in both. The comparison uses full
unmarked integrals, with their one
physical vacuum by Alignment (3).
Its bound on the second terminal fit
in Alignment (2) does not replace (1).
Thus taking the common cutoff limits
at each selected $d$ and then the
selected $d\to\infty$ preserves (1)
at the same physical length. The
bare parameters can depend on both
regulators in that statement.

## 2. Fields in those units

For each positive weight $w$ and the
first reference level $r=r_w$ specified
in Products §1 use its spacing $a_r$,
curvature parameter $t_r$ and slot
weight $h_r$. A monomial of $n$ radial
curvatures and $k$ spinors with the
specified derivatives has coefficient
$a_r^{-w}t_r^n h_r^k$ per physical
volume by Products (1), before the
given numerical and coupling factors.
For example the pair and the clover
current divided by the reference
coupling use respectively
$$
             a_r^{-3}h_r^2,\qquad
             \frac{a_r^{-7/2}t_r h_r}{2/\sqrt{x_*}} .               \tag{4}
$$
Use the respective levels at the two
weights. Every $a_r/a_0^1$ here is
fixed before the limits. The reference
for an incident set is Products (2)
on that set alone. Hence enlarging the
word never changes a previously chosen
reference or the conversion of a field.

There are two relevant comparisons.

1. On the low spaces through weights
   $4$ and $9/2$ the map $r$ of Older
   Theorem 2, now denoting the limiting
   field map, gives the same separated
   expectations by its (10), with the
   stated kernel and range. This puts
   the old physical fields and their
   derivatives on the same separated
   quotient. On the lowest components
   it is the limit of the finite maps
   $U_{d,N}$ of Matching.
2. On the original six pair and twenty-four
   current orientations, Matching (1)–(2)
   gives the identical singleton stencil
   $C^2 U_{d,N}v=C^1v$ for the original
   per-volume vector $v$, with $C^1,C^2$
   the ordered microscopic matrices.
   This identity includes the same
   physical volume element and still
   holds when multiplying both sides
   by the normalization of Current
   line (6). For their **products** use
   Comparison contacts §4 with all
   bilinear and scalar outputs as
   specified in Current line §4.
   The matched combination is a
   fixed finite prescription on each
   list. Its coincidence terms are
   part of the comparison.

In the second comparison a converging
finite matrix on a fixed list can be
used before either limit. Expand its
entries and subtract their limits one
at a time. The fixed-period estimate
of Fixed limit §5 and then Volume (2)
bound the error at each stage by a
constant times the sum of the entry
differences in that stage. The constants
need only be uniform in depth first,
then in volume for the cutoff limits.
The same argument applies to local
output derivatives and scalar terms
with the requisite higher test order.
This also works when a Borel coefficient
reads the measured graph. No equality
of the two entire integrations on all
possible higher prescriptions is needed
or asserted. For the remaining fields
use their own Products coordinates.

## 3. Regularity before spacetime reconstruction

Take $p$ polynomial positions with maximal
dimension $\Delta$ and $q\ge p$ total
continuous positions. For $p=0$ use
$\Delta=0$. Write
$$
  D=\max(5,4+\lceil p\max(\Delta-4,0)\rceil),
    \qquad m=D+1+\lceil\Delta\rceil .
$$
For $q>0$ a joint order on compact boxes
is $(m+4)q+2$ by Volume (4). The constants
include the stated row budgets. Indeed on
a tensor test (1) of Volume bounds the
measured variation before the Borel array
is inserted. The marked factor has the
separate $C^m$ costs by (2) there. The
uniform Fourier majorant for a joint test
is summable also at equal positions.
For purely discrete arguments use the
finite variation and coordinate bounds
alone. These estimates give the cutoff
limit at fixed $d$ first and then the
period limit with the indicated uniform
bounds. There is no assumption of uniform
onset as $d$ varies.

For fixed compact measured data, including
their cell neighborhoods, the result
is tempered in all polynomial positions.
One explicit bound for $p>0$, writing
$y$ for the $4p$ polynomial coordinates,
is a constant times
$$
 \sup_{W_0}\max_{|\alpha|\le(m+4)q+4}
 \sup_{\text{all positions}}
       (1+|y|)^{4p+2}|\partial^\alpha\Phi(W_0;\cdot)| .              \tag{5}
$$
Here $W_0$ denotes the named graph and
$\alpha$ is a derivative multi-index on
the joint profile $\Phi$. Apply Evaluation
(3) to each compact polynomial box with
$k=(m+4)p+2$ and $q-p$ measured positions,
whose compact box does not move. Its
constant for the measured integration
is independent of the polynomial translates.
Use Limits (11) with the extension of
Translations §3. Equivalently the enlarged
test bound on a translated polynomial
box saves a factor $(1+|n|)^{-4p-2}$ for
its integer translate $n\in\mathbb Z^{4p}$,
summable over all such boxes. The power
in (5) allows both finite derivative
estimates. The same proof holds on the
row completions by telescoping with
the corresponding tail costs. These are
bounds at each fixed degree.

## 4. The identities retained through the two limits

The empty coefficient in Volume (3) is
one, since the measured graph uses
probability Haar and every numerical
contact exponential has constant term
one. Before this limit every coefficient
uses the same original denominator.
For a list of odd labels the ordered
field conversion on $b$ such labels
is $(-1)^{b(b-1)/2}$, after the permutation
of the labels and the output-slot sign
of Fixed limit §4. A permutation of two
homogeneous slots gives the sign of
their parity product. Products and the
scalar correction are prescribed on
the actual subsets, hence changing the
order of restriction to sublists gives
the same coefficient. This holds for
the limiting Borel and joint tests by
the bounds in §3. Total derivatives
use Derivatives (8). An independent
derivative column keeps its own
incident terms.

The polynomial scalar correction of
Translations (5)–(7) uses only the
finite connected difference, with a
limit on each compact translation cell
at both stages. Its exponential factors
on the two sides of any positive gap
by diagonal support. Thus it preserves
the reflected form by the congruence
of Translations (8)–(9). Offsets (4)
includes the actual adjoints and positive
form on both parities at every real
coordinate offset. Joint covariance
(3)–(6) gives the continuous action,
its adjoints and the transported form
at all oriented planes. All these
statements concern the same compact
joint tests as §3. The proof uses no
assumption about a full spacetime
Hilbert space or local operators of
this hierarchy.

This establishes the calibration, local
regularity and compatible Euclidean
identities on the stated selection.
A global center response and preservation
of a nonzero interaction test require
separate calculations. Neither follows
from the finite equality of fit values.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
