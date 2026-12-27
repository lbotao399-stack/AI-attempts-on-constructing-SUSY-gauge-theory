# All kinetic readings under changes of axes on the fitted sequence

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

* [Original trajectory §§1–2, (1)](overlap_antiperiodic_common_dec25.md)
  **7b906167516995dad0b39bbe0d74309ae5ea4eb4**.
* [Trajectory (1)–(8)](overlap_occupied_trajectory_dec24.md)
  **861e6c03a5bd8857304e336f339076d1115f7b58**.
* [Readings (1)–(2)](overlap_occupied_readings_dec24.md)
  **a92a78a081cec9d934485e182e62f6b4763a7286**.
* [Four signs §§1–4, (1)](overlap_antiperiodic_hierarchy_dec25.md)
  **d952bce1348f10fc89a440d6ccea41c82a26e0b8**.
* [Lifts §§1–3, (1)](overlap_occupied_lifts_dec24.md)
  **fe1f110e8e3131c4253062172201c54d73afc2d4**.
* [Wave §§1–3, (1)–(4)](overlap_occupied_wave_dec24.md)
  **98e52052436fd601bd05b5449c38bdfced0c89c0**.
* [Reset §§2–3, (1)–(7)](overlap_occupied_reset_dec24.md)
  **24c9d1a2838b102f244d857bf10b0a29ab61f043**.
* [Normalization §§2–3, (4)–(5)](overlap_order_normalization_dec26.md)
  **6b5b14e9c0e6589d5c0e25181db3a5b9460f3299**.
* [Integration §2, (5), (8)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Alignment §§1–2](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Physical mass fit §§1–4, (4), (10)](overlap_antiperiodic_ward_dec25.md)
  **6ef50c5fd45efc5c925354a156d48a4df93dede7**.
* [Selection §§1–2](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.
* [Symmetry §§1–2, Theorems 1–4](overlap_schedule_symmetry_dec26.md)
  **3d37f7dc1b91786a7556e9a66f32785911267f97**.
* [Covariance (1)–(5)](overlap_full_action_covariance_dec26.md)
  **1557853631869268666bd7bf68d3ff42cfce6106**.
* [Measured columns §§1–4, (1)–(3)](overlap_joint_covariance_local_dec27.md)
  **f313563a52e2686f529c1ac126859c21336d48d8**.

## 1. Which fit is being tested

Keep the equal sides and physical reference
of Original trajectory §1 on Selection (1)–(3).
This argument concerns the adjoint overlap
only. We show that the actual gauge and wave
fits carry **one** coefficient each, also
when their probing axes are changed. We then
locate the remaining possible direction
dependence of a physical coefficient.

Use Four signs (1) for the wave and Trajectory
(2) for the gauge reading, together with the
massless root of Physical mass fit (10). At
a given period and depth these are the
readings of the original, fixed-ratio
integration. In particular in Trajectory (2)
use the scalar line coefficient
$\langle\Psi_H,\mathcal H_0\rangle$ at the
terminal links, the prescribed loop
$S_{\rm loop}$ and occupied scalar $I_0$.
For $G_{q_g}$ the sine Hessian of Reset (4)
and $S_{\rm cl}$ its classical action, the
actual gauge reading is
$$
 \frac{G_{q_g}(-\log\langle\Psi_H,\mathcal H_0\rangle
                        - S_{\rm loop}-I_0)}
      {G_{q_g}(S_{\rm cl})}=x_* .                                 \tag{1}
$$
The logarithm here uses the nonvanishing
reference in its identity neighborhood.
The wave reads the projected two-leg array
there. By Readings (1)–(2) and Four signs
§§2–3 the two are functions of the integrated
original coefficients. The contact stripped
before a substitution uses the actual column
and its transpose on the two ends. The
empty physical reading uses the original
vacuum. In particular these are not readings
of an independently chosen quadratic
comparison measure.

For all these statements use the signed
symmetry of the integration as specified
in Four signs §4, including its hypotheses
on the November tree law and the transformed
repair, clipping, attachment and averaging
rules of Lifts §§1–2. All four seam signs
are now the same. A lifted proper signed
permutation about the common center
transforms the whole mesh into itself,
up to the indicated spin trivializations,
and the kernel and its retained terms
are equivariant for each real value of
the two scalar parameters. Reflections
are antilinear. The scalar terms at real
parameters are real by the paired
conjugation of Lifts §1. This use of the
finite symmetry includes the likelihoods
and failed predicates. An individual
choice of ordered path need not be
invariant.

## 2. Spin coefficient

On a short support on the lift use the
projected particle–hole matrix $P_{<}(p)$
of Lifts §3 with momentum $p$. At zero
momentum the chiral projections are
$P_\pm$. In the given spin basis put
$T_\mu=(\mathrm i/2)P_+\gamma_\mu P_-$
as there, with $\mu$ enumerating the axes.
The trace on this spin block gives
$\operatorname{Tr}(T_\mu^\dagger T_\nu)
=\delta_{\mu\nu}/2$ in the supplied
Euclidean metric. A same-type quadratic
coefficient has charge two modulo four
and is absent on this unmarked line by
Four signs §3. Constant gauge transformations
give the color identity in the opposite
block. The four $T_\mu$ span that spin
block over the complex numbers.

A constant vector fixed by pair flips
vanishes. Thus $P_{<}(0)=0$, and the
derivative has no derivative-of-projection
component outside the same block by
differentiating the two projection
identities. To see the form of its matrix
in the two vector labels, for any distinct
labels flip one and a third axis. The
coefficient changes sign and hence is
zero. A proper quarter turn equates each
pair of diagonal coefficients. The real
structure of Lifts (1) therefore gives
$$
 \partial_\mu P_{<}(0)=T_\mu\otimes J_{<}1_3,\qquad
                           J_{<}\in\mathbb R .                      \tag{2}
$$
Here $1_3$ is the adjoint color identity
and $J_{<}$ denotes the scalar of that
equation after summing the short supports.

The probe in Four signs (1) uses the diagonal
direction $e=(1,1,1,1)$ in lattice coordinates.
For the complete projected symbol $P_{E'}$
at identity its exact finite reading is
$$
 W^\chi_{q_f}(E')=
   \tfrac23\operatorname{Tr}
     \left[(T_0^\dagger\otimes1_3)
       \frac{P_{E'}(q_fe)-P_{E'}(-q_fe)}{2q_f}\right] .
                                                                    \tag{3}
$$
Index $0$ denotes the chosen axis of that
reading. The momenta are actual antiperiodic
momenta. Even permutations fixing $e$ act
transitively on the four axes. Thus replacing
$0$ by any one axis in (3) gives the **same
number** on the whole array. This argument
uses the traced, translation-averaged symbol,
so changing the common center does not
introduce a relative Fourier phase. Taking
the signed image of both the probing vector
and the spin test gives the same conclusion
by proper signed permutations. The linear
term of the short part is exactly
$\tfrac23\cdot3\cdot\tfrac12 J_{<}=J_{<}$.
It does not follow that the finite difference
equals that Taylor term.

Indeed Wave (2) with the changes of Four
signs §3 and Normalization §2 bounds the
difference by
$C(q_f+e^{-A m_L})\|E'\|_A/h^2$ in the
fixed-step notation there, with $A$ the
cover exponent, $m_L$ the cover threshold
and $h$ the slot parameter. The derivative
of the actual wave stencil of Wave (3)
is $-T_\mu$ in each direction. The fitted
scalar wave makes the full reading zero.
The equal and opposite copies eliminating
the residual short derivative are placed
on opposite sides of the threshold with
the same arguments and all their indicator
discrepancies retained. Thus (2) is
removed in all four components together.
Integration §2, (5) proves the same two
zeros, short and full, for the increasing
schedule with its own thresholds.

## 3. Gauge coefficient

For a scalar regular term at identity
color invariance kills the first derivative.
Differentiating gauge invariance shows that
its Hessian kills a gradient against any
second argument. On an injective lift a
curl-free affine potential is a gradient,
including the linear adjustment to the
quadratic primitive for forward differences.
Thus only the six constant curls occur in
the affine Hessian of the short terms.
At a common root the color form is the
given metric times a coefficient in the
two plane labels by irreducibility.
For distinct planes reverse an axis in
their symmetric difference. The product
of plane signs is negative, while the
real scalar sum is invariant. This also
eliminates a possible term pairing
complementary planes, which proper
rotations alone would allow. Permutations
equate the six remaining coefficients.
The removed scalar is precisely the one
clover square of Reset (2). Its coefficient
$d_{\rm loc}$ enters the extracted coupling
with a minus sign.

For the full sine Hessian in (1) the
normal direction $0$ of the sine and
its polarization $1$ can be any distinct
ordered axes. In four dimensions an even
permutation realizes each such choice,
using the two remaining axes for the parity.
The translation average of the quadratic
response is unchanged by shifting the
origin of the sine. Indeed the two equal
frequency terms vanish by translation,
since $0<q_g<\pi$ and $2q_g$ is not zero
modulo $2\pi$. In the opposite frequency
terms the origin phases cancel. Apply this
argument also to the denominator. The
factor of the squared curl is
$2\sin^2(q_g/2)/q_g^2\ge 2/\pi^2$ by
Reset §3. Its metric comparison gives
the same strictly positive lower bound
for $G_{q_g}(S_{\rm cl})$ in each test.

Writing $E_1$ for the regular correction
after the local subtraction, the second
shift is $d_q=-G_{q_g}(E_1)/G_{q_g}(S_{\rm cl})$.
It acts with a plus sign and does not
reintroduce a short Hessian by the cover
assignment of Reset §3. Thus with the
stationary increments $u_{g,s},u_{f,s}$
of Integration the actual shift and
recursion are
$$
 \Delta_s=d_{\rm loc}-d_q,\qquad
 \beta_s=\beta_{s+1}+u_{g,s}+u_{f,s}-\Delta_s .                     \tag{4}
$$
The fixed-ratio calculation uses Four
signs and Trajectory. The increasing one
uses Integration (5), (8) with its own
coefficients and the bound
$|\Delta_s|\le(\log x_s)^{1/100}/S_s$
in its notation. The latter has the
identical bare end by Alignment (1).
The bound in Alignment (2) on its terminal
coupling is not the definition of $x_*$.

## 4. Consequence and limitation

Equations (1)–(4) leave no independent
temporal and spatial kinetic adjustment,
or independent electric and magnetic
ones. Choosing a different probing axis
in the stated orbit changes neither
equation of the fit. In this argument a
fit is imposed on integrated coefficients
with the original action and prescribed
reference projections. At no point do
we substitute the flat-link free answer
for a fluctuating propagator.

This finite calculation is about the
kinetic coefficients **extracted** in the
actual recursion. Its remaining regular
array and exceptional terms are still
present. In particular the argument by
signed permutations does not give a
continuous symmetry of them. To exclude
an additional observable direction
dependence in the limit one needs the
full source law. For singlet polynomials
Symmetry Theorems 1–3 use the actual stress
flux on separated fields with $e=0$ from
Selection. Covariance (1)–(5) gives the
remaining diagonal mixing on these same
products. The other measured spinor
sources need even the cross term in
Measured columns (2). A test of only the
plane block or only the scalar wave
would miss that term.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
