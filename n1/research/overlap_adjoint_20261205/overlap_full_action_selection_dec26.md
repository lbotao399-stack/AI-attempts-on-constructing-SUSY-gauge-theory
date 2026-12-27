# Zero vacuum energy and the common schedule for all local fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08, D09, E12.2, E14.2, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **8fe34ccf818e7750409273e3bd343a27caa83c1f**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use (123.7), p. 1001, on the order of the two selections,
and Proposition 118.6 and Lemma 118.7 on pp. 954–955 for
the transfer of a product. The estimates and choices below
are conditional on all the hypotheses in these adjoint results.

* [Energy §§1–2, 5–7 and (25)](overlap_vacuum_energy_zero_dec26.md)
  **d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a**.
* [Target (1)–(4)](overlap_division_target_dec24.md)
  **6936a3f4221a396b3ca9ba879d862c113940fb99**.
* [Original trajectory §§1–2](overlap_antiperiodic_common_dec25.md)
  **7b906167516995dad0b39bbe0d74309ae5ea4eb4**.
* [Ward §§3–4](overlap_antiperiodic_ward_dec25.md)
  **6ef50c5fd45efc5c925354a156d48a4df93dede7**.
* [Common (1)–(4)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Integration §§1–2](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Limits §§1–5](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Joint §§1–4](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume §§1–4](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Short §1](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Equations, Theorem 1](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Older §§4–5](overlap_schedule_older_fields_dec26.md)
  **9619a59c52f07cfea9d24405b46bfa1a675e0575**.
* [Generation §§1–2 and Corollary 2](overlap_schedule_generation_dec26.md)
  **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.
* [Line §§1–4](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.
* [Cone, Theorems 2–4](overlap_forward_cone_dec26.md)
  **d62c681a43badce702f3eccd0bf1cf00f0b3b70a**.
* [Angular action through five, Theorem 1](overlap_cubic_rotations_dec26.md)
  **761076e776bd379ccd248d98130a9c9072e2fe91**.
* [Local action through five, Theorems 1–2](overlap_cubic_locality_dec26.md)
  **4d39f60869169d39366f34ac735f30bb0172b370**.

## 1. Common choices before the first limit

Older §5 and Generation Corollary 2 leave the vacuum
energy of the older representation as a hypothesis.
Here we impose the selection of Energy **before**
passing to the common schedule. Take the original
massless SU(2) adjoint Majorana overlap with spin
antiperiodic on all four axes, periodic gauge links,
trivial center background, and all undivided minors
normalized by its one vacuum. Use the constants of
Original trajectory §1 with the additional lower
bounds of Energy. The original ratio $L$ is the
$L_1$ of Common. The same lattice and the same
bare coupling in the two ensembles in Energy are
essential. Only its ensemble A occurs in the
conclusions here.

Fix a sequence of depths $N_j$ as in Energy §5
before choosing the physical target. In particular
one can include in its compactness argument all
fixed period exponents $i$, nonnegative shifts
$lK$ of the depths, and all fixed coupling
coordinates, a countable diagonal choice. Here
$K$ is the fixed increment in Energy (15).
The compactness for the unshifted vacuum includes
the disk of Target §1. In using Energy §5 the
functionals at a given real target can still be
selected afterwards as specified there. There is
no simultaneous assertion of pointwise compactness
for uncountably many functionals.

In the notation of Energy (23)–(25), with displacement
$\delta$ on $I'=[C_1,R_x/8]$, choose increasing period
exponents $i_n$ so that
$$
       \int_{I'} |e_{i_n}^{[0]}(\delta)|\,d\delta < 2^{-n}.
$$
Here $e_i^{[0]}$ is the fixed-period energy density
at the unshifted cutoff sequence. The series of
the absolute values is integrable on $I'$.
By Energy Lemma 6(a), writing $H_i^{[0]}$ for the
deficit there, and using Fatou on **these** exponents,
$$
   \int_{I'}\liminf_n\exp(\theta_0 H_{i_n}^{[0]}(\delta))\,d\delta
             \le \liminf_n\int_{I'}\exp(\theta_0 H_{i_n}^{[0]}(\delta))
                           \,d\delta <\infty .                       \tag{1}
$$
Thus for almost every $\delta$ in this nonempty
interval the energy tends to zero and the deficits
have finite lower limit. Also remove the exceptional
sets of Energy Theorem 1 and Original trajectory
§1, in particular the vacuum zeros, the exceptional
set of Target §2 with $t=\delta/R_x$, and the
countably many Ward zeros. These selections all use
the unshifted $N_j$ or its limits. Fix any remaining
interior $\delta$. Set $x_*=x+\delta$ once. Select
a further subsequence of the $i_n$ with deficits
bounded by the finite $H_t$ of Target §2. Neither $x_*$ nor $H_t$
will be chosen again.

At every such period $d=3^{i_n}$ the original
compensated vacuum $D_{i_n,N_j}(t)$ therefore obeys
$$
       D_{i_n,N_j}(t)\ge \tfrac12
               \exp\{(M-H_t)V_0\}\qquad (j\ge j_0(i_n))              \tag{2}
$$
by Target (2). Here $M$ is the vacuum upper-bound
constant of Target and $V_0$ the site volume at the
original reference. Equations (1)–(2) use the same
normalization in the two notes. The value of
$j_0$ need not be bounded in the volume. For the
original finite data retain the local Ward fit of
Ward (10), including its bare mass zero, and the
coupling fit of Original trajectory (1).

## 2. Refinements and the selected representation

Use the periods of (2) in steps 3–4 of Original
trajectory. The compactness arguments there take
subsequences of any such sequence. They use only
the fit, the nonzero fixed-period limits and the
uniform bound on the deficits for this choice.
Choose the old functional and all its required
limits. For a countable list of periods one can
first use one cutoff subsequence for all of them,
passing to its tail separately in (2) at each
period. Select periods only after these fixed-period
limits. The original functional so obtained has
$$
             e=0                                                     \tag{3}
$$
by Energy (25) and its proof. In particular no
arbitrary subtraction from the stress tensor or
the Hamiltonian entered (3).

Apply Common to the old **remaining** depth
sequence. Its arithmetic requirement is satisfied
by taking an infinitely recurring class modulo
the first power exponent $k(J_0)$ of $L$ and
placing the first reference $s_1$ sufficiently
far out in that class. At each change of order,
the next exponent is divisible by the previous
one. After keeping one depth sufficiently far
out on the present plateau, choose the next
infinitely recurring subclass from the larger
depths and end the plateau arbitrarily late in
that subclass. This is Common (4). In particular
an arbitrarily sparse set of old depths allows
the extra finite requirements of Short, Equations
and Generation at each order and the increasing
lengths of the plateaux. No common residue for
all orders is required.

At every retained cutoff the two microscopic
spacings and bare couplings are identical by
Common (1). The terminal estimate Common (3)
uses (2), so this refinement does not demand
a new period selection outside our list.
Use Limits, Joint and Volume, retaining also
the independent columns for total derivatives of Short §1.
The additional selections in Equations, Older,
Generation and Line are again restrictions to
further such subsequences, in the same order.
For example if a limit of the old coordinates
was taken at each retained period, any further
restriction of the depths has those same limits
at all those periods. The old volume limit is
unchanged on any further subsequence of the
periods. The depth shifts $lK$ were used for
the proof of Energy. The new schedule need not
contain those shifted cutoffs. This establishes
(3) with the stated common choices.

For this choice, the isometry $\mathcal J$ of
Older Corollary 2 from the old space through
dimension $9/2$ is **onto the full reflection
space of separated local polynomial words**.
Indeed Generation Theorem 2(b) gives density of
the images of the six bilinears and the conserved
currents. Corollary 2 there now applies with
(3). The old isometry on the current multiplet
therefore transports the Hamiltonian $H$, its
spatial momentum $\mathbf P$, the positive-energy
bound $H\ge|\mathbf P|$, the four supercharges
and the connected spacetime representation to this
space. Translations are the original translations
of profiles by the intertwining in that proof.
The stress tensor used below is $r\Theta^1$ of
Older (14), with $r$ its finite field map. The
low odd and bilinear identifications agree with
Line on separated tests by Older Theorem 2(c)
and the exact finite single-field comparison in
Line (6). Equivalently the two identifications on
each such direction give identical separated
pairings with the low fields, which separate the
directions by the reflected tests of Line §1.
Keep the normalization of the old charges and
their currents together.

This selects a common limit for almost every
target in the stated interval for the fixed
initial sequence. It gives no assertion for
arbitrary already chosen periods or all values
of the coupling. The unitary identification alone
does not establish the action on higher individual
fields, their products on diagonals or a spectral
gap.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
