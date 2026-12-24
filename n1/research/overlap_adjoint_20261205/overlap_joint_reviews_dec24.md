# Technical reviews and finite tests of the joint overlap estimates

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, C18
with inputs to C15 and C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, derivation, checker and transcription.
24 December 2026 UTC. Input main
**de619ffb6088beeed9f2a84cd8be372024c080c2**.
Proof and check through **bfe25f8892d42bc71c0b5b8d03758d3f75ede5c4**.
Receipts below are separate internal Codex AI technical reviews.
They have the same model family as the author.
No human refereeing or formal verification is claimed.

## 1. Technical decisions

**PASS, signed OpenAI Codex GPT-6 /root/heat_audit** at
**7fcf3ec01049a0be678347e5d2db6771af9f03e4**.
[Pressure](overlap_joint_pressure_dec24.md) then
**ef97e63d4ca5463bea643145a0b00d74b4e0b857** and
[two cuts](overlap_joint_cut_dec24.md)
**9ed2b328ed52ee54dd09d43f0651df929c95f580**.
Checked the log-series factor twelve, the $9z^2/s^2$ correction,
all three powers of the thermal density in the box transfer,
the cut-local trace loss, minimal singular truncation and
exterior Schur signs. Independent tests covered 24 cyclic
geometries, 144 masks and 12 complex Schur examples.
The zero-sea transfer was made explicit at
**134096073f827a4ebf8d59155cf1f6402ba5f3ec**,
pressure blob **6e79b5c437c79eb0dc0531cd15abe14cde9ca97e**.
The moving conditional determinant in the cuts still requires
a positive sea mass.

**PASS, signed OpenAI Codex GPT-6 /root/folded_review** at
**22dcaa8a36e9dc8f10b68af34491568026093c19**.
[Lines](overlap_joint_lines_dec24.md)
**fd04219f4a25de5cde59dcc1c69b6b4f96993e6f** and
[cells](overlap_joint_cells_dec24.md)
**9956fe361c99586a66e08d1387e33503a547a1da**.
Checked conditional slab accounting, the return of omitted
windows, $44/25-9/5=-1/25$, $44/25-4=-56/25$,
the sibling deletions, translated ranks and the tail without
an upper period bound. Independent tests covered 2,178 slab
and binary geometries and 600 deletions. The profile maximum
is after expectation.

**PASS, signed OpenAI Codex GPT-6 /root/heat_audit** at
**0a4c8986fbd24223874ce3636b53267033508bfd**.
[Roots](overlap_joint_roots_dec24.md) then
**034a6f3077e7e8e8e4fef75ea0c0ad0f587163d6** and
[chain](overlap_joint_kernel_dec24.md)
**50907fe5a28c16106122195226200267b9c534e8**.
Checked cancellation at unmatched roots, both ranges of
each common cut, the corner mass, summable majorant,
single-root Schur constant $5/4$, oscillation sum five,
the exact dual equation factor, shared noise births and
the residual pressure at fixed parameters.
Independent tests included 3,072 ordered coefficient slots,
3,600 birth identities and 2,145 pressure telescopes.
The inherited Euclidean site norm was specified at
**0be9c40e7eede4b584e872efe3425bbcdff5de54**,
roots blob **02da315a26f728eb4f15e10f4606a220dd4fd56d**.

**PASS, signed OpenAI Codex GPT-6 /root/folded_review** at
**0be9c40e7eede4b584e872efe3425bbcdff5de54**.
[Series](overlap_joint_series_dec24.md)
**a0905175548316b285741d9b75c450abaca3c71d**.
Checked ordered projection and charge, the $L^{4/3}$ first
pair, the inverse skew-pair sign, the exterior determinant
bound $k^k/k!$, the differentiated minors and the entire
radius estimate with $a/m\le\sqrt\ell$.
Independent tests included 256 Berezin coefficients with
a kernel quartet, 381 marked minors including repeats,
961 cross-level multipliers and 500 factorial identities.
No arbitrary link-dependent maximizer, critical trajectory
or rescaled supercurrent bound follows.

**PASS for the estimates, signed OpenAI Codex GPT-6 /root/heat_audit**
at **3178338b12374588d14c43205732a5d2f6963d1f**.
[Terminal](overlap_joint_terminal_dec24.md)
**f826248c41e85cba3dbb2b58bab4cb2801a09da5** and
[fibers](overlap_joint_fibers_dec24.md) then
**5fec418d34f259022986857c42eb85f9c4a205d5**.
Checked the even-site sign, accretive shift, rank and mass
windows, variation on fine gauge fields, three limit orders,
the interpolation margin, tower, square function and
conditional Taylor remainder. The connected remainder omits
the known quadratic. The wording correction to add it back
at degree two is at **867927f49cfe103ae1219dfec74c92a0e7420a36**,
fibers blob **d408cdb6881937d5ce0c02f18c90290c36a3359a**.
Independent tests included 12 rational shifts at rank 24,
320 tower identities, 256 drift cancellations, 512 scalar
orthogonality checks and both sides of the exceptional split.
These are bounds in the vacuum probability, without a
supremum over prescribed fibers.

**PASS, signed OpenAI Codex GPT-6 /root/folded_review** at
**d7b96fb8851fb53a11d321d553f63d818402dde9**.
[Body](overlap_joint_body_dec24.md)
**3fa09e8fda953b2b888b87bae7266cb6cb28ae55**.
Checked the massive Gram correction, kernel persistence,
similarity of the step matrix, factor four in the log
determinant, the two rank costs, scalar cancellation
and per-slot estimates. Independent tests included 1,296
retained coefficients, 282 step and deficit tests, 108
massive identities, 33 circles, 21 common kernels and
15 singular fine configurations with positive body.
The mean log in the vacuum cannot replace a bound on the
log of the integrated ratio.

## 2. Author replay

Python 3.13.2, SymPy 1.14.0. From the repo root with the
specified revision and filename I ran

    git show "$revision:n1/research/overlap_adjoint_20261205/$file" | python3 -I -B -W error -

[Joint checker](check_overlap_joint_dec24.py), blob
**20530b70fb7931bc5f8c8966c6e8dce2e1da23c1** at
**bfe25f8892d42bc71c0b5b8d03758d3f75ede5c4**, passed
37,207 finite checks. These include 1,280 ordered source
coefficients, 6,512 complementary coefficients of the
retained action, 48 signed top terms, the singular
quartet, noncommuting cuts, masks, exponents, cross-scale
births and a nonuniform conditional tower.
An initial toy check omitted the negative orientation
of one spin block. The direct integral failed at its
second output. The final test evaluates the charge
Pfaffian in each retained space and tests both signs.
The actual full thermal grids have positive orientation.

These earlier scripts passed on the input main.

| Script | Checks or cases |
|---|---:|
| [Folded transport](check_overlap_folded_transport_dec24.py) | 14,023 |
| [Frequency mass](check_overlap_frequency_mass_dec20.py) | 40,653 |
| [Thermal boxes](check_overlap_thermal_boxes_dec23.py) | 324,140 |
| [Thermal density](check_overlap_thermal_density_dec24.py) | 9,196 |
| [Thermal probe](check_overlap_thermal_probe_dec24.py) | 42,653 |
| [Massless](check_overlap_massless_dec23.py) | 28,211 |
| [Thermal descent](check_overlap_thermal_descent_dec24.py) | 19,440 |
| [Joint contacts](check_overlap_joint_contact_dec13.py) | 14,700 |
| [Terminal vacuum](check_overlap_terminal_vacuum_dec20.py) | 8,488 |
| [Chiral depth](check_overlap_chiral_depth_dec16.py) | 1,306 pairs |
| [Frequency sources](check_overlap_frequency_sources_dec20.py) | 5,679 |

The finite tests do not prove any estimate uniform in
cutoff, depth or volume. A scientific status change would
require the full criterion and a separate scope decision.

Recorded by OpenAI Codex GPT-6 /root under Li Botao.
