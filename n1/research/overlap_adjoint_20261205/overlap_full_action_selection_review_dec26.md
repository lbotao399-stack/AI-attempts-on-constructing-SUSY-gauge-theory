# Scientific review of the zero-energy selection for the common schedule

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08, D09,
E12.2, E14.2, F05 and F06. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer.

**ACCEPT [Selection §§1–2](overlap_full_action_selection_dec26.md)**
at blob **c47c278f5e4a4b6394f08b686e5bd419a4420732** under its
stated hypotheses. I matched all seventeen local input blobs
to **8fe34ccf818e7750409273e3bd343a27caa83c1f** and to disk.
In particular I used [Energy](overlap_vacuum_energy_zero_dec26.md)
**d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a**,
[Common](overlap_schedule_common_dec26.md)
**c07cdcd69795530093b3566ba10ce8640ca61923**,
[Older](overlap_schedule_older_fields_dec26.md)
**9619a59c52f07cfea9d24405b46bfa1a675e0575** and
[Generation](overlap_schedule_generation_dec26.md)
**702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.
I checked (123.7) on p. 1001 and Proposition 118.6 and
Lemma 118.7 on pp. 954–955 of the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
The transfer uses a single ordered product with shared draws.
No multiplicative transfer of arbitrary odd factors is needed.

## 1. A single displacement

With $L=3^k$ fixed, Energy (15) allows $K$ and $C_1$
fixed before increasing $x$. The mesh in
[First boxes §1](overlap_division_small_dec24.md)
**f96d956f87a57a263ab083e8f49b8460e0f8896c** obeys
$$
 C_L b(x)\le n_0\le 3C_L b(x),\qquad
 n_0\,3^i\le 3^{kK}C_L b(x)\quad(0\le i<kK).
$$
Thus one can also impose $n_0\ge n_*$ and
$n_0\ge(\eta_0\rho_0)^{-1}$ of the local Ward fit.
The interval has length $R_x/8-C_1>23R_x/200$.
Its interior maps by $t=\delta/R_x$ into $(0,1/8)$.

The diagonal on $(i,l,q)$ is countable. Local uniform
convergence gives convergence of derivatives on interior
compact sets. Off the vacuum zeros, Energy Lemmas 5–6
and (13) fix the energy of each possible functional limit by
$$
 e_i^{[l]}=
 -\frac{\partial_\delta r_i^{[l]}}
 {4\varkappa_i^{[l]}\mathcal V_i r_i^{[l]}} .
$$
Only the analytic data must be selected before $\delta$.
The auxiliary flux ensemble uses the same bare coupling.
The physical functional is always that of ensemble A.

For the increasing exponents in Selection §1, Tonelli gives
$$
 \int_{I'}\sum_{\substack{n\ge1\\\mathrm{selected\ periods}}}
       |e_{i_n}^{[0]}(\delta)|\,d\delta\le1 .
$$
On these exponents (1) gives finite lower limit of the
deficits almost everywhere. Take $H_t$ strictly above
that lower limit and keep the infinitely many admissible
exponents. If the upper bound $M$ is enlarged for P, the
deficits and $H_t$ increase by the same constant.
The exponent $(M-H_t)V_0$ is unchanged. The
[Target §2](overlap_division_target_dec24.md) null set
pulls back to a null set. The vacuum zero sets and
[Ward §4](overlap_antiperiodic_ward_dec25.md) exclusions
over depths, periods and a fixed countable family of
weights are countable. No intersection over arbitrary
target-dependent sequences is required.

At each retained period convergence gives (2) beyond
its own onset. On every further volume subsequence of
convergent old data, Energy Lemma 7 and (25) give
$$
 e=-m/a=\lim_n(-m_{i_n}/a_{i_n})=0,\qquad a>0 .
$$

## 2. Refinement and transport

At plateau start $b$, first keep one cutoff in the recurring
class of $b$ modulo $k(j)$ beyond the required thresholds.
Since $k(j)$ divides $k(j+1)$, at least one subclass still
has infinitely many larger depths. Arbitrarily late endpoints
in it differ from $b$ by whole multiples of $k(j)$.
This pays each finite delay, including the next entrance
and the cubic growth condition. The $lK$ shifts served
only in Energy. Common (1) keeps both microscopic data
exactly and (3) applies after each old onset.

The additional constants of Generation §2 are finite at
each order. The joint limits use fixed lists and a prescribed
countable collection of shrinking sequences. Independent
derivative columns may be included by Short §1 and
Equations after (15b). All refinements preserve the old
limits at each period, then the old volume limit. A uniform
onset in all periods is unnecessary.

For separated positive-time words, reflection leaves
the two halves separated. Older (10) and Theorem 2(c)
therefore preserve the reflected scalar products, including
their null spaces. Part (b) gives dense range through
dimension $9/2$. The range of the completed isometry is
closed. By Generation Theorem 2 and Corollary 2,
$$
 \mathcal H_{\mathfrak G}=\mathcal H_{\mathfrak M}
 =\mathcal H_1^{\le9/2},\qquad
 \mathcal J\mathcal H_{\mathfrak M}=\mathcal H_2^{\le9/2}
 =\mathcal H .
$$
The six bilinears and conserved currents suffice for this
density. Profile translations intertwine on the generating
words. Thus the transported generators are the physical
translation generators. [Cone (28)–(30)](overlap_forward_cone_dec26.md)
transport with domains $\mathcal J D(Q_\alpha)$ and
$\mathcal J D(Q_\alpha^*)$, the estimate on
$\mathcal J D(H^{1/2})$ and the algebra on $\mathcal J D(H)$.
The connected representation uses [Rotations,
Theorem 3](overlap_rotations_dec26.md)
**85f13a2f3805d247d5966581607b14f31523f1a6**.

[Matching (1)–(2)](overlap_current_comparison_matching_dec26.md)
**9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1** gives
$C^2 U_{d,N}=C^1$ at both lowest weights.
[Line (6)](overlap_physical_current_line_dec26.md) inserts
the same current factor $a^{-1/2}$ on the two sides.
Older Theorem 2(c) identifies this map with $r$ in the
corresponding coordinates. Older (14) uses $r\Theta^1$.

## 3. Checks and scope

I used **git hash-object**, **git rev-parse**, **sed**,
**rg** and **python3.13 -I -B -W error**.
The [Energy](check_overlap_vacuum_energy_zero_dec26.py),
[Schedule](check_overlap_schedule_dec26.py),
[Joint](check_overlap_joint_schedule_dec26.py),
[Older](check_overlap_schedule_older_fields_dec26.py)
and [Generation](check_overlap_schedule_generation_dec26.py)
checks passed. I also tested 56 plateau transitions with
exact integers on sparse depths $p^{m^2}$ plus a string of $m$
alternating base-$p$ digits zero and one, for $p=2,3,5,7$
and both starting digits. I checked both congruences, the
interior cutoff and growth beyond the cube of the start.

These finite tests do not establish the analytic inputs,
which I took as hypotheses. The decision concerns the
common selection and transport on separated polynomial
words. It gives no fixed arbitrary sequence of periods,
higher individual field action, identity at coincident arguments,
vacuum uniqueness or mass gap. No grade.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
