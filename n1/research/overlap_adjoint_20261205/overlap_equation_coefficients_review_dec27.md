# Independent review of the equation and current coefficients

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Coefficients (1)–(6)](overlap_equation_coefficients_dec27.md)
under its cited hypotheses and choices.** Reviewed working-tree blob
**0a46259bb8712ea3a6703948eb1bdb45b4abc0fb** against
**3f68a075aa5dadeddbc50ca90ef3c5e46a4ee26c**. All 17 local pins
match. The November PDF has blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.
I retain the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, antiperiodic spin on all four axes, fixed collar,
zero angle, trivial imposed center, orientation, positive exponent,
all saturations, one denominator and the stated order of selections.

## Depth and decay

In [Common (4)](overlap_schedule_common_dec26.md) the retained
residue supplies arbitrarily late admissible cutoffs. On a plateau
with fixed $L,h$, the argument of the floor in (1) grows by $1/3$
per added step. The full interval can therefore start strictly after
the preceding ramp. Extend past the cutoff before the next ramp.
From $3m_*\log L\le\log M_{0,N}$ one gets
$x_s\ge(2x_N+x)/3$ and $1\le t_s/t_N\le\sqrt{3/2}$
on this interval. The fitted bounds from
[Step](overlap_schedule_step_dec26.md) give $x_N/\beta_{s+1}\le4$.
The construction uses the strengthened selection before taking
subsequences.

In [Rows §1](overlap_complete_breaking_dec26.md) the product
difference kills a constant factor, the clover derivative on
an affine curl gives its slope, and the Wilson incidence gives
the same slope. Linear Bianchi vanishes. At flat links $2D-K$
kills both constant and affine spinors. The bare profile is read
at its own root. Thus the coupling-free one-slot input has zero
leading moments. On the first step use the physical Wilson
projection of [Bands (1), (6)–(7)](overlap_schedule_bands_dec26.md)
with $M=1$ at input. The principal slope costs one more $L^{-1}$
than the constant, and the alias zeros suffice at each child.
The constant three-slot reading vanishes by
[Supercurrent, Lemma 2](overlap_supercurrent_separated_dec25.md).
These are cover calculations.

After the first step the four bounds of
[Stretch §§2–3](overlap_channel_jets_dec27.md) on the zero
readings, including $\sqrt L$ per child sum, have diagonal
powers $L^{-1},L^{-1},L^{-3},L^{-1}$. The fourth norm is
$x_N\|Q\|$. Its forcing contains $x_N/\beta_{s+1}$ once
by [Jets (6)](overlap_regulator_jets_dec27.md).
Scaling by another $\sqrt L$ per step makes each diagonal
coefficient at most $C_j/\sqrt L\le1/4$.
The first step and all strictly lower-order forcing may use
$C'_j$ after $L,h$ are fixed. Summing successively over the
four orders costs at most $4/3$ per geometric sum. Undoing both
factors gives $L^{-m}$ in (3). Finite-chart corrections are made
on each output of the cover calculation with that input size.

## Raw contacts and the local estimate

The sign of the negative cubic in the breaking becomes positive
on the ket by $\mathrm i^3/\mathrm i=-1$ in
[Words (3)](overlap_occupied_words_dec24.md).
Keep both one-slot terms of Supercurrent (9a) with the breaking
sign. For the actual occupied projection $\Pi$ and the oblique
contraction $M$ of
[Rectangular (6)–(7)](overlap_occupied_determinant_dec24.md)
on the regular chart, $\Pi M=M$ and $M\Pi=\Pi$.
The internal and remaining contractions in the two orders give
$$
 \Pi+\Pi M(1-\Pi)=M,\qquad
 (1-\Pi)+\Pi(1-M)(1-\Pi)=1-M.
$$
The open creation end kills $\Pi$ and the hole end lies in
its range. For three letters the pairs $(1,2),(1,3),(2,3)$
have signs $+,-,+$. This proves the equivalence in
[Integrated §2](overlap_regulator_step_dec27.md) with one pairing
at most. A flat one-slot result vanishes by adjoint color.
The flat three-open term has zero connected covariance with
an additional vertex. Its first variation and the paired
response cost $C'_j(1+b_N)^{C'_j}g^2t_s$ before division.
The linear collar factor is $-2\kappa/(\beta_N-2\kappa)$
times the Wilson row. The residual differentiated force starts
at cubic link order by [Support §4](overlap_regulator_support_dec27.md).
On failures keep the full face derivative and use the corrected
startup price of [Equations, Lemma 2(a)](overlap_schedule_field_equations_dec26.md).

For later steps use the **proof** of
[One step §§1–4](overlap_channel_step_dec27.md), linear in
the entering lists. Setting the top reading to zero in its
conclusion would lose the entire error estimate. The stationary
tree and the joined marked-first covariance are already in (3).
All other terms have the input factor $L^{-m}$. At fixed centered
Gaussian argument only $R=j+1$ derivatives of the actual residual
are used. With $g=x_{s+1}^{-1/2}$ the higher remainder obeys
$g^4/t_N\le\sqrt{3/2}\,g^3$. By
[Regular (1)–(2)](overlap_channel_regular_dec27.md) the two
leading polynomial allowances cost $S_N^{1/32}$ each. Since
$g^2\le3/\beta_N$, this leaves the reserve in (4).
Use the same linear placements and signed mask compensations
for every column and row before subtraction. These estimates use
no equality of readings under independent choices of expansion.

## Ordered ascent and projection

The first $z'_{N-1}$ already contains $\mathcal M_{N-1}c_N$
of [Breaking (7)](overlap_schedule_breaking_dec26.md).
After scaling the unread recursion by $L^{N-s}$ its multiplier
is $C_j/\sqrt L$, and the forcing gains one fixed factor $L$.
The inverse is in order
$\mathcal M_{N-1}^{-1}\cdots\mathcal M_s^{-1}$.
Thus its lift costs $(4/\sqrt L)^{N-s}$ against the decay.
Each lower step costs $4C_{J_l}/L_l\le1/3$. For $L\ge256$,
$$
 (4/\sqrt L)^{m_*}\le L^{-m_*/4}
 \le L^{1/4} M_{0,N}^{-1/12}.
$$
Step (3) and Regular (2) absorb the fixed-ratio constants
into the remaining $S_N^{1/8}$ allowance, proving (5) and
the vector bound in (2).

By [Series (7)](overlap_regulator_series_dec27.md) the gauge
vector is its third field column minus the force, collar and
overlap vectors. Its third field entry has modulus at least
$1/2$ eventually. Both $|e_N^i|$ and the norm of the current
difference $(x_1,x_2)-v$ on the gauge vector are bounded by
$C S_N^{1/4}/\beta_N$. Their product gives (6).
[Parts (3)](overlap_schedule_regulator_parts_dec27.md) then
gives the two summed bounds. Reflection exchanges the charges.

I checked 216 ordered cubic words and 648 possible pairs using
the occupied line through $(1,2,-1)$ and oblique contraction
$(1,2,-1)^T(4,3,-1)/11$. I also checked 72 exact noncommuting
ascents, 13,501 plateau windows, 825 power comparisons and the
symbolic two-current projection in Python 3.13.2 and SymPy 1.14.0.
These checks concern coefficients. The estimate leaves open
the removal of a completed gauge term at coincidences.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
