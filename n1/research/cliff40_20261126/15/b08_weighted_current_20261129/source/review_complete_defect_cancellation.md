# Distinct review of the complete Ward-defect cancellation

29 November 2026 UTC. Human owner: Li Botao (`lbotao399-stack`).
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/weighted_source`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root/ward_cancellation`.
Original Wilson--Majorana B08.3; task `cliff40-15`, Issue 149,
PR 166. Immutable scientific input
`b9166c73bd3c4f1504f9ae9967b56086e67c199f`.

Reviewed file: `../ward/complete_defect_cancellation.md`.
Reviewed SHA-256:
`6707253363db283b53b40cb89bb6c33e3c0dc581c3159c782530fe0783aee0eb`.
Reviewed UTF-8 length: 11197 bytes.

**Decision:** equations (1)--(15) pass independent analytic review
with the stated full-source scope. The cancellation is useful for
combining the complete Ward defect before estimates. It proves no
new integrated sign, admissible mass sequence, or score increment.

## Exact differential and Grassmann signs

The incoming adjoint-rotated left derivative acts as `U T_j` on
the incoming link, so it is precisely the full right-invariant
derivative. Differentiating its transported coefficient in the
displayed left frame gives the contraction of the adjoint generator
with its own generator column, which is zero. Therefore the zero
divergence in (3) includes the coefficient derivative and is valid
without freezing it.

Haar integration by parts on the complete compact measure gives
the gauge action derivative with coefficient `1/g^2` and the
fermion action derivative with coefficient `1/2`. The latter is
even, so moving it past the complete spectator source produces
no Grassmann sign. Multiplication by `g^2 gamma_mu/2` and
`E_mu=-1/2` times the displayed action derivative then gives
the full cubic with sign `+gamma_mu E_mu lambda` and the
contact with coefficient `g^2/2`. This checks every sign and
factor in (4)--(5).

The input definition of `-R_force` has the opposite force
contribution, `-gamma_mu E_mu lambda`. Thus (7) is the exact
sum of all retained terms, including the Wilson, product and
Bianchi terms and every point-split cubic coefficient. The
complete Fierz rewrite is optional and cannot remove a neighbor.

## Complete fermion equation and support

Substitution of the original product/Clifford identity gives the
square-bracket expression in (8) with exactly `-m chi`. The
original full Berezin identity has the stated left derivative
and `C^(-1)` order. For the actual transposed probe, its local
contact is exactly the gamma(F_x) C^(-1) gamma(F_0)^T expression
in (10). This calculation retains all four spinor positions.

At the prescribed `t=N/3`, `3|N`, `N>=36`, the two time
regions have disjoint gauge-link support even after retaining
every temporal clover leaf. The gluino contact has distinct
site support as well. Thus both contacts vanish for the actual
separated probe. Temporal antiperiodic hopping signs remain
constant coefficients under Haar differentiation; no seam
operation in this proof changes them.

## Original physical quotient and remaining task

Using the original source relations

\[
s_1=\partial_0^cc_2-2\tau_1,
\qquad s_2=\partial_0^cc_1-2\tau_2,
\]

and the full Ward equation `b_i=-s_i-mc_i` gives

\[
b_1\tau_2-b_2\tau_1
=-m(c_1\tau_2-c_2\tau_1)
+\tau_1\partial_0^cc_1-\tau_2\partial_0^cc_2.
\]

This agrees exactly with the original physical mass definition
in the pinned `original_condition.md`. The full denominator and
both independent physical products remain unchanged. Equations
(13)--(15) are identities and a statement of the remaining task;
the paper correctly does not infer smallness of the last two
terms or assign a sign to them.

This cancellation also cannot remove a differentiated-density
column from an isolated electric source estimate: its partner
is the gauge-force part of the complete Ward defect, and its
complete spectator derivatives are the contacts in (7) and (9).
The distinction is stated accurately in the reviewed file.

No interacting integral or finite-mode replacement is used in
this review. The input definitions were checked directly against
the full local reading copies of `current_and_ward.md`,
`original_condition.md` and `physical_current_discrete_wronskian.md`.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/weighted_source`.
