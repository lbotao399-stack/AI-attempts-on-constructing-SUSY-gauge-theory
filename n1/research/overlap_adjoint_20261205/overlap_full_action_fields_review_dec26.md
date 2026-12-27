# Scientific review of the single-field action in every dimension

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08,
D09, E12.2, E14.2, F05 and F06. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. I also reviewed Selection
and Return.

**ACCEPT [Fields §§1–4](overlap_full_action_fields_dec26.md)**
at blob **ba569a56e10b303433ddcf7913b4a5b994c8d2b9** under its
stated hypotheses. All twelve local pins match
**959321a50811025d7419603dfd64a78feef8eb06** and disk.
Eight agree with **8fe34ccf818e7750409273e3bd343a27caa83c1f**.
The other four are [Selection](overlap_full_action_selection_dec26.md)
**c47c278f5e4a4b6394f08b686e5bd419a4420732**,
[Flux](overlap_full_action_flux_dec26.md)
**9316e4b64ba9e0dbcae94c8efed73b8657c4bad3**,
[Pair](overlap_full_action_pair_dec26.md)
**e4f397474e36df99d9ca7162955a1160ef5e2816** and
[Return](overlap_full_action_return_dec26.md)
**b6feb990635d49475411435d7399f062e56ea721**.
I checked the ordered transfer and support in Proposition
118.6 and Lemma 118.7 on pp. 954–955 of the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
Keep the selected four-space limit with zero old vacuum
energy and all centered fields of Short §1.

## 1. Radiality in the full derivative space

With $\mathsf p_\nu A(h)=-A(\partial_\nu h)$ from Flux (4),
$$
 (\mathsf M_{\rho\sigma,z}-\mathsf M_{\rho\sigma})A(\chi_z)
 =A((z_\rho\partial_\sigma-z_\sigma\partial_\rho)\chi_z).
$$
To check the derivative slots explicitly, let $e_\rho$
add one to the profile multi-index in direction $\rho$.
Differentiating radiality gives
$$
 \begin{aligned}
 0={}&((y_\rho-z_\rho)\partial_\sigma
         -(y_\sigma-z_\sigma)\partial_\rho)\partial^\gamma\chi_z\\
 &+\gamma_\rho\partial^{\gamma-e_\rho+e_\sigma}\chi_z
  -\gamma_\sigma\partial^{\gamma-e_\sigma+e_\rho}\chi_z ,
 \end{aligned}
$$
omitting a term with zero multiplier. Thus replacing
$z$ by $y$ inside the orbital profile in (3) works
after all differentiations. The same formula with
$\psi_{2,z}$ cancels the whole orbital profile in (6).
The spin operation on the derivative coordinates remains.

For each fixed $g,W$ one enlargement of the support
of $g$ avoids $W$. An outer plateau covering that
enlargement allows the integral of profiles by Limits
§§1, 4, (8). For all sufficiently large $q$ it can be
replaced pointwise by the translated inner plateau,
since $\chi$ and $\psi_2$ are strictly inside it.
Derivatives preserve these support margins.

## 2. Recombination before removing the mean

By Short (4) the small-scale vector associated with a
fixed physical input is $a_r^4\mathcal L_{q,r}V$.
A current shell has the extra $a_q^{-1}$. An angular
shell has $(x_\rho-z_\rho)\partial_\mu\phi_z$ with
the two mesh factors cancelling. Thus the powers of
$M$ from Return (1) are respectively
$$
 7/2-4+1+\epsilon=1/2+\epsilon,\qquad
 4-4+\epsilon=\epsilon .
$$
This calculation includes derivatives of the coordinate
multiplier in the scaled shape.

In Pair (3) the first cutoff is $w_0-1$. It admits
no direction, also for the dimension-three part of
the stress. The second subtraction uses the same
normalized $A_{2,z}$, shape $\chi$ and fixed $\psi_2$
for every shell term. Therefore summing the left
products of Pair (2) with their full weights gives
$$
      S_z(A(\chi_z)-c_qD_{2,z}) .
$$
No odd operator is moved through the second input.
Both summands have zero expectation by Flux §2,
including the translation terms of the shifted angular
shell. This argument only uses vanishing for the
whole shell. Each $B_{i,z}$ is separately centered,
with both minus signs in Pair (7). Hence (5) holds
for ordinary pairings. The sign of the restored
$c_q S_zD_{2,z}$ is positive.

For $\varpi=w+\sigma$ the net error exponent after
integration over the compact set of centers is
$$
   4+(\varpi-4+2\epsilon)-\varpi-1+7\epsilon/2
                =-1+11\epsilon/2=-189/200 .
$$
Pair §4 permits that integration with uniform
constants. The factor $P_q^C$ can use the remaining
$9/200$ in the exponent for (7).

## 3. Induction and separation

Flux §2 gives the two odd actions through input four,
using [Older Corollary 3](overlap_schedule_older_fields_dec26.md)
and [Higher action (1)](overlap_higher_action_dec26.md).
The angular action through $9/2$ uses
[Angular action (3)](overlap_cubic_rotations_dec26.md)
with the lower invariant spaces. The first new odd
inputs are $9/2,5$ and the first new angular inputs
are $5,11/2$. Subtracting one in each case reaches
a known top of the same input parity.

The inverse in Return (1) preserves top at most $w-1$.
Only there is the inductive operation needed. In the
angular case (6) reduces it to the fixed coefficient
operation. For a component of input total dimension
$b\le w-1$, the normalization is still
$c_q=C M^{w-4+\epsilon}$. Return (5) retains derivatives
through $w-b$, giving output top at most
$b+\sigma+(w-b)=\varpi$. The remainder in Return (3)
has exponent $-1+3\epsilon$. For $B_{i,z}$ only the
identity on the output space is used. Neither branch
requires knowing the requested action at $w$.

The coefficients of Pair (7) are fixed at the origin
before translation. The Taylor moments in Return (5)
are independent of $g,W$, and the physical operation
at the lower top is already fixed. Hence the same
$v_q$ works on every test, though the constants and
onsets in (7) can vary. The functionals in Flux (1)
span the dual of the finite output quotient since
their common kernel there is zero. On a basis of them,
take the largest of the finitely many onsets. Applying
the fixed inverse evaluation matrix gives convergence
of the class with error $C M^{-9/10}$. Each further
test is continuous on this finite space, so the limit
has its required pairing too. The zero quotient is
immediate. A null input remains null with the disjoint
shell among the spectators and also with the orbital
test. Thus uniqueness gives descent, linearity and
compatibility on the lower spaces.

## 4. Checks and scope

I used **git rev-parse**, **git hash-object**, **sed**, **rg**,
**python3 -I -B -W error** and **python3.13 -I -B -W error**.
The [action](check_overlap_supercharge_action_dec25.py)
and [algebra](check_overlap_supercharge_algebra_dec25.py)
checks passed. I checked the powers and induction for
383 input and operation choices through top 100.
In 3,360 exact tests of radial polynomial jets through
derivative order four, omitting the product terms failed
2,612 times. In 128 scalar models with four or eight shell
components, all 1,024 exterior moment tests passed after
recombination. Dropping the restored lower term failed
in every model. These are finite calculations.

This decision is conditional on the stated analytic inputs.
It concerns classes in separated local polynomial pairings.
It supplies no bound on representatives along null directions,
coincident Ward identity, convergence of unbounded charge
approximants or spectral gap. No grade.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
