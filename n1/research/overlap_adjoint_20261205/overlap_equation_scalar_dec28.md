# One fixed reading for convergence of both microscopic equation rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **d183397cc627d42af73e3311c399e582060f92a0**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Deletion (1)–(6), input 71f465cc77ff583caa1cb985c058e59dc98deb40](overlap_retained_deletion_dec28.md)
  **7ca6b569683ff28e9a5744b371f5eec95c9c5f27**.
* [Output (1)–(2), input b12ea83a882730753f00c0a3991c0cb5663a3173](overlap_equation_output_dec27.md)
  **4c774a49316f83f6f41c1f94b79fc7882073fef5**.
* [Cells (1)–(2), §3](overlap_equation_cells_dec27.md)
  **af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.
* [Projection (2)–(7)](overlap_curvature_projection_dec27.md)
  **dc0b08dd826d19f136e698d31c973742f24b7e44**.
* [Rank (3)–(8)](overlap_gluino_rank_dec27.md)
  **76b427dfbee7982027d47cee8a6b7d04c1da9512**.
* [Window (1)–(4)](overlap_gluino_window_dec27.md)
  **143292b31c0dcf22f2c15ca0c69f3e392a8d90aa**.
* [Current (1)–(4)](overlap_marginal_current_dec27.md)
  **ded8854379930864d38f6ac3f2b21acf75ce1a54**.
* [Incidence (1)–(6)](overlap_variation_incidence_dec27.md)
  **02ede945f88b2757c5fedf9d1f0454448adda994**.
* [Contacts (1)–(3), (5)–(10)](overlap_equation_contacts_dec27.md)
  **6cedeb16068724934f00b64d74d5d7a1912d32c1**.
* [Rough (1)](overlap_channel_rough_dec27.md)
  **b6916fe451b79e9b3055ce184e9b7e9196dbba6a**.
* [Modulus (1)–(3)](overlap_absolute_modulus_dec27.md)
  **64b90e0074fa9b9a9a95203aedb9696c237441f2**.
* [Step (1)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Transport §1](overlap_channel_transport_dec27.md)
  **02fd3ce9e20f27a6548e8d090100dced22ef2bc2**.
* [Coefficients (1)–(2)](overlap_equation_coefficients_dec27.md)
  **0a46259bb8712ea3a6703948eb1bdb45b4abc0fb**.
* [Weights (1)–(3)](overlap_regulator_weights_dec27.md)
  **56cc8e48f68d61a2cff39613d2a56eb4ef582ecc**.
* [Matrix (1)–(2)](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [Hybrid (5)](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Limits (1), §§2–4](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Absolute (1)–(8)](overlap_absolute_ward_dec27.md)
  **b32307c546a36d3abd8fbba5aa6858bae6acee8d**.

## 1. A nonzero limit on the entire retained output

Use the levels, selections and observation class of Deletion.
In particular use the plateau choice of Coefficients (1),
the almost-every-coupling and zero vacuum energy selections,
both charge components and the stipulated spin lifts.
Write $t$ for the fixed retained level and $d$ for the
fixed selected period. Keep the full centered output and
its gauge history $A$, the measured links $W$ and the
finite ordinary, noisy and corrected equation lists at
fixed positive nested widths. Take $N$ to infinity first.
Use total variation with the exterior Hilbert norm on a
fixed graph $W_0$ and then the local tests of Volume as
$d$ increases. Estimates prior to the limits hold on
the moving graph. Use source order throughout, with the
one common field-order conversion of Cells (1).

Fix the interior level $q$, the physical null vector
$U_*$ and the two functionals of Rank (4)–(6), in one
output chirality. Thus $\lambda(U_*)=0$ and $m_A(U_*)\ne0$.
Keep this $q$ fixed also when $t$ varies. The reference
level $r$ and $a_r$ are those of Projection. Use
$$
  Z_N=\frac{k_1}{a_N\Lambda_N},\qquad
  \beta_N(U_*)=a_r^4\left(\alpha_1(U_*)+
                                      \frac{\alpha_2(U_*)}{q_N}\right)
$$
with the two coefficients of Projection (2), current units
of Modulus, and relative link coefficient $q_N$. The
coupling $\beta_N$ without a vector argument is distinct.
Write $a=a_N$, $M=a_0/a$ and $y=x_N$ as in Cells.
Use $L$ for the measure of Deletion (1)–(2) deleting only
an unconsumed retained slot. Give every insertion its
original smooth test $f$.

**Claim.** Both $\nu(\beta_N(U_*)\mathcal E_1)$ and
$\beta_N(U_*)L/Z_N$ have the same limits. At fixed $t,d$
the limit is the elementary measure of Limits (1) tensored
in order with the limit of the following coefficient on $A$,
$$
 \boxed{\displaystyle
   \beta_N(U_*)\,\mathcal I_N(\mathcal E_1(f),1;Y)
       = a_r^4\mathcal I_N\big(
           \alpha_1(U_*)\mathcal E_1(f)+
                         \alpha_2(U_*)\mathcal E_2(f),1;Y\big)
          -\frac{a_r^4\alpha_2(U_*)}{Z_N q_N}
                              \mathcal I_N(R_N(f),1;Y).}           \tag{1}
$$
Here $Y$ tests the history and all exterior coefficients
and $R_N=-Z_N(\mathcal E_1-q_N\mathcal E_2)$ as in Current.
The equality is exact by collecting the two rows. The
unmeasured left side in (1) is $\nu_{\beta_N(U_*)\mathcal E_1,t,N}$
on $Y$, by Incidence (1) and Contacts (2)–(3).
There is no polynomial spectator in (1). At this point
neither product needs a secondary row. Projection §2 and
Current (2) give convergence in the stated norm. The
scalar of the last term has an inner limit by Projection
(4). Keep it at this stage, since only its outer limit
has been set to zero. On local reads the result is
$\omega_\infty(O(U_*;f)Y)$ by Rank (7).

For the elementary rows one needs a rate **before**
this convergence. By Projection §2 and Coefficients (2),
$|\beta_N(U_*)|\le C_\epsilon M^{1/2+\epsilon}$ for
every $\epsilon>0$. By Modulus (3), Step (1) and
$t_N=S_N/\sqrt y$ of Transport with
$S_N=\exp((\log\log y)^2)$,
$$
  Z_N^{-1}\le C\,\frac{\sqrt a}{h_Nt_N\sqrt{\beta_N}}
      \le C_\epsilon M^{-1/2+\epsilon},
  \qquad
  \frac{|\beta_N(U_*)|}{Z_N}\le C_\epsilon M^\epsilon .
                                                                    \tag{2}
$$
Indeed $h_N\ge h_0>0$, $\beta_N\to\infty$ and $y$ grows
linearly in $\log M$. Use smaller losses before the product.
For $\nu(Z_N\mathcal E_1)$ first suppress its direct
elementary incidences. Output (1) gives $C_{t,d}a^{1/2}$
on the difference from the tensor product. Restoring the
two direct incidences costs $C_{\epsilon,t,d}a^{1/2-\epsilon}$
by Cells §3. Replacing the resulting measure by $L$ costs
the same by the **first** line of Deletion (2). Hence
for either choice $D=\nu(Z_N\mathcal E_1)$ or $D=L$,
$$
 \left\|\frac{\beta_N(U_*)}{Z_N}D-
      W_*(\widehat Z\,dH)\otimes
             \nu_{\beta_N(U_*)\mathcal E_1,t,N}\right\|_{\rm TV}
       \le C_{\epsilon,t,d}a^{1/2-\epsilon}.                      \tag{3}
$$
The Haar coefficient $W_*(\widehat Z\,dH)$ of Cells
has bounded variation and converges on $W_0$ by Limits
§§2–4. This proves the claim. Multiplication of the
slower second error in Deletion (2) by the last bound
in (2) here would not prove (3).

In particular take **no** elementary slots and evaluate
at $t=s$ of Window (1), $Y_q=A(B-\omega_\infty(B))$
of Window (3)–(4), and $f_A^{(q)}$ of Rank (3).
Here $A$ inside $Y_q$ is the one-letter measurement.
Let $L(f_A^{(q)};Y_q)$ denote this scalar evaluation.
Then
$$
 \lim_d\lim_N \frac{\beta_N(U_*)}{Z_N}
                    L(f_A^{(q)};Y_q)=m_A(U_*)\ne0 .             \tag{4}
$$
The finite left side before the limits is exactly (1)
on this test. It is bounded away from zero beyond the
successive thresholds. In particular all divisions by
$\beta_N(U_*)$ below are legitimate there. The
unmeasured singleton bound of Contacts after (10),
using Rough (1) on the empty list, gives
$$
     \left|\frac{Z_N}{\beta_N(U_*)}\right|
        \le C_{q,d}\exp(C S_N^{1/2}) .                            \tag{5}
$$
Indeed the test is bounded at this fixed level and there
are no remaining physical slots on which any incident
term could act. Divide the unscaled reading by the
scaled reading of (4).

## 2. Necessary and sufficient scalars in the original units

The following table concerns the unmodified rows on the
whole output, with no extra physical positions. Use $b_i$
in the six-part order of Deletion §2 and the conserved
clover combination $J_N$ on the **positive** central
profile derivative. Its gamma trace projection is
$J_N^\flat$ and $P_i$ is the first current in that section.
The gauge coefficient of part $i$ is $e_N^i$.
Use $J$ for the limiting current in the same units and
$\ell^i$ for Weights (2).

| Original entry | Scalar required | Current contribution in the limit |
| --- | --- | --- |
| $Z_N\mathcal E_1$ | $Z_N/\beta_N(U_*)$ | $0$ |
| $Z_N\mathcal E_2$ | $Z_N/(q_N\beta_N(U_*))$ | $J(\partial f)$ |
| $Z_N b_i$ | $e_N^i Z_N/(q_N\beta_N(U_*))$ | $-\ell^i J^\flat(\partial f)$ |
| $Z_N(\mathcal E_1-\mathcal E_2)$ | $(1-q_N^{-1})Z_N/\beta_N(U_*)$ | $-J(\partial f)$ |

For each entry the limits on **all** these outputs
exist if and only if the indicated scalar has finite
successive limits on this same selection. The answer is
the current contribution, with the elementary factor,
plus the limit of the scalar times the limit in §1.
Both original equation rows thus have just **one** test
for convergence. Either of the last two rows has the
listed current contribution alone on all outputs in the
outer limit if and only if its scalar has the two limits
with outer value zero.

In fact the four measures after subtracting the indicated
scalar times $\beta_N(U_*)L/Z_N$ differ respectively from
$$
  0,\quad q_N^{-1}\nu(J_N),\quad
  \nu(P_i+(e_N^i/q_N)J_N),\quad -q_N^{-1}\nu(J_N)                  \tag{6}
$$
by at most
$$
 C_{t,d}\left(a^{1/4}+e^{-c y^{1/5}\log y}
                      +M^{-1/20}+\beta_N^{-1/2}\right).            \tag{7}
$$
Use Deletion (2), (6), (3) in that order, including
the signed triple in the error. Here $q_N$ is bounded
away from zero. The currents have limits by Matrix
(1)–(2), Hybrid §4 with a single original current,
and Limits (1). For a single current there is no
second polynomial position. One may use Cells (2)
directly to tensor its unmeasured output, which
converges in variation by Limits §4 and the converging
physical reference vector. The difference of the
central and ordinary derivatives tends to zero in
each of the required smooth norms. Coefficients (2)
and Weights (2) give the indicated limits of (6).
This proves sufficiency, without taking the limit of
any unbounded multiplier against an error.

For necessity take the single test of (4) in each row.
Subtract its corresponding (6) and divide by the same
finite reading in (4). The resulting quotient differs
from the indicated scalar by a quantity tending to zero
at every sufficiently large selected period. Both
numerator and denominator have the successive limits
under the stated convergence hypothesis. The inner
denominator stays bounded away from zero for large
$d$ and its outer value is nonzero. This proves
necessity and the asserted criterion for a zero
coefficient. In particular the criterion is for
the full output, including the auxiliary test of (4).
It cannot be inferred from tests that discard the
retained exterior slots.

There is a useful absolute consequence without assuming
any further limit. By (5), (7), (3) and boundedness of
the current terms, for each $\delta>0$ all four measures
have norm at most $C_{\delta,t,d}\exp(C_\delta y^\delta)$.
Moreover if the two original equation rows have limits,
all six parts and the original variation have precisely
the displayed current limits since $e_N^i\to0$ and
$q_N\to1$. The bound (5) by itself does not imply
this deduction. Indeed
$$
 \log\!\left(\frac{S_N^{1/4}}{\beta_N}
                         e^{C S_N^{1/2}}\right)
    =\tfrac14(\log\log y)^2-\log\beta_N+C S_N^{1/2},
$$
and $S_N^{1/2}/\log y\to\infty$.
Use the reflected test and its own coefficients in
the other output chirality. No change of relative
velocity, choice of a new contact scale or limit
uniform in the observation level was used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
