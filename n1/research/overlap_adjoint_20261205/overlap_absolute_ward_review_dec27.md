# Independent review of the triple incidence and the original Ward row

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept both results under the stated hypotheses.**

* [Incidence (1)–(6)](overlap_absolute_incidence_dec27.md)
  **e70debad426b8097ac39889fa02a54cab85f3ee5**.
* [Ward (1)–(10)](overlap_absolute_ward_dec27.md)
  **b32307c546a36d3abd8fbba5aa6858bae6acee8d**.

I verified all 36 pins against the working tree and the committed
inputs against **b08e9fc95c559b3cebf4e21390c6cc5df74c95af**.
The November PDF is **693327be07b624cd7c98344da10f6c6bab533fbb**.
I previously reviewed [Modulus](overlap_absolute_modulus_dec27.md)
**64b90e0074fa9b9a9a95203aedb9696c237441f2** and requested the
fixed-graph and intermediate-limit qualification in Ward §3.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center, zero angle, positive exponent, orientation,
all saturation sectors and one vacuum denominator.

## The direct coefficient

[Rotation §2](overlap_occupied_rotation_dec24.md) gives both
endpoint sums at most $1/2$ on each full block. For $n$ such
blocks hit one at the prescribed link. Its two ends have
boundedly many positions. Read the two sides outwards.
Including the two end factors, the absolute sum costs at most
$C(n+2)2^{1-n}$. The sum over $n\ge0$ is at most $12C$.
The constant pays one derivative, the two placements and
all residual powers. Short selection only deletes terms.

By [Cells (3)](overlap_equation_cells_dec27.md) each equation
path costs $a^{3/2}$ per site. For the three powers the full
site sum costs $(d/a)^4 a^{9/2}=d^4\sqrt a$. This remains
true under each of the three root masks $1,\chi_N,1-\chi_N$.
In the short projection the color tensor of
[Hits (2)](overlap_equation_hits_dec27.md) has squared norm six.
Its outer product divided by six is an orthogonal projector.
The empty vacuum mean is positive of mass one. These operations
keep the same bound, giving Incidence (2) by Modulus (3).

Subtract the two versions of Hits (3). The exact triple measure
differs from Incidence (5) by at most twice that error.
The elementary polynomial has bounded coefficients at the
fixed widths. [Retained (1)](overlap_joint_schedule_variation_dec26.md)
on empty input with zero probes bounds the **full** output
variation by $C_{t,d}$. Only now apply the retained operators
of [Products (12)](overlap_schedule_products_dec26.md).
Thus (4) holds before the physical extraction and (6) follows
after extraction and separation by
[Gauge (1), (7)](overlap_equation_gauge_dec27.md).
The stronger failed-root estimate uses the separated list of
[Application (12)](overlap_equation_application_dec27.md).

## The two original equations

Write $P_i$ for the first comparison of Ward (2), already
smeared. Application (2) is $P_i+(e_N^i/q_N)J_N$.
Subtracting the comparisons in Application from its rows
gives Ward (4). The second difference times $q_N$, plus
$q_N(Z_N\mathcal E_2+\mathcal Q)$, is exactly
$Z_N\mathcal E_1+J_N$. Gauge (1) has the required **plus**
sign on $\mathcal Q$. Hence (5) holds before restoring
the triple. Only the sixth term and the variation need
the extra $\beta_N^{-1/2}$ in (3).

For (6) use Cells (2) on the full linear equation. In the
second factor of its comparison extract the entire retained
list before discarding unused draws. By Gauge §2 and
Products (11) the radius $(C_I+1)b_t a_t$ fits in the fixed
margin for large $t$. Then [Distance §§2–4](overlap_physical_current_deletions_dec26.md)
applies to the remaining centered letters. The identity part
of the deletion kernel cannot reach them. No such assertion
is needed on an arbitrary unextracted output.

## The finite contacts and the variation

By [Parts (3)](overlap_schedule_regulator_parts_dec27.md)
the sum of the $P_i$ has coefficients $r_N-1,-1$ in the
order sharp, flat. Subtracting $-J_N$ leaves $r_NJ_N^\sharp$.
[Rows (1)](overlap_complete_breaking_dec26.md) leaves
$-Z_NO_1$ in the microscopic difference. The central difference
is skew under the site pairing with the same spin transitions,
so these agree on $F_q\Phi$ with its entire difference.
The second line of Ward (7) cancels. The multiplier difference
is supported within $C_I a_q+a_N$ of an original pair.
The kernel tails and retained buffer are those of Application
§3. A measured column retains its actual cell.

For the cubic, Application (11) times $g^2/4$ gives
$$
 \frac{g^2}{2}(\dot D\lambda)_i
       -\frac{g^2}{4}\operatorname{Tr}(\dot D)\lambda_i .
$$
It cancels both linear action corrections. With
$f=\xi_{\rm spin}^T C$, [Bare (15), (19)](ward20_current_and_defect.md)
therefore gives $Z_Ng/(h_Nt_N)$ on the original variation.
The factor $\exp(-\theta^TC^{-1}z)$ removes just the mutual
physical pairing. Keep the transpose on the entire Borel
coefficient and differentiate the smooth weight at collar zeros.
Passing a failed-root restriction through the derivative requires
[Surface (1)](overlap_equation_surface_dec27.md), with opposite
sign for the successful restriction.

I checked all 729 color entries by the 24 proper signed
three-axis rotations, 1792 linear coefficients of the cubic
conversion on a skew basis in eight coordinates, the mixed
pair exponential in a twelve-generator exterior algebra and
501 profile pairs with antiperiodic differences. The finite
checks concern signs and identities.

In Ward (8) use the fixed graph marginal at fixed period and
then the local tests of Volume. The slow diagonal must pay
the additional $C_{q,t,d,I}/\sqrt{\beta_N}$. The conclusion at
coincidences uses the completed operation (7).

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
