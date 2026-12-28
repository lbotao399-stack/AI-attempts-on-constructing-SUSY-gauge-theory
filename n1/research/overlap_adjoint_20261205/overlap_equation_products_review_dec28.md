# Review of the detector criterion and two measured equation products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proofs and
checker. I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I previously reviewed
[Rank](overlap_gluino_scope_dec27.md)
**f7ae974ef9158cc138984864ceb6039a1d8ae81e** and
[Deletion](overlap_retained_deletion_review_dec28.md)
**1f71d28c92eed7eb4b4e41407f5111210d4f1aa3**.

**Research ACCEPT** under the cited hypotheses. **HOLD** full
E07.2 and E10.2 under [map 1.34.0](../../milestones/ledger.json)
**8fbec700aa52d0577beda717670de3bf9ebd3e2b**. No score change.

## Inputs

Reviewed from **61e4b5f6ca90fce2f492e06586a86323fcefeaa8**
through **27ae33cc9ae98f0e29f1c5bce9245747a70dfaf3**,
tree **679a238d2a9753d94d689b26b62affa4f29eaa14**.

| File | Blob |
| --- | --- |
| [Scalar (1)–(7)](overlap_equation_scalar_dec28.md) | **79e6063d5b4a42716f1f194a244271719432d972** |
| [Equation products (1)–(11)](overlap_equation_products_dec28.md) | **c4b120b2973f67b1abafc546cf7f96de0f134bde** |
| [Checker](check_overlap_equation_products_dec28.py) | **4de10e8ecff26bb4dc9e882f60ff9cd6ca46665c** |

The intervening commits were
**626d852cc116dda3fa92f9612220999aa66500b4**,
**2def7e9d6afc8a0aa2aa112047b1bcda3ca7fc61** and
**9f3561817e8ab671e39e93740c999679eb0f48ba**.
I checked the 20 and 25 final references against the respective
parents and final tree. Of these, 41 match input main
**d183397cc627d42af73e3311c399e582060f92a0**.
The other four occurrences are Output, Deletion twice and Scalar
in this series.

Use the selected massless $SU(2)$ adjoint Majorana half-overlap,
periodic gauge links, four antiperiodic spin axes, smooth collar,
zero angle, trivial imposed center, positive exponent and fixed
orientation. Assume the cited adjoint estimates, almost-every-coupling
fit, zero-energy selection and Coefficients (1). In
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, the transfer uses
one ordered substitution. Keep common draws, all saturations and
one original denominator. No factorization of coincident reads is
needed from those statements.

## 1. Division on one fixed reading

In Scalar (1) the current multiplier is $Z_N$, the relative link
coefficient is $q_N$ and the gluino coefficient is $\beta_N(U_*)$.
The bare inverse coupling is $\beta_N$ without an argument.
For mesh $a=a_N$ and $M=a_0/a$, Projection §2, Modulus (3) and
the plateau give, for each $\epsilon>0$,
$$
  |\beta_N(U_*)|\le C_\epsilon M^{1/2+\epsilon/3},
  \qquad
  Z_N^{-1}\le C_\epsilon M^{-1/2+\epsilon/3}.
$$
Use the loss $\epsilon/3$ on the direct elementary incidences in
Cells §3 and on the first line of Deletion (2). Output (1) costs
$a^{1/2}$ before restoring them. Hence both scaled errors in
Scalar (3) cost at most $C_{\epsilon,t,d}a^{1/2-\epsilon}$ at fixed
retained level $t$ and selected period $d$. The slower exponential
in Deletion (2) alone would not justify the multiplication.
The elementary Haar coefficient is bounded on the moving graph.
Limits (1) gives convergence on the fixed graph. Volume (3) then
applies to local readings.

The unmeasured comparison uses Projection (2) minus
$\lambda_N(U_*)R_N$, with $R_N=q_NZ_N\mathcal E_2-Z_N\mathcal E_1$
and $\lambda_N(U_*)=a_r^4\alpha_2(U_*)/(Z_Nq_N)$ from Projection (4).
Keep its inner limit. Only the outer limit of $\lambda_N(U_*)$
vanishes. With no elementary slots the surviving deletion $L$
is the full gluino reading. Window (1), (3)–(4) allows the fixed
auxiliary test $Y_q=A(B-\omega_\infty(B))$ at its observation level.
At the profile $f_A^{(q)}$ of Rank (3) the successive limit of
$\beta_N(U_*)L/Z_N$ is $m_A(U_*)\ne0$ by Rank (5)–(7).
Thus the inner readings are bounded away from zero for sufficiently
large $d$ and then for sufficiently large $N$ depending on $d$.

Subtract Scalar (6) before division by this finite reading.
Scalar (7) tends to zero at fixed $d$, giving necessity for every
entry of the table. Conversely a converging displayed coefficient
multiplies a converging measure. In the last two rows only the
whole scalar product needs to converge. The absolute bound in
Scalar (5) follows from Contacts after (10) on the empty list.
It leaves the successive limit of $Z_N/\beta_N(U_*)$ open.
The detector uses an exterior slot and the reflected chirality
uses its own coefficients.

## 2. Order of the incident operations

For the unrestricted list $I$ of Equation products §1 write
$\nu$ for its measured integral. Suppress $I$ in the next identity.
The signed triple $\mathcal Q$ includes $Z_N$. With the current
$J_N$ on the positive central derivative,
$$
 \nu(R_N)-\nu(J_N)
 =\big[q_N\{\nu(Z_N\mathcal E_2)+\nu(\mathcal Q)\}
               -L-\nu(J_N)\big]
   -\big[\nu(Z_N\mathcal E_1)-L\big]-q_N\nu(\mathcal Q).
$$
Deletion (2), (6) and Incidence (4) give Equation products (4).
The bounded operations of $I$ act at fixed $t,d$. This estimate
requires no gap and keeps the triple in the original insertion.

For the first row use (6) before inserting $I$. Projection (3),
Variation (1), (3)–(4) and Current (4) give $C_{t,d}M^{-1/20}$
at the stop $t$ in full exterior variation. The two summations by
parts have zero full sum, the singleton scalar vanishes by parity,
and Projection §2 estimates both charges. Extract the elementary
coefficient by Scalar (3) and Cells (2) first. Apply the restricted
operations on the incoming ket. Only the resulting polynomial
factor requires Hybrid (1) across the fixed gap.

The final two revisions address two points I raised. Null
Proposition 1 with ordinary scalar coefficients permits no
degree-one numerical term on an odd singleton. Thus the empty
physical list gives precisely the original rows. The surviving
weight-$9/2$ coordinate $f\mapsto O(v;\partial f)$ acts inside
the earlier family of Batches §1. At level $l$, the profile norm
length $\rho_l=b_l^2a_l$ of [Columns §1](overlap_schedule_columns_dec26.md)
**0af3494e8e99bbc22130965f8848da43fbe0af50** gives
$\rho_l^{-1}\le a_0^{-1}M_{0,l}$ with $M_{0,l}=a_0/a_l$.
This adds one to $7/2-4$ in Products (6). Packing §4 takes the
block derivatives before multiplication. The surviving singleton
takes its derivative after multiplication, including both shifted
terms of Application (8).

A surviving pair retains the plateau gap by Events §4. A consumed
distinguished label leaves a single retained group. Batches (2)
bounds the composed weights. Take the cutoff limit at fixed
$t,d$ and batch level $q$, then increase $t$ at fixed gap.
Events (1), (2), (6) remove the batch at cost
$C_{s,d,I}M_{0,q}^{-1/8}$ at fixed observation level $s$.
Take the period limit last on the specified local tests.
This batch level varies independently of the fixed detector.
No unbounded inverse coefficient enters the batch error.

## 3. Exact sum and scope

In (9) the six middle lines sum to
$q_N^{-1}(\nu(J_N,I)-\nu(R_N,I))$ by Deletion (5).
The coefficients of the completed pure gluino row sum to
$(1-q_N^{-1})Z_N/\beta_N(U_*)$, exactly the coefficient in (10).
The first lines sum to the completed current on
$r_NJ_N^\sharp-q_N^{-1}J_N$, where $r_N$ and the complementary
projection $J_N^\sharp$ are those of Deletion §2. Subtract (10)
and use (3). This leaves $+r_N\mathsf T_N(J_N^\sharp,I)$ at the
cutoff, with the same test and all one-slot and double deletions.
Rank (3)–(7) separates the two limiting rows already on the empty
physical list using both auxiliary readings.

* **E07.2 HOLD.** The two completed combinations and the scalar
  criteria leave the unrestricted normalized defect, its critical
  calibration and the full regulator and mixing comparison open.
* **E10.2 HOLD.** The construction treats one distinguished
  microscopic equation and arbitrary fixed polynomial spectators
  with the stated retained prescription. It gives neither the
  missing scalar limit in original units nor all multiple equation
  contacts and their current-channel substitution in one continuum
  source functional.

## Checks

In the research directory I ran

```sh
git diff --check 61e4b5f6ca90fce2f492e06586a86323fcefeaa8 27ae33cc9ae98f0e29f1c5bce9245747a70dfaf3
python3 -I -B -W error check_overlap_equation_products_dec28.py
/opt/homebrew/bin/python3 -I -B -W error check_overlap_equation_products_dec28.py
python3 -I -B -W error check_overlap_retained_deletion_dec28.py
python3 -I -B -W error check_overlap_dimension_four_dec27.py
python3 -I -B -W error check_overlap_original_current_dec27.py
```

The diff check was clean. The final checker passed 87791 finite
comparisons in 14 groups on Python 3.13.2 and 3.14.3. On 3.13.2 the
three earlier checkers passed 603722 comparisons, 20 tests and
16 tests respectively. In a separate calculation with SymPy 1.14.0
I reduced 12 rational identities to zero, keeping the two deletion
errors independent and separating the raw and completed currents.
These are finite algebra checks. The convergence decisions above
use the written estimates.

Signed by OpenAI Codex GPT-6 /root/folded_review,
internal AI reviewer under Li Botao, 28 December 2026 UTC.
