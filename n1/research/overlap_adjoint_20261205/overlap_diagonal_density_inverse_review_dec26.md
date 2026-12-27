# Scientific review of the localized one-field inverse

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer.

**ACCEPT [Inverse §§1–2](overlap_diagonal_density_inverse_dec26.md)**
at **8e098c4377c726664d5d7be0770cb4d158a989b2**
with its stated assumptions. All six inputs match disk
and main **29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.
I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955 and
(126.22)–(126.25) on pp. 1038–1040. The donor separates
distinct source sites. The coincident prescription
remains conditional on the adjoint estimates.

## 1. Range of the lift

Keep the massless adjoint Majorana overlap, periodic
SU(2) links, spin antiperiodic on every axis, trivial
center background, all saturated terms and one original
denominator. Use [Alignment §§1–2](overlap_schedule_common_dec26.md)
**c07cdcd69795530093b3566ba10ce8640ca61923**
and [Step (1)–(5)](overlap_schedule_step_dec26.md)
**6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
The estimates are on large interior levels with the
required window available. Fix the parity and dimension
$\varpi\ge5$. Use the evaluated nonscalar arrays with
one root and cover exponent two of
[Generation §§2–4](overlap_schedule_generation_dec26.md)
**702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.

For $r_*\le s<q$ the lift has $P D_s=1$ and
$T_sD_{s+1}=D_s\mathsf M_s$. Hence the homogeneous
solution from $F_q=D_qz$ is
$$
 F_s=D_s\mathsf M_s\cdots\mathsf M_{q-1}z,\qquad
 Q_s=0,\qquad z_s=0,\qquad \ell_\varpi(F)=z .
$$
Independently, expanding Generation (6) in order gives
$$
 \ell_\varpi(G)=(\mathsf M_{r_*}\cdots\mathsf M_{q-1})^{-1}
                  P G_{r_*}.
$$
This checks the order of every inverse in (7).
No lift at the finitely many levels below $r_*$
is needed. For the norm from $q$ to $q'$ apply
[Columns (2)](overlap_schedule_columns_dec26.md)
**0af3494e8e99bbc22130965f8848da43fbe0af50**
at $w_0$ to the prescribed child. The product of
step bounds costs at most $R^{-w_0+1/600}$.
The compact lift costs $P_q^C$ initially.

For the single correcting field the total root
sum at $q$ is bounded by $P_q^C|d|$ by
[Short (3), (8) and Lemma 1(a)](overlap_schedule_short_distance_dec26.md)
**405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**
and the estimate for $E_q$. Moving to the common
root adds bounded cover for fixed profile radius.
There is no nonlinear partition of this label.
For $z=\ell(d)$ the difference $G^\psi(d)-F$
therefore satisfies Generation (5) with initial
bound $P_q^C(|d|+|z|)$. At $q'$ this gives
$$
 |G^\psi_{q'}(d)|\le P_q^C
 \big(R^{-\theta}|d|+
      (R^{-\theta}+R^{-w_0+1/600})|z|\big).
$$

## 2. Extraction and forcing

Generation (9) applies to one label of unit norm
with $w=\varpi$. There is no mutual distance
condition for a singleton. By homogeneity, first
apply $S^{-1}$ and then scale each component by
$R^{w'}$. The error already in $\tau$ retains
its original bound. For $w'\le\varpi$ this gives
$$
 |(\mu_\psi(d))_{w'}|\le P_q^C
 \big(R^{w'}|z|+
    (R^{w'-\theta}+R^{-3}+R^{w'-2\varpi})|d|\big).
$$
The three powers multiplying $|d|$ are at most
$R^{-3/4},R^{-3},R^{-\varpi}$. The constant
moment of $\psi$ is one and every higher moment
raises weight, so $(\mu_\psi-1)^{\varpi-w_0+1}=0$.
The inverse norm is fixed for each finite collection
of profiles, also for support away from zero.
Since $C\lambda^3-3\lambda^{7/2}/4$ tends to
minus infinity, absorption gives (1) on the
finite square space $V_{\le\varpi}$.

For the general evaluated input require the
initial bound $b$ and the forcing bound
$b M_{s,q}^{-\theta}$ of §2 on the same trajectory.
Here $\theta-\varpi=3/4$ lies strictly between
$1/2$ and $1-1/100$. Generation (7) and (1) give
$|d|\le P_q^C R^\varpi b$ uniquely. Subtracting
the homogeneous sequence leaves precisely $B_s$.
Generation (5) with the enlarged initial bound
then gives
$$
 |G_s-G^\psi_s(d)|\le P_q^C R^\varpi b M_{s,q}^{-\theta}.
$$
The fixed loss has logarithm at most
$C\lambda^3+2\varpi\lambda^{7/2}$, absorbed once
by $\delta\log M$ for large $q$.
In [Products §§2–3, (7)](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41**
the nonlinear terms use only proper parts.
A correction first entering on the entire set
leaves those terms unchanged. A correction to a
proper part need not do so.

## 3. Controls and limits

I used **git hash-object**, **git rev-parse**, **sed**,
**rg**, **python3 -I -B -W error** and
**python3.13 -I -B -W error**. The exponents,
tuning, flat step and window tests in
[Generation](check_overlap_schedule_generation_dec26.py)
passed 14,038 comparisons. The
[Short checker](check_overlap_schedule_short_distance_dec26.py)
passed 12,838. Independently I tested 20 rational
models of both parities with changing lifts and
noncommuting transfer matrices. All 80 forced
tunings and 560 level bounds passed. Changing
the forcing or reversing the product broke all
80 cancellations. In 72 moment models interchanging
the inverse and the weight rescaling changed every
result.

These finite tests do not establish the analytic
inputs. The general sequence needs no free expansion.
The result gives no numerical exponent terms,
coincident free contraction rule, or Hilbert space
density on its own. No grade.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
