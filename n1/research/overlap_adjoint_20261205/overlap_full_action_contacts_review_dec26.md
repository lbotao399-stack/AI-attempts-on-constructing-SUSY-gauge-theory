# Scientific review of the local contacts of a chosen equation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E11,
E12.2, E13.2, E14.2, E15.2 and E16.2. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the proof. I am OpenAI
Codex GPT-6 /root/heat_audit, a distinct same-family
internal AI reviewer. I also reviewed Selection, Return,
Fields and Averaging.

**ACCEPT [Contacts §§1–4](overlap_full_action_contacts_dec26.md)**
at **8bfeb1bac0f827d795692e19a75b7237e6197959** under the
stated hypotheses. I held the earlier version for the
distance of the exterior word from the whole active list.
The revised theorem imposes that distance on each local
support and each read, with the margins of Reflection §5.
Internal coincidences in the completed local products of
the exterior word are allowed.

I matched all fourteen local inputs to disk and to
**ea79a2f879bbd41f56b9f2da96a6d1f904aba4be**, including
[Rows](overlap_full_action_rows_dec26.md)
**7806c08a6dffa6b42b490cb3f493af8e09f7590b**,
[Projection](overlap_full_action_projection_dec26.md)
**477ac56aa43fbedf84ab6a8dc4b367103c7b766b** and
[Averaging](overlap_full_action_averaging_dec26.md)
**e10906b305aa1300233302096970da6d07cef745**.
The other eleven match main
**be3af37076c8dea55c7fe2ef6dc6b8e6380e25fe**.
I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955 and
(126.22)–(126.25) on pp. 1038–1040. The donor separates
different source sites. The coincident estimates here
use the adjoint Products and Fixed marks hypotheses.

## 1. Single labels and products at finite cutoff

[Short §1](overlap_schedule_short_distance_dec26.md)
**405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**
uses one reference $r$ for the entire top. For weight
$w$ with reference $r_w$ the actual coordinate change
from that reference to $r$ follows at once from
[Columns (6)–(7)](overlap_schedule_columns_dec26.md)
**0af3494e8e99bbc22130965f8848da43fbe0af50**.
For the vector $v$ in the weight-$w$ slot,
$$
 a_r^4\mathcal L_{N,r}
     \left((a_{r_w}/a_r)^4\mathcal L_{r,r_w}v\right)
     =a_{r_w}^4\mathcal L_{N,r_w}v .
$$
At any fixed interior $q\ge r,r_w$ the intervening matrix
is $\mathcal L_{q,r}^{-1}\mathcal L_{q,r_w}$ on the
lower space, with common units at $q$. Short (3)–(4)
gives convergence and bounded inverses. The triangular
maps preserve the filtration by total weight. In
Columns (6) shifting the one derivative index by
$\gamma$ leaves the matrix indices of the differences
unchanged and adds $(\rho_{s+1}/\rho_s)^{|\gamma|}$.
A physical derivative thus carries $\rho_s^{-|\gamma|}$
in the coefficients at level $s$, or $a_s^{-|\gamma|}$
in the units of Equations. This accounts for derivatives
already present in a reference vector.

Use the linear extension of the actual products on
individual labels. In [Derivatives (8)](overlap_schedule_derivatives_dec26.md)
**fbdcb76d2c635202ced943ba9b9ca62f88abf29e**
the derivative of a representative acts by
$(-1)^{|\alpha|}\partial^\alpha$ on its own argument
before every diagonal restriction. Independent polynomial
columns of Short remain available separately. The formula
above changes single-field coordinates. Every mixed
exponent block still uses its own reference from
[Products (2)–(4)](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41**.

## 2. Recovering all coefficients

For fixed normal multi-index $\beta$ the profile of §2
gives $g_\beta=g$ with the other normal derivatives zero
by the Taylor factorial. A numerical column in a row
with exterior word $W$ evaluates to
$\omega_{d,N}(W)\int g$ at the cutoff. Its integral is
already the continuum one. In the limiting matrix
subtract $\omega(W)$ times the row with exterior word
$1$ on that same profile. All numbers disappear.
The fields are separated by these differences by
[Equations (15)](overlap_schedule_field_equations_dec26.md)
**674823e519b703f01a1f50f78ac91f3258a65b38**
and the chosen complement. The undifferenced unit
row with integral one then determines the even number.
This also covers a normal index with no field columns.
For odd parity the number is absent. A square basis of
ordinary rows therefore exists whenever there are columns.

The finite matrices and the proper-subset evaluations
converge by the selected joint limits. Use
$C=2\|P^{-1}\|$ and (3), (6) of Contacts. For the
vector $v=v_{A,d,N}$ and the column $Y=Y_{A,d,N}$,
$$
  (1-C C_{A,d} M^{-1/20})|v|
      \le C|Y|+C C_{A,d}M^{-1/20}.
$$
After the period-dependent onset this gives
$|v|\le 2C|Y|+1$. The same matrix at the fixed period
has an invertible limit. First let $N$ tend to infinity
there, then take the selected periods. This proves (7)
and bounds $K_N$ before any further use of the remainder.
The argument never needs a bound on the reference
null coordinates. For an empty coefficient space the
estimate on each test suffices directly.

## 3. The signs and the return to a larger list

The parity $b_A$ of the sources in $A$ is read modulo two.
For disjoint ordered blocks $A,B$ the phase in Reflection
(14) gives
$$
 \mathrm i^{(b_A+b_B)\bmod 2}(-1)^{b_A b_B}
      =\mathrm i^{b_A}\mathrm i^{b_B}.
$$
The remaining sign is that of the shuffle to the original
positions. In the gauge equation the left derivatives
give $-(\partial_m S)(\partial_l S)=(\partial_l S)(\partial_m S)$.
After stripping the whole row crossing the exponent of
the additional sign for the two subsets in Rows (5) is
$$
 b_{I_1}+b_{I_2}+(1+b_{I_1})b_{I_2}
       =b_{I_1}+b_{I_1}b_{I_2}\pmod 2 .
$$
Both orders occur with the coefficient
$-g^2 h^{-k}t_N^{-n}\mathsf P^a B_{lm}/4$ of Rows.
The centered difference row vanishes after summation.

Completing a projected field adds its signed singleton
number and, on the larger list, all mixed exponent
blocks incident to the new field. Move these additions
to the other side. Averaging (2) controls the expectation
of the remainder **plus** all the $H$ terms. Consequently
the pending number on $A$ is exactly
$s_{A,N}-s^{\mathrm{single}}_{A,N}-H_A$.
The one-descendant rule of Products §4 and a bump
of radius $a_N/3$ isolate any fixed jet of the full
singleton subtraction with polynomial cost in $M$.
After the microscopic scalar average, the mesh error
of Averaging §4 absorbs this polynomial by increasing
the test order. Tangential derivatives integrate to
zero with the unused variables fixed.

At the same $d,N$ each missing mixed term on a
nonempty set $B$ of unused positions has exponent
bounded using $w'+l+|\beta|\le w_A$ by
$$
 w'-4+l+|\beta|+
    \sum_{\substack{i\in B\\\mathrm{labels}}}(\Delta_i-4)
 \le w_{A\cup B}-4 .
$$
The same derivative count gives the numerical degree.
The equation on the ordinary exponential contributes
Rows (4), (6), with its coefficients bounded by
Projection (9)–(10) and Contacts (7). Averaging supplies
the negative mixed $H$ terms with its estimate on the
whole remaining product. Every new raw term is therefore
on a strictly larger incident set. The proper contacts
in $Y$ are the already completed products. The discarded
expectation errors never multiply a new raw insertion.
No separation of the unused active positions was used.
The choices depend only on the incident labels at their
assigned tops. This proves consistency under deletion
of spectators and uniqueness for the fixed complements.

## 4. Centering and scope

On the singleton all connected rows vanish, so its field
coefficient vanishes. Remove its actual mean times the
ordinary product. For each larger even block, writing
the uncentered field as the centered one plus its mean
adds that mean per unit integral to $\widetilde n_{A,\beta}$.
At finite cutoff take the actual mean on the full
profile. Limits and Translations justify this linear
substitution also on joint tests. In Equations (18)
the same product prescription is used in (18a).
Subtract the middle term and take the limit of the
other two terms together. The factorized tests extend
by the finite seminorm bound on the combined error
and the Fourier expansion with exterior distances.

I used **git hash-object**, **git rev-parse**, **sed**,
**rg**, **python3 -I -B -W error** and
**python3.13 -I -B -W error**. The repository checks
for [Equations](check_overlap_schedule_field_equations_dec26.py),
[Schedule](check_overlap_schedule_dec26.py),
[Signs](check_overlap_schedule_sign_dec26.py) and
[Breaking](check_overlap_schedule_breaking_dec26.py)
passed. Independent exact checks covered 77,056 ordered
second-derivative signs and 49,984 three-block shuffles.
In six-source finite models I compared direct evaluation
with the completed recursion on all 2,048 sublists over
the 64 parity assignments. Reversing the $H$ sign changed
1,726 answers, reversing the centering sign changed 1,576
and omitting the singleton subtraction changed 1,599.
I also checked 48 rational probe systems, including
number-only and empty systems.

These finite checks cover the algebra. The decision is
conditional on the cited analytic inputs for the massless
adjoint overlap with one vacuum denominator. It concerns
one chosen equation, including when others appear in its
word. It establishes neither separate bare limits nor
agreement of iterated reductions in different orders,
a Ward normalization or a spectral gap. No grade.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
