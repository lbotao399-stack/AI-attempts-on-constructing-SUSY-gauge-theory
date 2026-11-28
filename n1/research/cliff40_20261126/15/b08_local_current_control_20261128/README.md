# Complete current control and an original Ward-conditioning certificate

28 November 2026, Asia/Shanghai. Human operator: Li Botao. Actual AI system:
ChatGPT, GPT-6 Astra Pro, with the separately attributed agents below.
Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149),
task `cliff40-15`, PR
[166](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/166).
Original Wilson–Majorana B08/C14/E07. Exact scientific input:
`201720ebb3bd51c92b7aa53740ef96082a27a7e5`.

**The accepted Wilson score remains 1008/25 = 40.32. The requested 40.33 is
not established.** This packet proves a volume-independent complete-current
bound at fixed positive coupling and every nonnegative mass, including zero;
an explicit logarithmic bound along the prescribed running coupling; and a
four-time certificate for the original physical Ward determinant. The signed
negative interval and every extra raw-source degree remain explicit. The
actual positive signal margins needed for the original tuning domain remain
unproved. No criterion, route state, weight or assessment is changed.

## 1. Eleven-link inverse moments with a sharper original density

The [local-moment theorem](local_moments/eleven_link_absolute_minor_moments.md)
uses degree four of every original coordinate Pfaffian minor in each
fundamental link quaternion. The conditional density of its absolute-minor
law, relative to normalized Haar measure on that link, is at most

\[
\frac{e\pi^2 1995^3}{4096}
\left(1+\frac{48\sqrt3}{g^2}\right)^3.
\]

The exact Legendre-kernel sum is
\(1+5/2+27/8+65/16+595/128=1995/128\). This replaces the older, much
larger degree estimate without assuming that a Pfaffian minor has a sign.
Only this auxiliary absolute-minor law is used for moment estimates; the
physical partition is restored with its original sign in the current theorem.

An auxiliary spatial two-by-two-by-two cube with eleven comparison links
has four independent chord holonomies. Every root has a spanning tree of
height three. If \(\lambda_{\min}\) is its smallest full color eigenvalue,
the exact Haar estimates are

\[
\Pr(\lambda_{\min}\le\epsilon)
\le\min\{1,(5184\epsilon)^3\},
\qquad
\mathbb E\lambda_{\min}^{-j}
\le\frac3{3-j}5184^j\quad(0<j<3).
\]

The physical action still includes every link, including the link omitted
only from this auxiliary comparison form. For complete currents at any
fixed number \(q\) of locations, the first two required moments obey

\[
\mathbb E_{|p|}
\left(144\sum_{i=1}^{q}\lambda_{\min,i}^{-1}\right)^j
\le
\left[
\frac{e\pi^2 1995^3}{4096}
\left(1+\frac{48\sqrt3}{g^2}\right)^3
\right]^{11}
\frac3{3-j}(746496q)^j,
\quad j=1,2.
\]

No independence between overlapping local graphs is assumed. This supplies
both moments with a density cost involving eleven links, independent of
the total volume and of the number of current outputs.

## 2. Complete physical clover-current sources

The [complete-current theorem](physical_current/volume_uniform_current_sources.md)
retains all four spinor outputs of every original local clover current,
every source coefficient and every full-field mode. Its scalar Green bound is

\[
|\psi(x)|^2\le 2N^{-4}\|\psi\|^2
                  +16\langle\psi,K\psi\rangle.
\]

Combined with the full clover geometry, this removes the earlier power
of the period from the current Gram bound. In the proof's unchanged source
norm, with \(t\ge0\), \(N\ge3\), \(m\ge0\) and \(q\ge1\),

\[
\begin{aligned}
\frac{\int e^{-\beta S/4}\|P_m(U)\|_t}{Z_N}
\le{}&(1+11520qt)^{2q-2}\\
&\times\left[1+
\left\{\frac{e\pi^2 1995^3}{4096}
\left(1+\frac{48\sqrt3}{g^2}\right)^3\right\}^{11}
\left\{3(746496q)t+3(746496q)^2t^2\right\}\right].
\end{aligned}
\]

Thus fixed coupling gives an actual volume-independent bound. On the
original family \(g_N^2=K_0/\log N\), its density loss is exactly

\[
\left(\frac{e\pi^2 1995^3}{4096}\right)^{11}
\left(1+\frac{48\sqrt3\log N}{K_0}\right)^{33}.
\]

The signed-normalized theorem also treats
\(-g_N^2/292559545958400\le m\le0\), subject to the displayed finite
admission conditions. Its complete good contribution has the same logarithmic
loss and its complete bad contribution has the original explicit exponential
bound. Every source degree of that bad contribution is retained; the empty
coefficient gives exactly the original sign factor. The previously required
volume-exponential reflected-mass cost is avoided on this stated interval.

The theorem's final mixed-source formulas retain all additional raw output
tags, including their higher moment order and their actual row budgets.
The two-moment and exponent-33 statement is not asserted for an arbitrary
growing raw-source family. Physical current factors \(a^{-7/2}/g\) contribute
their full Gram factor \(a^{-7}g^{-2}\); no uniform bound for the complete
renormalized physical output is inferred by dropping it. The proved negative
interval is not known to contain the actual interacting tuned masses.

## 3. Four original times give a Ward-conditioning certificate

The [four-time theorem](normalization/four_time_conditioning.md) works on
the entire original transfer-positive cap
\(\beta>0\), \(|m|\le1/2592\), at the original period and normalization.
For \(12\mid N\), \(N\ge36\), its explicit inequality is

\[
\begin{aligned}
&(c_1\partial_0^c c_1-c_2\partial_0^c c_2)(N/3)\\
&\quad\ge\frac{192}{N}
\frac{\left[\tfrac12c_2(N/2)\{c_2(N/3)+c_2(N/2)\}
                  -c_2(5N/12)^2\right]^2}
{c_2(N/2)\{c_2(N/6)+4c_2(N/3)+3c_2(N/2)\}}.
\end{aligned}
\]

Every denominator is strictly positive by the inherited physical faithfulness
theorem. The square bracket is nonnegative and is strictly positive exactly
when the complete marked current occupies at least two distinct absolute
transfer-energy differences. Equation (8a) gives a separate exact inequality
for every original period \(N\ge36\) divisible by three, including odd periods and
powers of three, using only original integer-time readouts.

The unchanged Ward vector identity then turns a sufficiently small original
numerator, together with a proved positive shape margin and electric-response
margin, into an absolute determinant margin. It uses no determinant-selected
domain. This is a concrete noncircular certificate, but the required actual
positive margins and sufficient complete responses on the independent tuning
domain have not been established. The theorem keeps the failed direct
strictness route and explains why a kernel identity before imposing the
physical Gauss constraint cannot be inferred from equality of the physical
operators.

A separately [reviewed](scope/conditioning_attempt_analytic_review.md)
[independence corollary](physical_current/conditioning_attempt.md) proves
that the complete electric and magnetic marked-current columns are linearly
independent on the actual physical Hilbert space. Their complete thermal Gram
is therefore strictly positive at each admitted finite parameter. This still
allows an electric column to be orthogonal to the sum of the electric and
magnetic columns, as the exact positive matrix
\(\left(\begin{smallmatrix}1&-1\\-1&2\end{smallmatrix}\right)\), of
determinant one, demonstrates. The note also explains why this independence
does not prove the spectral spread needed above. It contributes an analytic
result and a precise limitation, with zero additional primary finite checks.

## 4. Verification and distinct internal AI review

| Component | Author | Distinct analytic reviewer | Primary grouped checks |
|---|---|---|---:|
| Eleven-link absolute-minor moments | `/root` | `/root/scope_review` | 16 |
| Complete current and mixed sources | `/root/physical_current` | `/root/scope_review` | 17 |
| Four-time conditioning | `/root/normalization` | `/root` | 48 |
| Total | | | **81** |

The [source-bounds review](scope/source_bounds_analytic_review.md), its
[frozen receipt](scope/source_bounds_review_snapshot.json), the
[four-time review](normalization/four_time_analytic_review.md) and its
[frozen receipt](normalization/four_time_review_snapshot.json) record the
accepted proof scope and exact successful replays. The first local-moment
replay encountered a tuple/list certificate comparison failure. Canonical
JSON comparison repaired it without changing any mathematical check, and the
final distinct replay passed. All 81 checks pass at their recorded hashes.

From the repository root, reproduce the three finite certificates with:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_local_current_control_20261128/local_moments/verify_eleven_link_moments.py --check
python3 -I -B n1/research/cliff40_20261126/15/b08_local_current_control_20261128/physical_current/verify_volume_uniform_current_sources.py --check
python3 -I -B n1/research/cliff40_20261126/15/b08_local_current_control_20261128/normalization/verify_four_time_conditioning.py --check
```

These programs use exact rational and symbolic arithmetic, including SymPy.
Coverage counts of full source subsets, matrix coordinates, graph embeddings
and reviewer replays are not extra primary checks. The analytic proofs, not
the finite fixtures, establish the all-period statements. The
[verification manifest](verification_manifest.json) pins the files and
attributes the checks; the [evidence manifest](evidence_manifest.json)
lists the append-only ledger references. This is internal AI review, not
external human refereeing or formal verification. Publication preservation
is separately reviewed by `/root/normalization`, with its own mathematical
authorship disclosed and excluded from that independent review scope.

## 5. The unchanged scoring gate and next calculation

The [exact gate audit](scope/gate_and_positivity_audit.md) corrects an earlier
overstatement: B08.2.2.2 requires original physical conditioning and sufficient
complete response estimates on the actual search domains. Root existence,
the physical residual limit and the compatible trajectory are later B08.3–B08.5
conclusions, not additional premises for this conditioning leaf.

The next mathematical calculation is a quantitative positive shape and
electric-response estimate for the actual full Wilson law on an independently
specified numerator-search domain, with adequate cutoff dependence and
complete coefficient control there. Positive auxiliary contacts or Gram
matrices do not establish that mixed physical determinant. The existing full
thermal counterexample to such an inference remains part of the evidence.

No new atomic gate is complete. The smallest incomplete existing leaf weighs
\(2/25\); its completion would give

\[
\frac{1008}{25}+\frac2{25}=\frac{202}{5}=40.40.
\]

There is no existing one-hundredth leaf giving exactly 40.33. Native scores
remain 25 and 26. The general vacuum-angle family remains unassessed, and all
earlier evidence and accepted credit are preserved.
