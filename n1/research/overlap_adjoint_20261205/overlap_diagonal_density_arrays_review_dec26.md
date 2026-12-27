# Scientific review of the arrays for a shrinking cluster

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I also reviewed Return.

**ACCEPT [Arrays (1)–(5)](overlap_diagonal_density_arrays_dec26.md)**
at **4dace7fba8eb17b58343330b2ca7e011e584a432**
conditional on the cited inputs. The only change from
**c69f1ff7a7151a906060134d8cdd48889d1e523c** corrects the
citation of [Inverse (1)–(3)](overlap_diagonal_density_inverse_dec26.md)
**8e098c4377c726664d5d7be0770cb4d158a989b2**.
All nine inputs match disk and
**58adc0ea2c47ee2c980608dce16a6e63b7d717ca**.
The eight besides Inverse match main
**29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.

I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955
and (126.22) on p. 1038. Transfer takes the
ordered product with shared variables. The donor
bound separates source sites. Use the adjoint
estimates for coincidences. Keep the massless
adjoint Majorana overlap, periodic SU(2) links,
spin antiperiodic on all four axes, trivial center
background, every saturation and one original vacuum.

## 1. The actual columns

Let $M=M_{0,q}$ be the scale ratio at the interior
level $q$. In [Columns (6)](overlap_schedule_columns_dec26.md)
**0af3494e8e99bbc22130965f8848da43fbe0af50** an
input $(w,\gamma)$ of field dimension $w$ and
profile order $|\gamma|$ contributes to $(w',\alpha)$
only for $\gamma\le\alpha$ and
$$
 w'+|\alpha|=w'+|\alpha-\gamma|+|\gamma|
                  \le w+|\gamma|=h .
$$
The change within one total dimension is triangular
by profile order with invertible diagonal field blocks
by Columns (5). Thus both directions preserve the
filtration. For a fixed profile derivative, translating
a column at its own reference to the common reference
is the same change on its field with that derivative
outside it, including the ratio of test units in (6).
Ordering the columns by total dimension and then
by derivative order again gives invertible diagonal
blocks. These finitely many reference changes are
bounded in both directions uniformly above the
fixed thresholds.

By [Short (3)–(4), (8)](overlap_schedule_short_distance_dec26.md)
**405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**
the correcting field uses $E_qd_J$ in $a_q$ units.
Use [Return (1)](overlap_full_action_return_dec26.md)
**b6feb990635d49475411435d7399f062e56ea721**
on each output before the reference changes.
For a later coordinate of total dimension $h$
all contributing dimensions are at least $h$.
Hence the coefficient bound with power $4-h+\xi$
persists for every $\xi>0$. The profile contributes
$M^{|\gamma|}$ up to fixed factors. The exponents
for the correction and for an original top $\Delta_i$
are respectively
$$
 4-h+\xi+|\gamma|=4-w+\xi,\qquad
 4-\Delta_i+|\gamma|\le4-w .
$$
The remaining scaled test cost is bounded by Short,
proof of Lemma 1(a). Only that profile estimate
is used for coincident original labels.

## 2. Contacts and placement

In [Products (3)–(8)](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41**
a starting mixed subtraction involving a correcting
occurrence has a diagonal test on disjoint supports.
It vanishes, also for the Taylor scalar. The original
subtractions remain, even if the original profiles
are identical. This argument applies to the starting
terms. At later levels all connected contributions
with correcting fields must be included.

Use a separate source for each correcting occurrence,
keeping its placement as one occurrence before
substituting the ordered source monomial in (2).
This agrees with the incident-parent prescription of
[Fixed marks §3](overlap_order_marks_dec26.md)
**8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
The substitution preserves parity. Every source
image squares to zero. Intersecting blocks vanish.
A partition into disjoint blocks survives once
in the exponential, since its combined entries
are even. The physical sign conversion of Products
§2 is applied once after collecting the coefficient.
The full original term acquires the factor
$$
 M^{\sum_{\substack{i\in\mathbf n\\\mathrm{labels}}}(4-\Delta_i)}
                 =M^{4-w_{\mathbf n}} .
$$
Every proper-set counterterm has the corresponding
factor on its own labels. No fit or vacuum is
differentiated. The margins for separated exterior
reads remain those of [Reflection §§4–5](overlap_schedule_reflection_dec26.md)
**beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
No exterior test determines a subtraction.

For any such expansion use Products (6) with the
actual field dimensions, regardless of the top
chosen for tuning a subset. Arrays (4) cancels the
scale powers also when their sum is negative.
There are at most $|I|$ occurrences, so the displayed
choice of $B$ covers the remaining power of
$M_{q,s}$ for $s\ge q$. No inequality between the
top of a proper subset and $w_{\mathbf n}$ is needed.

At $q$ the read of a contributing descendant
survives restriction to any participating diagonal.
For cover $m$ the former root count is bounded by
$C b_q^4(1+m)^4$. A further cell count costs
$C(1+m)^4$ by [Limits §3](overlap_schedule_limits_dec26.md)
**6cb1cb6755310124994ad9b99596bf95b2c66336**.
Use that proof's extra output unit. For an integer
power $k\ge1$, the maximum of $(1+m)^ke^{-m}$
on $m\ge0$ is $k^ke^{1-k}$. This pays both counts
and the polynomial cost of the frame move. The
order-dependent constants and powers of $b_q$
obey [Step (3)–(4)](overlap_schedule_step_dec26.md)
**6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
Adjoining the common root from the nearby read
adds only bounded cover. Two units remain.

## 3. The lower recursion

Products (4) returns the lift of $v_s-z_s$,
canceling the projected term when added to $A_s$.
This gives (5) of Products on both sides of each
reference. Reassign only after evaluating the
profiles at $q$. In [Generation (4)–(7)](overlap_schedule_generation_dec26.md)
**702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**
all lower inputs now have one parent. The
linear map acts once with no child count.

If a partition has $m\ge2$ parts of which $t$ are
odd, the exact excess in Arrays (5) is
$$
 (m-1)(b+3/4)+\lfloor t/2\rfloor\ \ge\ b+3/4 .
$$
Thus the weaker bound in (5) suffices. Products
(7) gives the product of the bounds at $s+1$.
The single step to $s$ costs $L_{s+1}^{\theta_I}$
and a fixed power of $P_q$, absorbed in a further
$M^\xi$ by Short (1)–(2) and Step (3)–(4).
Only proper subsets enter this forcing. Adding
the negative field on $I$ leaves it unchanged
because any extra source inside $I$ would repeat
a label. The single-field difference has the
chosen shape and exactly the one-root placement
of Inverse. The value $\theta_I=\varpi_I+3/4$
lies strictly in the admitted tuning interval.
Apply Inverse (3) with the larger of the initial
and weighted forcing bounds. The solution uses
the same linear equations for every allowed loss.
The fixed finite induction gives (3) of Arrays
for every $\delta>0$.

## 4. Checks and scope

I used **git hash-object**, **git rev-parse**,
**git merge-base**, **sed**, **rg**,
**python3 -I -B -W error** and
**python3.13 -I -B -W error**.
[Schedule](check_overlap_schedule_dec26.py)
**622ade08b9a5405a1f8c9ebf5dc216ad551d5d27**
passed 13 tests, [Generation](check_overlap_schedule_generation_dec26.py)
**474d50924866cfcbecd01d72961a24d4e23261e9**
passed 146,760 comparisons, [Short](check_overlap_schedule_short_distance_dec26.py)
**67cd6f0ad6e8db06c1c4ce2d34070e9a9e87cc7d**
passed 12,838 and [Full action](check_overlap_full_action_dec26.py)
**f5cb0ce1b19e16584200b835afeeafb0175ecb51**
passed 16 tests.

Independent exact checks gave 35,853 filtration
cases, 37,448 scale-power cases and 28,560 forcing
exponents. Of 300,380 ordered source cases through
five labels, omitting the shuffle changed 113,276
and omitting the final conversion changed 187,646.
These checks are finite.

The conclusion covers the evaluated nonscalar
arrays of (2). It gives no scalar bound, reflected
class estimate, density theorem, infrared limit or
spectral gap. No grade. This is internal AI review
without external human refereeing or formal verification.

Signed by OpenAI Codex GPT-6 /root/folded_review AI under Li Botao, 26 December 2026 UTC.
