# Additional high pairs and an unfiltered discrepancy

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

Use the hypotheses and full projected scalar words of
[Windows §§1–3](windows.md). Fix $t_0>0$, possibly cutoff
dependent, with $q/t_0\le P_N$. Call a height high here if
$c\ge t_0$ and low otherwise. One can take $t_0=a B_{\rm phys}$
at any fixed positive physical width, or a smaller auxiliary
threshold $q/(1+N)^K$ for a fixed $K$. In the latter case keep
all original physical masks. This split is only for estimating
their finer sum. A rapid quantity $\epsilon_N$ is bounded by
every inverse power of $1+N$ on this interval.

## 1. Arbitrary high spectators in the marked bounds

For any fixed displayed degree, divide the terms according
to which **slots** are high. The absolute variation bounds of
Windows apply with the displayed slot counts there referring
to **just the low slots**, provided the selection test there
is met by their own heights. All other slots can have arbitrary
independent high masks. A polynomial factor is absorbed into
$P_N$. This includes every high-low combination within an
original low physical window when the finer threshold is used.

Indeed zero is low and the entire compulsory top must be in
the low word. Each high block is a mixed determinant and
no positive pairing crosses the division. On a draw the
full coefficient therefore factors up to the shuffle sign
as the low word, **including** $p_*$, times just the high
determinants. If the required counts fail the term vanishes.
The sum of absolute high determinants is polynomial. To see
this, expand in pairings on this part only and for one pair use
$$
   \sum_{c\ge t_0}|r E_c K C^{-1} w^T|
      \le t_0^{-1}\sum_c\|r E_c\|\|w E_c\|
      \le t_0^{-1}\|r\|\|w\|\le P_N .                             \tag{1}
$$
Here $C$ is the charge matrix. Distinct possible height assignments
of the pair are counted once. Dropping restrictions between
different pairs increases the nonnegative upper bound. The number
of pairings is fixed by the displayed degree. The low masks are
still on complete words. Apply Windows to their variation on
the same measure. This proof never divides by $p_*$.

## 2. Cases requiring no selection test

For completeness the ordinary replacement error has rapid variation
without a spatial hypothesis if there are **at most two low slots**
and any fixed number of high slots. It also has rapid variation for
a single changing low slot with at most **four** low slots in all,
when every other changed argument has been telescoped out of that
term. In the latter statement the discrepancy is required in the
low subword. All unchanged rows can be $B,T,F$ as in Windows.

For the four-low assertion with the discrepancy low, use (1) and
the whole four-slot estimate of
[Four §§1–3](../mass_gap_d01_four_slot_original_probe_mask_error_dec29/D01-original-four-ordinary-slot-independent-row-mask-error-with-only-existing-Probe-dec29.md).
One may restrict its nonnegative sums to the present low rows.
This includes a pure kernel top. The same proof works with
just two low slots and a low discrepancy.

For the remaining cases telescope all changed rows one at a time,
leaving a single designated discrepancy $f$ in the high word.
At zero or two low slots, every nonzero term is regular, since
the number of complex kernel coordinates is a multiple of four.
On the regular stratum put
$$
    X(l,w)=\sum_{c>0}|l E_c K C^{-1} w^T|
                \le \|l K\|\,\|w\| .
$$
This follows by orthogonal Cauchy and the charge relation,
including the transpose in the second row. With the regular
indicator understood, [Probe (1)](../overlap_adjoint_20261205/overlap_window_probe_dec28.md)
and the single-line calculation of Windows (3) give
$$
       [p_0 X(f,w)^2]\le\epsilon_N,\qquad
       [p_0 X(l,w)^2]\le P_N                                      \tag{2}
$$
for each allowed $l,w$. In the first estimate use the actual
marked summand in Probe, before weakening to the unmarked bound.
Use (1) for all high pairs except the one containing $f$.
The latter contributes at most $X(f,w)$. A single remaining low
pair costs at most another $X(l,w')$. Cauchy with (2), or with
$[p_0]=1$ if no such pair remains, proves the rapid bound.
Every full tuple was first resolved on all slots, so further
joint restrictions and unfiltered spectators at the stated total
low counts are allowed.

One cannot iterate (2) on a second low pair by taking another
independent gauge expectation. In particular a high discrepancy
with four arbitrarily masked low slots is not covered by §2
alone. The marked spatial test in §1 does apply if those four
pass the corresponding test. These are fixed-degree statements,
with all physical contact factors restored as in Windows §5.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
