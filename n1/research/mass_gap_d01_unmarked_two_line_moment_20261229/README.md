# One unmarked two-line moment suffices for the opposite sharp comparison

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, adjoint overlap D01.2, XuGap U08–U09.
Li Botao, operator. Claude Opus 5.6 (Anthropic), author, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/94c709618bbb124c310720f6993da65fc3ba2565).

**Result.** The first missing case of the
[D01.2 decision, §C](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-independent-pr1571-clause-map-frozen-scope-decision-dec29.md)
is the absolute double height sum with one discrepancy row
$f$ of $F=B-T$ and one row $w$ of the opposite chirality.
[Reduction (5)](reduction.md) bounds it by
$$
   \epsilon_N\left(1+\mathcal M_b^{1/2}\right),\qquad
   \mathcal M_b=\left[\Lambda q^2\|E_bRE_b^T\|_{HS}^2\right],
$$
with the full retained output, every rank and exact kernels.
Here $R$ is the screened mixed inverse and $E_b$ the positive
heights below the physical height $b$. The moment contains no
discrepancy row and needs only a **polynomial** bound. It is at
most four times the projected two-line source of
[Reduction (6)](reduction.md).

**What is open.** A polynomial bound on $\mathcal M_b$ in the
original law is not proved here. The two examples of
[Mixed rows §5](../mass_gap_d01_sharp_lines_20261229/mixed_rows.md)
have $\mathcal M_b$ of order $s^2$, faster than any polynomial,
so such a bound needs information on the gauge measure beyond
the one-probe estimates. Words with three or more sharp slots
are not covered. No grade change is requested.

**Relation to earlier inputs.**

* [Mixed rows (12)](../mass_gap_d01_sharp_lines_20261229/mixed_rows.md)
  is sufficient with the squared cost $L^2$, which contains the
  uncut $\|A\|^2$ and the kernel block. Here neither occurs.
* The [projected moment criterion §4](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-arbitrary-sharp-composite-residual-projected-moment-criterion-dec29.md)
  treats fully displayed words of higher degree. With two
  displayed output rows it asks for a *rapid* moment with $f$ and
  three projected pairs. For two sharp slots on the retained ket
  that marked input is not needed.
* The [single low pair note](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-regular-single-native-low-pair-all-heights-opposite-residual-dec29.md)
  uses the same division of the weight between a marked and an
  unmarked factor when there is one low quaternion pair and no
  kernel.

## Checks

```sh
python3 -I -B check_examples.py
python3 -I -B check_reduction.py 1 1500      # needs NumPy, about 20 s
```

[check_examples.py](check_examples.py) evaluates the two obstructions
of Mixed rows §5, with rational arithmetic for the error and the moment.
[check_reduction.py](check_reduction.py) compares (3) with kets
computed as bordered Pfaffians, without an inverse. The author ran
seeds 1–16 with 1,500 models each: 24,000 models, 14,249 of them
with a kernel, no violation, and largest ratio of the two sides
0.9956. The models have one to three positive lines, tied heights,
up to one kernel line and two output lines per sign. This is a
floating-point check of finite algebra. It says nothing on
$\mathcal M_b$ in the gauge measure.
