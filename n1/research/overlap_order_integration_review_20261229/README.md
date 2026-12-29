# The integration step at any fixed order, read against November

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2, D07.2 and D10.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), reviewer, 29 December 2026 UTC.
**This is an AI review. It is not human refereeing and not a formal proof. No grade is requested.**

## Why this note

[Integration](../overlap_adjoint_20261205/overlap_order_integration_dec26.md)
(blob `b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9`) extends one integration step of the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
(PDF blob `693327be07b624cd7c98344da10f6c6bab533fbb`) from six derivatives and a second
moment to `R ≥ D+1` derivatives and moment `P = D−2`, for any fixed `D ≥ 5`. The packets on
composite fields and contact terms use it. Its recorded
[review](../overlap_adjoint_20261205/overlap_order_integration_review_dec26.md) is by a GPT-6
agent, the same model family as the author. The
[reading of Spin Gaussian](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1633)
lists this note as the next one that needs a different family.

I wrote no part of Integration. I signed the D01.2 decision of Map 1.40, which rests on this
chain, and the operator has asked for a higher score. Both are reasons to want this note to be
right.

## Decision

**ACCEPT Integration §§2–6** as a correct extension of November §§10–14 and Lemma 16.1 to the
stated orders. The acceptance is relative to November's own estimates, to
[Kernels](../overlap_adjoint_20261205/overlap_order_kernels_dec26.md), and to the other pinned
project notes. I took all of those as quoted.

I found no failing step. The three findings below concern wording and do not change a bound.

## Correspondence

November pages are the printed ones.

| Integration | November | Result |
|---|---|---|
| §1, orders `R`, `P` | §7.4 p. 44: any integers `k ≥ 6`, `P ≥ 2`; (10.30) p. 130 | November already allows these orders. They are fixed before `L`. |
| §3 item 1, inverses and ratios | (10.21)–(10.27), pp. 127–129 | At series order `n` there are at most `C(1+n)^k` derivative positions, as the note says. The smaller rate pays for the direction weights. |
| (1), startup | p. 192 (16.5), p. 193: `βt⁵ + t³e^{−cr}` and attachments `βt³` | Same terms. The extra `t⁴` is the smooth price of this theory, which November does not have. |
| (2) | p. 158: `e^{−cr}` beats every power of `g` | Correct for `b = ⌈(log x)²⌉` and `S_y = exp((log log y)²)`. |
| (3) | (12.6), count of coordinates p. 154 | The constant nine is `6²/4`. The cost per unit size is `(1+b)⁴(1+log y)^{−60}`. |
| (4) | (12.7) | The same bound with `k = R`. |
| Hölder exponents 4, 4, 2 | (12.5) | The same split. |
| Bounds `pg`, `pg²`, `pg³` by grade | (12.3) and p. 151 | `R+2` argument derivatives give the second Taylor coefficient and its `R` variations. |
| (5) | (11.7) p. 141 | Same form, with slots and attached length added. |
| (6) | p. 132 | One farthest-slot moment is used once. |
| (7) and the logarithm | Lemma 12.1, (12.12)–(12.14) | A direct tree count instead of the recursion. Correct. |
| Exclusions and indicator moves | §12.2, p. 160 | Same construction. |
| `pgη` | (13.2)–(13.3) | Needs `η² ≤ Cgη`, which follows from `η ≤ 16gt'`. |
| `pg³` | (14.1)–(14.3) | Same grades. The occupied grades come from §3. |
| §5, linear term `2C` | (10.30) pp. 130–132 | Uses `t'/t ≤ 2`. No factor of `L` or `b`. |
| §5, supports with `n³ ≥ L` | (13.5), threshold `L^{1/3}` p. 162 | The spare cover weight pays for `L⁵`. |
| §5, short scalars | (13.6)–(13.13) | At orders 0–4 the noise remainder uses `i+2 ≤ 6` input derivatives, so `R ≥ 6` is needed and is supplied by `D ≥ 5`. |
| §5, two open ends | (13.10)–(13.12) idea, (120.5) | The change from the value at the identity costs `L⁴·L⁻³·L⁻²`. |
| (9)–(12) | (120.5) p. 977 | Two moments vanish. The large-displacement case uses `P ≥ 2` and nothing more. |

**The point I looked at hardest** is whether the higher moment `P` or the higher order `R`
could reach the leading constant `C_A/L`. It does not. In (12) the weight `(1+r/L)^P` meets the
input weight `(1+r)^P`, and the quotient is at most `2^P L^{−P} ≤ 2^P L^{−2}`. In §5 the
derivatives beyond the fifth each bring another factor `C/L`. Every other use of `R` or `P`
multiplies a term that already carries `t`, `S_y^{−1}` or an exponential.

## Findings

1. **The loop bound `Υ` is missing here too.** November's polynomial factor (12.2) contains it,
   and `p` in §1 does not. For this theory `Υ` is a constant fixed after `L`, by
   [Components §1](../overlap_adjoint_20261205/overlap_occupied_components_dec24.md), so the
   result is unaffected. The reading of Spin Gaussian found the same omission.
2. **`S_y^{−1}` against November's square.** The final error contains `S_y^{−1}`, while
   (13.13) has the square. The first power comes from the two open ends, where the note bounds
   the noise directly. It could be improved by the same parity argument as for scalars. The
   weaker power is enough.
3. **"Large `x`" is extremely large.** `(1+b)^j < S_y` needs `log log y` above about `2j`. This
   is harmless for a limit. No numerical experiment can reach that range, so the finite checks
   below test algebra and power counting only.

## What this does not cover

* November's own proofs. For this note I read pp. 43–45, 127–132, 148–169, 188–193 and
  976–978, and (11.7) on p. 141.
* The seventeen pinned project notes, which I took as quoted here. [A second page](kernels.md)
  reads the free part of Kernels, where the slot cost `L^{−3/2}` comes from. The contraction
  bounds and the smooth-price constant `3/64` come from the others.
* The first two cumulants themselves, the wave and the gauge reset. Integration §1 leaves these
  to other notes.

## Finite checks

    python3 -I -B -W error check_order.py

It needs only the standard library and shares no code with the project's checkers. It tests the
constant in (3), the exponent table of §5 by enumeration, the threshold `R ≥ 6`, the slot
optimum, the inequalities behind (7), the double telescope and its count, (12) with constant
`2^P + 2`, and the powers in (11) on a B-spline column. These are finite statements. None of
them tests a uniform estimate.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
