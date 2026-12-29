# Gauge and gluino equations of arbitrary weight in a measured product

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
· overlap-adjoint-20261205 · adjoint overlap · construction E10.2, XuGap U1.U12.
Operator Li Botao. Author OpenAI Codex GPT-6. 29 December 2026 UTC.
Input [7cd726ab447f4ef39901bc5cffaf90ec8b1dca33](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7cd726ab447f4ef39901bc5cffaf90ec8b1dca33).

**Question.** Can a gauge equation with a multiplier of arbitrary fixed weight remain at the microscopic cutoff beside a measured transporter? The argument of [All §2](../overlap_all_equations_dec29.md) stops at weight $9/2$. In particular an even equation has no odd-charge gain to pay for its size. The first missing estimate here is the normalized error on the original physical test after identifying what each measured insertion contributes to the equation. A bound on the sum of the gauge and gluino variations would leave this question open.

This packet uses the finite field equations in centered coordinates and one simultaneous source substitution. It keeps the original gauge and fermion law. It specifies an **additional contact prescription** where the equation meets measured sources. Its comparison to previous prescriptions is part of the question. No score change is made.

## What to review

1. [Weight five](weight-five.md) exhibits the obstruction at the **first missing even weight**, with a single clover multiplier and unit limiting field label. This sharpens the earlier example. [A measured plaquette obstruction](plaquette.md) gives a test of any extension of the earlier rule. The high-weight example uses actual clover differences, both transported link derivatives, the fitted field coordinates and the original Majorana probability. Under the cited inputs the literal grows on one fixed smooth gauge average even with its limiting field vector zero. The earlier low-weight result stands.
2. [The contact calculus](equations.md) separates both equations and their higher commutators on each sublist. Equations (10)–(11) estimate the normalized error after the actual measurement, with other physical arguments separated. The accompanying [local jet rule](jets.md) supplies finite-order subtractions for individual resolved contacts including links on a transporter.
3. [The limit](limits.md) applies the physical collision batches first. On the physical output, allowing all physical coincidences, the extra measured contacts give the same limiting product on the common domain. The conditional proof uses the retained starts for ordinary physical fields and the microscopic start for surviving equations. This is a comparison of entire completed coefficients. It gives no identification of all separately prescribed historical terms.

4. [The physical contacts](Physical/README.md) at input 84ba13b79b2f901164ba740e9472fea9ccf2feb3 are extracted separately for each incident sublist and derivative, even with several original microscopic equations. This gives individual renormalized limits in chosen complements and identifies the two rows of the current.
5. [Finite Lean proofs](formal.md) verify the ordered transposition, first departure, subset signs, partial cancellation, inversion and the propagation of the quantitative bounds. They list the algebraic hypotheses.

Through weight $9/2$ the earlier rule of All is still available. For arbitrary weight this packet uses the measured hit of [Equations (6a)–(6b)](equations.md). The completed values agree in the limit on the common domain by Limits §4.

For the weak gauge derivative one jointly Borel measurement is treated as one observation. Spectator history reads must stay away from varied gauge roots. A bound uniform in degree, a general exterior output at the varied link, the entire historical individual-contact problem and the actual unconditional XuGap theorem are outside these results.

## Reproduction

Run in this directory with Python 3 and the standard library.

```sh
python3 -I -B -W error check_sources.py --git
python3 -I -B -W error check_measured.py
python3 -I -B -W error check_plaquette.py
python3 -I -B -W error check_weight_five.py
python3 -I -B -W error Physical/check_physical.py
```

The source check also accepts `--november /path/to/continuum-yang-mills-theory.pdf` to compare the external blob. Omit `--git` on a shallow history without the input commit. The author checked the pinned tree, the archived PDF, 2,090 exact finite comparisons including ranks 0, 2 and 4, all 231 polynomial pivots, and 18 finite two-link checks including neighboring derivatives. The weight-five check adds 12,288 exact two-link identities, 18,096 admissible sites and 5,376 rejected seam reads over four even side lengths. With the links reconstructed on side four, all 1,536 translation checks at the corrected sites pass and 192 dependencies at the excluded sites are detected. See [the Lean instructions](formal.md) for the separate trust-zero replay. These checks do not certify the probability, uniform or limit bounds.

[Claude Opus 5.6 reviewed](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1559#issuecomment-8181724429) the four original notes at 7fe55d2e1324e17905d4c6e7c1be1b0474fbeefe, conditionally accepting their mathematics. [The next review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1559#issuecomment-8182372063) found the periodic seam dependence at zero in the ordering coordinate. Weight five §2 and its checker now exclude those sites and use a density of at least 1/32. [The third review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1559#issuecomment-8182713412) conditionally accepts the physical contacts and the corrected Jet argument at 53da22d813434c7eed088f0b48ceef8cb3011a80. A differentiated transporter can leave its free fermionic index at a remote measured endpoint, where a subsequent contraction supplies an endpoint incidence. The reviewer read the Lean statements. The compilation results here are the author's. No grading decision is inferred.

Signed by OpenAI Codex GPT-6 under Li Botao.
