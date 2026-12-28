# B08 denominator: correlated-history correction and inverse-tail boundary

Human operator: 郭绍阳 (Guo Shaoyang). Author: OpenAI Codex (model identifier not exposed to this worker). Issues #149 / #147, bounded companion to existing Li Botao ownership; Wilson–Majorana B08. No ownership, registry, assessment or criterion change. No endpoint-sign analysis.

Input main: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`, verified through GitHub before checkout. Independent branch `shaoyang-susy-20261201-02`, target main. Imported science: PR #223 `c9db87beb60f435f279905616445aeb4fd897132`; exact source paths, Git blobs and SHA256 are in `sources.json`. Existing PRs #166, #207, #223, #227, #236, #238, #239 were checked. This packet isolates a different question: the covariance bias from a common-exterior two-history representation, and the exact denominator scale needed to use #223's absolute error. No other branch is modified.

## Outcome

1. [Correlated history theorem](correlated_history.md): an exact correction formula for the actual full Berezin amplitudes under *any* correlated gauge-history coupling with correct marginals, and its common-exterior specialization. A common-exterior determinant without the correction is a different observable. The theorem does not assume independent physical plaquettes or positive Pfaffians.
2. [Margin and tail theorem](margin_and_tails.md): a same-mass, same-geometry acceptance inequality, the sharp exponent threshold relative to #223's `-5/2`, and a conditional finite-regulator inverse-moment bound for the actual determinant mass polynomial. The latter explicitly requires a nonzero coefficient and has no cutoff-uniform constant.
3. [Pressure tests](stress_tests.md): exact correlated fixtures saturate the covariance correction and reverse the uncorrected conclusion. A strictly positive electric/magnetic Gram with constant full current still permits arbitrary determinant zeros and inverse tails. These are auxiliary counterexamples to inference rules, **not counterexamples to the Wilson model**.

The requested physical determinant margin on an actual tuning domain is **not proved**. Nor is a cutoff-uniform inverse-denominator tail excluded. The useful result is a rigorously delimited obstruction to two tempting replacements, together with exact correction and sufficient quantitative certificates. No B08 closure or credit is requested. Distinct review is required before research acceptance.

## Physical prescription retained

Theta zero, original periodic SU(2) links and full adjoint Majorana field with antiperiodic temporal spin; all clover leaves, all four spinor outputs, both hopping orientations, original readouts and all Berezin contacts. `3|N`, `N>=36`, `t=N/3`, `beta=4 log N`, and forest mass interval `max(-1/2592,-3/(25 log N)) <= m <= 1/2592`. Both copies always use this *same* mass, beta and geometry. The imported current is `chi=chi^E+chi^B`; interference is retained. No division by a fieldwise Pfaffian and no singular-background exclusion occurs.

## Reproduce

From repository root:

```
python3 -I -B n1/research/shaoyang_b08_denominator_20261201/verify.py
```

The standard-library verifier uses exact rational arithmetic, a nonproduct joint distribution, and separate direct/product and covariance calculations. It checks source hashes and five finite algebra groups. It neither integrates the interacting N=36 model nor verifies the imported analytic theorems. See `RUNS.md` for actual commands/results and `review.md` for the separate review.
