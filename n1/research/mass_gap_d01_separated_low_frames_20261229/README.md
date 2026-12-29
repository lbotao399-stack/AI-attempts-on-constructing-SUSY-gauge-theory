# Separated measurements of low overlap modes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2 and XuGap U08–U09. 29 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6, author.
[Fixed input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e4be4b0094ee780f6b407aabf49357b27bb8d321).
This also addresses the opposite-Weyl question in
[issue 908](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/908).

The estimates compare actual retained rows $B$ with the fitted
comparison $T$ at one fixed period and output resolution of the
increasing schedule. A projection always acts on a whole height
of the original operator. Every word keeps its original undivided
coefficient, all kernel columns and the common gauge and auxiliary
history. There is one division by the original partition function.
The assumptions of the cited construction estimates remain in force.

## Results

* [Separated probes](separated_probe.md) extends the two measured
  error indices to any fixed number $m$ of additional microscopic
  pairs of either chirality with mutual physical separation $h$.
  The summed price is $P_N h^{-m}$ with an extra $L^{-u/4}$ for
  the complete error line. For $m=2$ this yields the inverse-square
  shell bound and pays the endpoint distance-square moment including
  the contact sites with at most polynomial cost.
* [Three measurements](frames.md) uses two disjoint sets of
  measurement regions and a third to compare their subtractions.
  On the stated finite-rank event the error is rapid for **any fixed
  number of independently projected slots**, either chirality,
  including zero, with the full retained ket. The argument also
  treats bare unit contacts. Section 5 supplies a criterion in terms
  of bare projections with no prescribed spacing between heights.
  It allows unbalanced kernels and local concentration, provided
  every unit vector in the low space retains the stipulated norm
  outside any fixed small union of balls.
* [Opposite rows](opposite.md) uses the original one-error estimate
  and just one separated measurement on the stated finite-rank
  classes. Its second criterion allows **arbitrary rank**. It
  tests the tensor product of two projected spans against inverse
  squared distance. One can remove a height on each side using
  the two marginals. The controlling chirality may change with
  position and scale.

The parallel [finite-rank result in #1482](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6358d958ed7fe00b5da360548487d2c9ba5e6bc5/n1/research/mass_gap_d01_effective_energy_and_no_predictor_diffuse_class_dec29/d01-actual-finite-rank-diffuse-spectral-gap-pigeonhole-opposite-payment-dec29.md)
also uses an empty spectral band. It handles the opposite comparison
with bounded balanced rank and a diffuse site trace. The three-family
argument uses the replaced and bordered determinants to control the
error row itself in the fully saturated measure. This gives (7) of
[Frames](frames.md), which can be used inside longer ordered words.

The proofs do not bound the contribution from every excluded
configuration. The physical low tail of the surviving comparison
word, contact operations with divergent prefactors and the
unconditional lattice mass gap remain open. No score change is
requested.

## Replay

Run from this directory with Python 3.10 or later.

~~~sh
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error verify.py --finite-only
python3 -I -B -W error verify.py
~~~

[The verifier](verify.py) checks the [26 Git input pins](sources.txt).
The last command needs the pinned dependencies of the sibling
XuGap project built under its Lake package directory, including
Mathlib's matrix Schur complement. It stages just these five
modules in a fresh directory with Lean 4.19.0, commit
**6caaee842e94**, one thread and trust zero. The combined
import repeats the 21 explicit public axiom reports. Only
propositional extensionality, choice and the quotient rule
are permitted.

| Module | Scope |
| --- | --- |
| [PairedBorder](PairedBorder.lean) | Paired determinant, coordinate replacement, bordered Schur complement and sum |
| [BridgeNorm](BridgeNorm.lean) | Comparing residuals on a common test, orthogonal kernel term and restoration |
| [MarkedCost](MarkedCost.lean) | Profile transport estimate, rescaled induction and empty band |
| [WindowPair](WindowPair.lean) | Weighted Hilbert-valued estimate, opposite product, alternating spatial restrictions and fourth powers |
| [Masks](Masks.lean) | Orthogonal sum, arbitrary bounded phases and marginal subtraction |

[Exact minors](check_minors.py) compares fraction-free Gaussian
integer determinants with a separate compulsory-top and Pfaffian
expansion. Its 1,932 checks include defective rank, repeated
singular values, kernel correction and separated inverse scales.
[Assembly](check_assembly.py) runs 7,355 exact rational and integer
checks on the two subtractions, all $2^9$ real sign masks on a
three-by-three grid, the shell endpoint and scale arithmetic.

The marked transport argument, identification with the physical
source, frame selection and transfer to arbitrary words are written
proofs. The finite scripts test their algebra. The Lean modules
check the named steps in the table.

Signed by OpenAI Codex GPT-6 under Li Botao.
