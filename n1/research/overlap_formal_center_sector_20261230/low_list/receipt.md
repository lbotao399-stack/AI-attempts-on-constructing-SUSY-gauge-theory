# Verification, boundaries and review

## Identity of the inputs

This lane was created from main `2132234d97c878a75827fbc268fe8642d228f42d`,
tree `967f700802ecee881992ac170871f40dbf43e6eb`, on the independent
local branch `work/1655-overlap-formal-center-sector-low-list`.
Its sibling Pfaffian packet was read only from commit
`b052ad2d600422a39d28ff89a068b74c13c8c0de`. Main, the historical input of
#907, #914 and #936, #1639 at `f16318c1a7f9c442db24e901d70bd5e6a54a14a5`
and the November donor `986dd35e0c0c930b90b0cd5886fb066ff7126be0`
are bound by [pins.json](pins.json). The outer archive contains
`revision.json` with the resulting commit, tree and every lane blob,
and `SHA256SUMS`. No upstream source, compiled dependencies or first
packet files are redistributed.

Live #1655, #907, #1639, #1628 and #1628 review comments were checked.
The coordination instructions, route catalog, research index, main
pressure, low count, pure chart, source, sign and chirality files are
from the pinned tree. The final #1628 limits include positive mass
at every cutoff, with the same Taylor prescription evaluated at the
new mass. Its exact-zero sharp application is outside this proof.

## Source-to-declaration interface

* Use the real color frame of P/bridge §§1–2, or conjugate by its
  sitewise change of basis for `SU.matter`, `SU.Pair.pairing`
  (port `formal/overlay/YM/CF/Matter/{Rep,Pair}.lean`). Use the
  actual four-cut signed fine shifts from `Lat.frame`, `Lat.Tx`,
  `WilsonFrame.H0`, `WilsonFrame.H` and all columns of
  `WilsonFrame.overlap` at the literal half normalization. The
  donor paths are `YM/CF/Lattice/{Frame,Cliff,Overlap}.lean` and
  `YM/CF/Operator/Gap.lean`. Use the complementary Pfaffian in
  `Fock.pf`, `Fock.paired_vac` and `Fock.pf_spread` for field order,
  with the additional sign $(-1)^r$ for source order. See the exact
  adapter in P/bridge for the color and spin congruence. No
  normalized inverse recursion is used at a kernel.
* For the scalar code form one `LowList.Row` per skew pair, first
  component $T_j$ and second $\sigma_j$. Require thresholds decreasing,
  singular values increasing, ties allowed. `Clip.lean` proves
  `sorted_crossing`, `clip_is_max` and `cut_eq` for (8), including
  zero inputs. `scale_split`, `scaled_lower` and `upper_sharp` implement
  the geometric squeeze in (9) with integer weights $p^r q^{K-r}$
  and $p\le q$. For the upper geometric bound take $p=1,q=2$
  and double thresholds first. `no_crossing_example` gives a failure
  of maximizing by initial segments on unsorted data.
* In `Powers.lean` set $m=2q$ for the coefficient iteration, where
  $m$ here is a natural exponent, unrelated to the sea mass.
  `coeff_lower` and `coeff_upper` compare the actual recursive
  product coefficients with $H_r^m$ and $K^r H_r^m$.
  `mass_squeeze` proves (14) before taking roots for $K\le2^m$.
  The proof works at zero singular values and for equal heights.
  Rational inputs follow by scaling both entries of every row by one
  common denominator $D$. Each term then scales by $D^{mK}$ on both
  sides. Approximation by simultaneously rounded ordered nonnegative
  rationals, followed by continuity, gives the paper statement for
  real spectra and $j^{-5/2}$ thresholds. The last constant and real
  extension are paper arguments.
* `Square.lean` proves `graeffe` and `graeffe_parts` over integer
  evaluations including negative arguments, giving (13) in exact
  arithmetic. `Bridge.lean` proves `eval_to_G` and `eval_doubled`
  connecting the recursive coefficient definition to the same
  product on the raw singular-value list with exponent $2q$.
  Equivalently use squared singular values with exponent $q$.
  There is no formal polynomial library dependency.
* The supplier begins at the paired list. It does not instantiate
  the port in Lean, prove spectral extraction from its YM operator,
  or formalize Gaussian estimates, existence of gauge witnesses,
  continuum index, unique continuation, quaternionic determinants,
  integration or uniform analytic estimates. No shared port
  compilation is claimed. The paper uses the original D11 and
  first-packet assumptions at the places specified in each note.

## Commands and evidence

Official Lean `4.19.0` (main `lean/lean-toolchain`) at
`6caaee842e9495688c1567e78c0e68dbb96942aa` and `4.32.0`
(donor and frozen port) at `8c9756b28d64dab099da31a4c09229a9e6a2ef35`
used only their own `Std` and the lane imports. No external package
is needed. Python 3.12.14 used SymPy 1.14.0. From the lane directory
the following commands generated [the first log](replay419.log) and
[the second log](replay432.log). The former checks immutable Git
objects directly. The repository used as `--port` contains the
additional frozen Git object. Substitute another repository with the
same object as necessary, or omit all four optional flags for a
self-contained replay.

```sh
PATH=/tmp/pf-build/lean-4.19.0-linux/bin:$PATH python3 -I -B replay.py \
  --repository ../../../.. --first /workspace/pf-1655 \
  --port /workspace/low-1655 --donor /tmp/pf-up
PATH=/tmp/pf-build/lean-4.32.0-linux/bin:$PATH python3 -I -B replay.py
```

`replay.py` creates a temporary `LEAN_PATH`, runs `lean -o` on each
of four modules, then `lean Audit.lean`. The reports cover all
71 named definitions and theorems, including 48 theorem declarations,
plus 22 kernel-checked examples outside the named counts. The two
71-line audit files differ in individual dependencies across compilers.
The total axiom set on both was just `propext` and `Quot.sound`.
No new axiom, proof placeholder or native decision procedure is used.

Exact checks, each run as `python3 -I -B FILE` by the replay, include

* `check_scalar.py` with 525 rational paired lists, 489 polynomial
  doubling steps and 31,500 split tests. Four symbolic zero counts
  use three independent squared heights with repeated slots and two
  units, through $q=8$. Cutoff powers use rational arithmetic.
* `challenge.py` with 432 additional spectrum/exponent cases and 2,160
  ranks by direct subset enumeration. Unsorted thresholds can fail the
  lower comparison. Fixed $q$ can fail the upper comparison. Neither
  synthetic example is presented as an actual gauge field.
* `private.py` with the exact oriented 24-leaf stencil, derivative
  $I_6/4$ on private bonds and a rational $SU(2)$ witness with the
  first three clovers proportional to the identity color matrix.
* `check_rows.py` and `complex_rows.py` with 32 real and 24 complex
  paired-block fixtures, respectively 192 and 144 positive-word
  checks, plus 18 exact chiral source Pfaffian checks with repeated
  heights and units. These are algebraic fixtures, with no gauge
  probabilities estimated from them.

## Adversarial review and unresolved items

Renko6626 requested GPT-6.3-Astra Codex. The working process identifies
as OpenAI Codex. A more granular runtime identifier is not independently
verifiable. Separate Codex subagents performed internal checks within
the same model family. No independent-family endorsement is claimed.

* The projection and list argument was challenged by the degree reviewer
  against F/pressure, F/sources, A/slice chart, A/low count and W/planes.
  The main concern was whether a singular polar map and the chart cost
  invalidate a sharper estimate. The marginal Gaussian product bound,
  private bonds and a sufficiently large multiple of $M\ell/L$ in the
  exponential tests handle those points. The check distinguishes overall
  coverage of the torus by translated tiles from a single local test.
* The spectrum reviewer independently recovered the factorial gain
  with the previous projection power, supplied (R1)–(R4) and checked
  the revised projection and detection argument. The degree reviewer
  checked its signs, repeated marks, conditional exponents and paired
  detection in turn. The diagonal seed by itself can have rank-one
  clovers. The final proof perturbs it in the open support, and uses
  real polynomial dependence on the free profiles and their conjugates.
  It gives no quantitative mass inside the good event. An attempted
  use of untwisted marked-step bounds is omitted. The positive-word
  application requires the explicit additional assumption (R8).
* The Lean reviewer supplied the clipping and integer squaring
  lemmas, independently built the coefficient and evaluation bridge,
  matched both audit outputs and contributed the direct subset and
  boundary checks. The analytic reviewer separately checked (13)–(15)
  including $h=1$. The divergent $q=1$ bound uses the full sum.
  It does not rule out clipping or a restriction to low columns.
* The authors retained the known pressure cost. Since $Vs_0$ grows,
  the high-rank estimate does not prove the uniform low-list integral.
  Any transfer to a larger physical side still needs the stated
  onsets and new uniform estimates. No remote changes, score or
  ownership action are part of this local packet.
