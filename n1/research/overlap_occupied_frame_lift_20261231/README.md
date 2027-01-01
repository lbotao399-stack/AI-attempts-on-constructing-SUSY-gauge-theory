# A single clipped field for the adjoint overlap comparison

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
· overlap-adjoint-20261205 · SU(2) · C16, C17, C18 and the corresponding C14.2 input.
Li Botao, human operator. OpenAI Codex GPT-6 /root, AI author.
31 December 2026 UTC. Input
[be0a820e92](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/be0a820e926e307720f61c164ce2765f77c87081).
This is a second analytic construction, submitted for independent review.
It makes no assessment change.

## What is being proved

Suppose an integration step uses the original physical links, noise,
Haar tags and the raw auxiliary column of Integrand §1. Its fine
links in their own tree frame are clipped against the repaired coarse
array. Denote the resulting fine field by $X$.

**Replacement theorem.** On the entire real link domain one can compute
the compatible *reference ket* at $X$ itself. The rectangular determinant,
graph, contractions and open ends then have the common-pair bounds,
with the same cap choice, and are holomorphic on the original wave
disk. There is a signed change from this ket to the independent
incoming ket. It acts to the right of all incoming letters and
requires no nonzero overlap of the two kets. It preserves the whole
transition of the original auxiliary calculation, at fixed parameters
and on arbitrary words. In particular, it can be used at nodes whose
physical vacuum coefficient vanishes.

Assume the original single-field, real gauge, stationary, free end,
fixed-order localization, positivity and measured-path estimates
specified in the five notes below. With the new reference and the
*same* column, the occupied corrections obey the one-step hypotheses
for the wave and gauge fit. They admit the original repeated
fixed-order marked estimates with their freshly computed orientation
matrices, subtractions and scalar. The selection of the terminal
vacuum lower bound may use the full paired-line value. With that
choice, the **same physical selection** works for every exact
regrouping with the same physical and stationary data, raw column
and bounds specified in normalization §1. This last assertion also
applies to a continuum of such regroupings. It uses one
representation to obtain a bound on a common scalar. It never takes
an uncountable intersection of sets of full measure.

The setting is the untwisted adjoint Majorana theory of the cited
sources. Links are periodic, spin is antiperiodic on all four axes,
$a_s=(n_0 L^s)^{-1}$, the physical sides are $3^i$, and the
microscopic mass is zero with the restricted refit of [columns §4](columns.md).
Use the original centered contacts, the $24+6$ stencils, retained
and measured sources on their physical balls, and the same joint
noise on overlapping paths. Choose the target and extract depths
as specified in [normalization §2](normalization.md). Volume
uniformity is after the onset for that period and test class.

## The obstruction and the replacement

The [erratum](../actual_raw_repaired_common_frame_audit_20261231/README.md)
identifies a missing bound in the mixed substitution. Two separately
flat fields can differ on one transported color vector by its full
diameter. In particular one cannot simply identify their path
products inside either compression Gram matrix.

The following argument has a different compatible reference from the
[relative tree gauge construction](../actual_common_frame_intrinsic_C16_20261231/README.md).
The two approaches agree on the raw column. Individual auxiliary
determinants, short arrays, marked matrices and allocation of vacuum
scalars can differ. The independent reviews recorded in the
[31 December scope update](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/65b5b8f8eca756f03d0ecd7912962c336df90b62/n1/milestones/CONSTRUCTION_SCOPE_CURRENT.md)
concern the earlier correction. They are not reviews of this proof.

| Calculation | What must be checked afresh |
| --- | --- |
| [Compatible reference](reference.md) | Edge reversal and covariance, simultaneous comparison for both Grams, power bounds and exact transfer with distinct $P_0,P_1$. |
| [Signed expansion](assembly.md) | Location of every change, extension when deleting predicates, ordered slot and seed costs, carrier tests, short cumulants and connected sums. |
| [Unmarked trajectory](feedback.md) | Identity guards, both fits and scalar, off-solution reweighting and uniform inversion in depth. |
| [Marked columns](columns.md) | One-mark gain, orientation inverse, varied profiles, forward and reverse pair subtraction, higher degrees and refitted mass calibration. |
| [Selection and normalization](normalization.md) | Intrinsic extraction, first boxes and period shift, pressure, heat comparison, two births, tile root and measured estimates. |

At the level of dependencies, the unmarked lower bound requires only
the unmarked induction, first boxes, periodic rescaling and a scalar
holomorphic estimate. The marked estimates at fixed period use this
bound on their own physical denominator. Volume removal uses a separate
heat fit and compensation. Neither direction uses the volume-uniform
marked conclusion as an input.

## Sources and exact checks

[The register](sources.py) resolves all 139 references in the four
Map 1.40.0 adjoint-overlap closure lists, at the respective **original
commits** given in the [input ledger](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/be0a820e926e307720f61c164ce2765f77c87081/n1/milestones/ledger.json).
Of the 92 distinct blobs, 90 agree with the input tree. For Integrand
and Spin Gaussian the script checks the two exact inserted warnings
and compares every remaining byte. The additional twelve cited notes
and all relative source links in the five calculations are read
against the same input. For the inherited November results use
[the archived source](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
at the indicated sections, in particular the real integration in
§§7–12 and the tree and Fock operations in §§118–119. The direct
inverse calculation uses the adjoint rectangular replacement.

Run here with Python 3 and a full Git history. Only the register
uses Git. All three commands use the standard library.

```sh
python3 -I -B -Werror sources.py
python3 -I -B -Werror check.py
python3 -I -B -Werror wick.py
```

* [Geometry and inverse order](check.py) uses rational unit
  quaternions on $6^4$ with centered $L=3$ cells. It exercises all
  three regions of the cutoff, including a principal square root
  in the transition. Of 7,776 elementary squares, 4,496 have raw
  chord greater than one. The test checks 5,184 links in both
  orientations and after a nonconstant gauge change, every square,
  and all 64 straight root paths including 32 signed crossings.
  It also checks the projected and restored recursions for nine
  levels of noncommuting rational two-column data.
* [Ordered transfer](wick.py) uses one color eigenspace of a
  half-turn and paired spin coordinates. It calculates each output
  by complementary top pairing, independently of the inverse and
  Wick recursion. The compatible determinant is $4/25$ with a
  nonzero graph and oblique projection. All 4,369 canonical words
  through degree three agree. On the changed ket the vacuum image
  vanishes. Of 576 marked cases, 19 have a nonzero image. Replacing
  $P_1$ by $P_0$ in the incoming arguments changes the answer in
  all 19. This is a test of a general finite algebraic identity.
  The projections in that test are not claimed to be a Wilson
  spectrum on a physical configuration.

The checks do not certify any analytic estimates. The same-field
argument still needs independent scrutiny of the guard, inverse and
scalar hypotheses. We have not formalized the full chronological
integration, proved a new sharp massless D01.2 estimate, transferred
any claims to another regulator or established the XuGap mass-gap
input. Full source reapplication for downstream positive residual
masses requires checking the higher-order constants and that
comparison on its own terms.
