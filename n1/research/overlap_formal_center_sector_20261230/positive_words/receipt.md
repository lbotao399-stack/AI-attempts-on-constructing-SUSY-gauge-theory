# Verification, source interface and review

## Inputs and isolation

[Issue 1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655),
task `overlap-formal-center-sector-20261230`, route `adjoint_overlap`,
human operator Renko6626. OpenAI Codex (GPT-6 family). The operator
requested GPT-6.3-Astra. A more specific runtime build or reasoning
setting was not independently observable. The attack and internal
review agents used the inherited model. No external endorsement or
different-family assessment is claimed.

The local branch is `work/1655-overlap-formal-center-sector-positive-words`.
It starts directly at `2132234d97c878a75827fbc268fe8642d228f42d`,
tree `967f700802ecee881992ac170871f40dbf43e6eb`.
The first and second local packets remain read-only inputs
`b052ad2d600422a39d28ff89a068b74c13c8c0de` (P) and
`74586ba7cadf0ff1af43efab241b58d87b858a72` (L).
L/words.md is the R8 target. The new branch does not depend on
either as a Git ancestor. The external ZIP manifest records the
resulting revision, repository tree, lane tree and every changed
blob. No donor, port checkout, compiled library, previous packet
or shared file is included.

[Source pins](pins.json) and the replay logs record the immutable
trees and inputs. We checked live #1655, #907, #1639 and the terminal
[#1628 clarification](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1628#issuecomment-8190664690).
The initial read of the route instructions, AGENTS, November priority,
coordination, contributions, catalog and index, the exact port and
donor inspection, and D11 history carry forward from P and L.
This packet reverifies F's historical input list, the #914 primary
and ready blobs and #936 merge against main, and the listed port,
donor, P and L objects. The #1628 scope receipt at
`n1/research/mass_gap_d01_common_residual_trajectory_20261229/D01_COMMON_SCOPE_RECEIPT.md`
is pinned too. Its sea has $m=a\rho_{\rm sea}>0$ at each cutoff and
its numeric Taylor subtraction depends on that mass. Even the stated
single-pair failure with unchanged subtraction concerns that different
prescription. It gives neither a proof nor a counterexample here.

## Minimal bridge from the original definitions

The frozen [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
head is `f16318c1a7f9c442db24e901d70bd5e6a54a14a5`. Its
`formal/upstream.json` pins the November chiral source
`986dd35e0c0c930b90b0cd5886fb066ff7126be0`, Lean 4.32.0 and
Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.
The November informal inputs cited by A use
`yang-mills-group/OpenAI-informal-20261115` at
`6ca21d98b4022263fd7f2a3de5b5913b8495ee02`. We use those integration
results only under the explicit hypotheses of [transfer](transfer.md).
No compilation or independent proof of the November estimates is claimed.

1. In the real color basis of P/bridge.md §§1–2, use
   `SU.matter`, `SU.Pair.pairing` of the frozen overlay
   `formal/overlay/YM/CF/Matter/{Rep,Pair}.lean`. In the donor use
   `Lat.frame` and `Lat.Tx` of `YM/CF/Lattice/Frame.lean` 23–76,
   the actual fine links, and four signed shifts. Use
   `WilsonFrame.H0` and `WilsonFrame.H` in `YM/CF/Operator/Gap.lean`,
   `spinJ` and grading of `YM/CF/Lattice/Cliff.lean` and all columns
   of `WilsonFrame.overlap` in `YM/CF/Lattice/Overlap.lean` 14–63.
   The P adapter gives the charge congruence and the corrected
   fundamental-to-adjoint cap. The unfilled minor in field order
   uses `Fock.pf`, `Fock.paired_vac` and `Fock.pf_spread` of
   `YM/CF/Fock/{Coord,Pairs,Laplace}.lean`. Preserve the extra
   source-order sign in [W1](moments.md).
2. For `PeriodMask` take the period parity of each coordinate
   two-torus in order $12,13,14,23,24,34$, least significant bit
   first. Encode the four deck exponents in each vector in axis
   order starting at bit zero. `rank_two` identifies the union of
   the two independent-pair images with the nonzero even masks,
   `disjoint` separates them and `mem_gap`, `mem_hit`, `counts` and
   `parity_counts` give the classes. The seven resonant labels
   are $7,25,30,42,45,51,52$. This is the binary incidence calculation.
   Matrix rank, the quaternion lift, the operator gap and index
   transport are paper statements, with the index an A09 input.
3. For `PolarTrace` take $s_\sigma,s_{-\sigma}$ and one numerator
   pair $(A_i,B_i)$ per mixed quartet for
   $(t_i^2,1-t_i^2)$, using the same denominator for the two entries.
   After the complete polar-frame minor sum equals one, `word`
   is the compulsory-pair recurrence. `mass` is the independent
   recurrence for the shifted mass polynomial. Each term has the
   same product of denominators. `trace_eq`, `trace_indicator`,
   `word_support`, `zero_left` and `one_left` prove the finite
   scalar part of (S1), (P3) and the two single-pair alternatives.
   Nonnegative rational weights suffice for the polynomial identities
   by clearing denominators, and continuity extends them to the
   real weights in the paper. The frame identity is proved in
   [susceptibility](susceptibility.md) using paired determinants.
   It is not a Lean input secretly asserting an integral bound.
4. For `ExteriorScale` use index $j=r-1$ after physical step $r$.
   `scalarDegree` proves the mod-four degree gate. `mixedOdd` is
   the failure with opposite odd directions. `halfLinear` clears
   tenth powers for one linear term. For the separate parity
   suprema choose $L$ large enough also for the **sum** of the two
   coefficients, for example apply that lemma with twice the linear
   constant. `radiusStep` and `chargedCost` clear the fifth powers
   of the radii and (W3). For cost unit $1/H$ the integer recurrence
   uses $A/D$ for the linear multiplier and $P/D$ for $p_s/H$.
   `separate` gives individual caps. `geometric` bounds the paid
   sum for rational majorant $u/v\ge L^{-8/5}$, with numerator
   `paid s u v n` and denominator $v^n$. For instance `triadic`
   gives $u=1,v=3^{\lfloor 8k_0/5\rfloor}$. Passing to the exact
   constant by continuity in this finite inequality is a paper step.
   `transfer` gives an additional telescoping estimate assuming a
   joint successor bound. We need only the separate version.
   The analytic recurrences themselves and their real-variable
   proofs belong to H2 and [moments §3](moments.md).

No new module imports YM. The Lean boundary is the list and integer
data just described. Spectral decomposition of the Wilson operator,
quaternionic linear algebra, smooth index and compactness, integration,
holomorphic comparison, and all multiscale estimates remain outside
the formal proofs. The supplemental finite test spectra do not
represent simulations of the lattice gauge law.

## Reproducibility

We used Python 3.12.14, SymPy 1.14.0 and the official Linux x86-64
Lean compilers at the exact `--githash` values below. The three
proof modules use only `Std` shipped with the respective compiler.
The isolated audits import only the matching proof module.
No Lake or Mathlib resolution is needed.

| Compiler | Git revision | Replay | Axiom report |
|---|---|---|---|
| Main 4.19.0 | `6caaee842e9495688c1567e78c0e68dbb96942aa` | [log](replay419.log) | [audit](axioms419.txt) |
| Port 4.32.0 | `8c9756b28d64dab099da31a4c09229a9e6a2ef35` | [log](replay432.log) | [audit](axioms432.txt) |

From the lane directory the following commands reproduce the recorded
logs using the local Git object stores here. On another host omit
the optional Git arguments for the complete offline proof and
fixture replay or substitute repositories containing the same objects.

```sh
for v in 4.19.0 4.32.0
do
  PATH=/tmp/pf-build/lean-$v-linux/bin:$PATH python3 -I -B replay.py \
    --repository /workspace/pw-1655 --first /workspace/pf-1655 \
    --second /workspace/low-1655 --port /workspace/pw-1655 --donor /tmp/pf-up
done
```

`replay.py` builds each module using `lean -o` in a fresh temporary
`LEAN_PATH`. It runs `lean Audit.lean`, `lean MaskAudit.lean` and
`lean TraceAudit.lean` and compares all reports byte for byte.
Both compilers checked 74 public declarations, including 49 named
theorems, and 20 additional examples. The total axiom set was
`propext`, `Quot.sound` and `Classical.choice`. No placeholder,
new axiom or native decision procedure was used.

* `python3 -I -B check_cover.py` independently enumerates 256
  quaternion choices, 6,144 face products with 576 required
  corrections, 64 sign rephasings of a sample tree, 2,955 rational
  disk-factor inequalities and AP momentum counts at three sizes.
* `python3 -I -B check_words.py` builds filled wedges and acts with
  creators and removals on ordered slots, with two pairs of each
  chirality, a redundant complex paired frame and all allowed
  kernel counts in the fixture. It compares 1,344 words with (W2)
  and 420 sums with (S1), including vanishing vacuum and nonleading
  strata in both parities. It tests commuting-copy coefficients as
  polynomials, line signs and the odd extraction phase.
* `python3 -I -B scale_check.py` checks 431 neutral charges, 528
  adaptive transitions, 384 rational sums and 2,160 scale and
  degree cases. It includes the failure of joint payment from
  separate caps alone.

## Independent challenges inside this lane

The spectrum reviewer derived the momentum test and separately
checked the transfer, the disk argument and the marked induction.
The degree reviewer checked the momentum and smooth-support proof
against the original files, challenged the lift and pressure costs,
and checked the normalization. The Lean reviewer built the three
finite modules in isolation. The lead performed the direct exterior,
quaternion and disk tests and replayed the collected modules with
the immutable source checks.

The reviews found that a single periodic Haar-frame generator would
not define a consistent projective repair tag by right translation
alone. We supplied the vertex-sign normalization rule with the
explicit pre-fit condition. They also found that the input-difference
estimate at zero wave does not cover a fitted wave, and that an
exceptional-output bound alone does not estimate regular dependence
on a flagged input. Transfer §4 now separates all these terms.
The marked proof sums the parity multipliers before choosing $L$.
The pressure proof sums paired minors before any opposite-site count.
No independent argument was found removing H1–H2, producing the
seven missing flat inverses, or bounding the odd-sector Fourier
maximum by the required power in general. The failed trace and
pointwise comparisons are documented separately from the integrated
target in [susceptibility](susceptibility.md).
