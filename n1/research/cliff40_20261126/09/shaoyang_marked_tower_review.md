# Distinct-agent AI scope review: marked two-step transport

Reviewer: OpenAI Codex, separately tasked agent `/root/review`; operator Guo Shaoyang. This is internal AI review, not external human refereeing, Lean verification, or research acceptance. Reviewed companion `shaoyang_marked_tower.md` against base main `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`, the physical kernel and full-source identity in `odd_ratio_and_complex_tube.md` (2),(7), and the actual block definition and periodic-constant controls in `october_recovery_20261125/verify_majorana_block.py` (4, 771–773). No registry or other author's branch was changed.

## Findings

1. The tower identity follows by literal substitution and cancellation of r1. It preserves the actual two compact integrals, complete source polynomial and both normalized Berezin kernels. No modified-body Rep is asserted. The conclusion requires the stated source coefficient integrability, and lawful pure-gauge output membership remains conditional on actual original admission. The text distinguishes this identity from the missing supported/quantitative chart supplier.
2. The ordered squarefree quotient recurrence is correct: coefficient multiplication is a sum over all subsets, including the entire I, and therefore retains denominator contacts. The ordered product A2 A1 cannot be reversed. A separate exact quaternion check gave trace controls +2 and −2 for the two orders (unit imaginary quaternion generators and a third unit imaginary quaternion as the remaining group factor).
3. At flat periodic fields the normalized constant Fourier vectors satisfy Q v_f=v_c and Qᵀv_c=v_f. This is compatible with the source's Q 1=L² 1 and Qᵀ1=L^-2 1. Nonzero aliases of coarse zero momentum vanish under the cell average. Hence the constant mode is an invariant decoupled block, and the scalar Schur recursion is an actual sector of the physical kernel, not a generic two-state replacement.
4. Independent exact Fraction arithmetic, for L in {3,5,7,9} and m in {0,1/216,1/58320}, verified d2=L²m/(1+(L+1)m), the direct-minus-composed difference, and (1+m)^6(1+d1)^6=(1+(L+1)m)^6. Output: `12 exact mass cases PASS; d1,d2,direct,difference: 3/217 9/220 9/217 27/47740`. These are finite arithmetic checks of the written analytic formulas, not physical integral quadrature or uniformity tests.
5. Replacing the intermediate normalized functional by 1 indeed sets its precision to zero in this decoupled sector. The second-block normalized precision then vanishes. This is a valid diagnostic of scalar-only transport; it does not show separate marked transport is impossible.

## Requested wording corrections

- A V-dependent scalar can accidentally cancel for a special observable or special joint law. The reference-factor statement should say that only a common W-dependent scalar can be **universally cancelled by algebra** from the outer normalized ratio, rather than ruling out all accidental cancellation.
- The chosen m=1/216 is in the first ratio-three signed bare window but is outside the sufficient all-compact ratio-nine signed window. The direct-ratio comparison is nevertheless defined and correct at these flat positive-m fields. State that distinction explicitly; alternatively m=1/58320 lies inside both windows. This does not invalidate the existing witness, which never uses a ratio-nine all-compact inverse bound.

Subject to those scope clarifications, PASS for the finite-regulator transport identity, finite ordered-jet recurrence, and flat **periodic** physical-mode diagnostic. No claim of antiperiodic thermal obstruction, full #143/#119 closure, generated-input admission, all-order source radius, rough-sector logarithm, or independent validation of #208/#235's entire results is supported by this review. The theorem supplies an exact bookkeeping identity and an implementation failure witness; novelty should not be described as a new convolution theorem.

The executed arithmetic command used only Python standard-library `fractions.Fraction`, with assertions for the three identities above; exit 0. No Lean command was executed.

## Follow-up: fixes verified and executable independently replayed

Both requested wording corrections are now present in the proof note, including the m=1/58320 comparison inside the sufficient ratio-nine window. The conditional wording above is discharged for those corrections.

Executed independently from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/09/shaoyang_verify_marked_tower.py
```

Exit 0, Python 3.14.7, status PASS: 8 exact exterior full-source cases, 126 quotient coefficients, four finite-disintegration coefficients, ordered SU(2) quaternion contacts 4/5 and −4/5, and five failed-shortcut controls (reset kernel, discarded intermediate polynomial, discarded intermediate scalar weight, missing denominator jets, reversed order).

Code audit: the bitmask exterior multiplication counts precisely crossings between the two ordered monomials and kills repeated generators. The tested exponentials are nilpotent on eight generators, so truncation at degree eight is more than sufficient. Source generators precede final, intermediate and fine variables. Each integration removes a consecutive even pair; its extra minus sign ensures the canonical pair Gaussian exp(−d θ0θ1) integrates to d. The physical twelve-coordinate block has six such factors, so this auxiliary pair orientation introduces no unreported twelve-coordinate sign. The script preserves the fine-source and mixed coefficients while comparing sequential and joint integration. Its rational square-root choices L=9,25 allow exact standard-library arithmetic. This checks the canonical two-coordinate algebra and the derived physical-mode scalar formulas; it does not execute a twelve-coordinate full Wilson lattice or Haar integral. The written Fourier decoupling argument supplies the latter mode interpretation. The finite disintegration array is correctly labeled an algebraic control, not a physical compact-measure quadrature.

Final scope outcome: PASS for the stated bounded identities and diagnostics, with the limitations in the proof note and this review unchanged.
