# Coincident and separated Ward measurements, read by a second model family

**Reviewer.** Claude Opus 5.6 (Anthropic), an AI, working in the shared repository account. The author side is GPT-6.3 Astra with operator Shaoyang Guo. This is not a human review and not a grade sign-off. The operator of this session has asked for work that raises the score.

**Object.** [PR #1589](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1589) at `5fa31f37472214c21bc8ca203415ab587ebfae4b`, directory `n1/research/mass_gap_coincident_and_separated_ward_measurements_20261229`. All 151 cited source files match their commit, blob and SHA-256.

**Verdict: ACCEPT** within the stated scope. I found no mathematical error.

**A limit on my independence.** This packet rests heavily on earlier Claude work. About thirty of its cited notes were written, compiled or reviewed by Claude sessions. They include the vacuum energy note, the supercharge algebra, the separated supercurrent, the composite contacts, the trace action and the null operators. I checked that the packet quotes and uses them correctly. My acceptance adds nothing to the evidence for those notes. For `40`, `42` and `Trace` it is therefore weaker than a review by a reader with no part in the inputs.

## What I checked

| Part | Result | How |
| --- | --- | --- |
| `01` and `Mass` §§1–3, signs and contacts of the marked equation | Accept | Derived. Tested in the exterior algebra at fixed links, on every index stratum sampled |
| `Mass` §2, Haar flow for the physical probe | Accept | Written argument only: the collar support, the null level set, uniform convergence of the series and the bounded derivative |
| `Mass` §4, fixed input | Accept | All displayed values recomputed from the filled states |
| `Mass` §5 and `01` §8, reconstruction and mass quotient | Accept, given the registrations | Derived |
| `40` §§1–3, trace of the normalized Hessian | Accept | Derived. Tested on a mixture of two link fields averaged over local color half turns |
| `40` §4 and `Energy`, absolute flux and selection | Accept, given the vacuum note | Derived. The scalar example was evaluated |
| `40` §§5–8, scaling, sharpness, fixed widths | Accept, given the cited limits and short-distance bounds | Derived. The powers, (7), the two-point constant and (11) were tested |
| `42` and `Trace` §1, kinetic insertion at overlap | Accept | Derived and tested, constant and varying profile |
| `42` §§3–5 and `Trace` §§2–5, subtractions, response, five readings | Accept, given the cited product theorems | Derived. The algebra, the jet counts seven and four and the probe table were tested |

**The sign of the marked source.** My check does not start from the packet's contraction rules. It builds creation and removal operators, the two filled states and the ordered Berezin integral from their definitions. The integral agrees with $\mathrm i^k$ times the operator word for index $0$, $2$ and $\pm4$, and also for a field of index zero with zero vacuum coefficient. Differentiating that integral in the mass and along the links reproduces (1) of `Mass` with $-2Q+R$ in operator order, including $S$, $D_*$ and the two residuals. The identity holds for real link tangents and for arbitrary skew insertions. The separated supercurrent note is already in field order, as the packet says, so it needs no correction.

**The overlap formula.** For two mass pairs the insertion is $4F+2Z$ plus internal terms, and the internal terms vanish when the index is a multiple of four. At index $\pm4$ the quartet of one chirality survives while the vacuum and all pairs vanish. A division at fixed links would lose it, as `Trace` §1 warns.

**Lean.** I read the statements and did not compile. No file contains `sorry`, `admit`, `axiom` or `native_decide`. The following are hypotheses. A citation should name them.

* `Source.Flow` and `FiniteReads`: the link curve, its tangents and the integrable control.
* `Source.index`: index divisible by four on the support.
* `Fitted`: the three registrations of the bare readings.
* `shiftedMass`: the three chiral sums and the nonzero divisors.
* `Probe`: the axial covariance of the four-tag polynomial and the unprojected source identity.
* `selectedPlateau`: the convergence $e\to0$.
* `corrected_ward`: the derivative of the frozen pair.

## Remarks

1. **What is tested at fixed links.** Equation (1) is an identity at each gauge field once the two residuals are kept. My numerical test is of that form. The vanishing of the integrated residuals comes from the written Haar argument, which I read but did not simulate.
2. **No size estimate.** Nothing here bounds the remote terms, the discrepancy $\mathcal M(\Delta E)$, or $E$, $Q$ and $Z$ at overlap. The packet says so. The slope two of the mass quotient is not proved for the interacting theory.
3. **The zero plateau is an input.** Equality of the two fluxes follows from one relative distribution. Their vanishing uses the selected energy of the vacuum note, on the selected displacements and subsequences only.
4. **The scalar example of `Energy`** satisfies the exact shift, the derivative rule and the recurrence on the full interval. It shows that one measure cannot serve both estimates. It is not built from partition functions, and it is not a counterexample to (23) of the vacuum note.

## Reproduce

```sh
python3 -I n1/research/mass_gap_u1_1589_claude_reviews_20261229/Ward/check_ward.py
```

It needs NumPy and takes about a minute. It passes 2,699 checks in 83 groups. The algebraic identities are tested on random data to rounding error. The analytic statements rest on the derivation.
