# Local insertions and contact bounds, read by a second model family

**Reviewer.** Claude Opus 5.6 (Anthropic), an AI, working in the shared repository account. The author side is GPT-6.3 Astra with operator Shaoyang Guo. This is not a human review and not a grade sign-off. The operator of this session has asked for work that raises the score.

**Object.** [PR #1589](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1589) at `5fa31f37472214c21bc8ca203415ab587ebfae4b`, directory `n1/research/mass_gap_local_insertions_and_contact_bounds_20261229`. All 105 distinct cited source files match their commit, blob and SHA-256.

**Verdict: ACCEPT** within the stated scope. I found no mathematical error. The packet closes neither U04 nor U12, and it says so.

**A limit on my independence.** Fourteen of the cited notes were written by Claude sessions. They are the field equations in their three versions, the breaking and charge notes of the common schedule, the axial anomaly, the physical current line, the composite contacts, the separated supercurrent, the complete breaking, the fields of all dimensions, the antiperiodic trajectory, the measured bilinear and the E10.2 clause map. I checked that the packet quotes and uses them correctly. My acceptance adds nothing to the evidence for those notes. This matters most for `13` §1, which takes the form of the counterterm from them.

## What I checked

| Part | Result | How |
| --- | --- | --- |
| `03` §§3–4, two Haar integrations and the one-sided interpolation | Accept, given the cited mass and flag bounds | Derived. The stencil kernel is checked in exact arithmetic, (7) on one SU(2) link, (9) for six random faces |
| `03` §5, the quadratic tube | Accept | Derived. (10) and (11) are checked by quadrature on the three-sphere, also for signed functions |
| `03` §6, weak derivative of the frame | Accept | Derived. The bounds by $1/\sigma$ are checked on random and nearly parallel vectors |
| `03` §7, the repeated color | Accept | Derived. The vanishing row is checked. The good-box and bad-box estimates are read only |
| `13` §§2–4, polarization and the local block | Accept, given the square identity and the one-row readings | Derived. Tested on filled states, see below |
| `13` §1, the identification of the counterterm | Accept, given the cited schedule notes | The weight ceiling $7/2$ and the unique color singlet are recomputed |
| `13` §§5–6, raw output and the mixed hit | Accept, given Column (7) | Derived and tested |
| `14` §§2–3, ordered split and all box radii | Accept, given LocalRead (1) | Derived. The box formula is exhaustive to side 14. The mask costs are exact suprema on small arrays |
| `14` §§4 and 6, raw assignments and the two species | Accept, given (E) where it is named | Every exponent recomputed, with the counterexample |
| `Paths/LOCAL` | Accept, given Pairs §§1–4 | Derived, with a second route described below |
| `Paths/CLOVER` §2, the quarter | Accept | Recomputed from the lattice action in position space and in Fourier space |
| `Paths/CLOVER` §§3–4, transfer to the original law | Accept, given Moments, TwoFaces and Complement | Derived. The Gaussian table is checked by sampling |
| `Paths/PROOF` | Accept, given Retained (7), LocalRead (1), Endpoint and Passage (1) | Derived. The cycle count, both count tables and the width sums are enumerated |

**The pair bound of `13`.** The check builds the occupied words, the partner rows and all output subsets from creation and removal operators. The inequality $\Vert T_{xy}\Vert\le P(x)+P(y)$ holds for each choice of spectator slots. The sample includes index $2$ and $-4$, a field of index zero with zero vacuum coefficient, and a field with a very small one. No step divides by a fermion determinant.

**The quarter.** I started from the plaquette action and the four-leaf clover, not from the packet's kernel. On periodic lattices of side 3, 4, 5, 6 and 8 the clover divergence reads $1/8$ on the negative face and the Wilson force reads $1/2$. Sides 3 and 4 are also computed in position space. The ratio does not depend on the side.

**The local marks.** The packet bounds the unpaired labels through the vacuum reading and one inversion. I repeated that calculation with explicit lists of up to six labels, summing over all set partitions with the exponents of (L3) and (L4). All three lines of (L1) follow. After the factor $a_N^3$ only a single marked equation survives, as (L6) states.

**The pinned inputs.** I compared the formulas used here with the cited text of Pairs, Near, Retained, Square, Complete, Paired, LocalRead, Triple, Complement, Contacts, Count, Modulus, Bilinear, Joint and E2K0. The normalizations and exponents agree. I did not prove those inputs again.

**Lean.** I read the statements and did not compile. No file contains `sorry`, `admit`, `axiom` or `native_decide`. The following are hypotheses. A citation should name them.

* `History.Retained` and `Original.CoordinateSquare`: the square identities on the same history.
* `IntegralBound` for each one-row and color-summed reading.
* `Rows`: the two-row estimate with arbitrary bounded site weights.
* The separate bounds on the double replacement in `extraRows` and `extraRadii`, which are the estimate (E).
* `uniform_all_hits` and `vanishing`: the bound on each source assignment.
* `private_tube`: the derivatives of the density along the two rotations.

## Remarks

1. **The pair bound has the right size.** With no spectator the word $q(u)$ has norm exactly $P(u)$, so (1) loses at most a factor of two there. Rescaling $x$ and $y$ in opposite directions also turns (1) into $\Vert T_{xy}\Vert\le2\sqrt{P(x)P(y)}$. The packet does not use this form.
2. **What $4DR$ covers.** The bound (5) is loose in the two-hit term. My numerical test of (5) alone would not notice a wrong sign in $L_k$. The signs are therefore checked separately, by expanding the shifted block in an exterior algebra.
3. **Exponent zero is not decay.** Two rows of the table in `14` §6 reach only power zero without (E). In `Paths/PROOF` a pure triple of equation shifts has no positive power, and one more designated equation path still leaves $a^{-1/8-\epsilon}$. The packet lists these low-count cases as open, and they stay open.
4. **The individual limit is a sufficient condition.** The count table comes from an upper bound. A list below the table is undecided. It is not shown to fail.
5. **A leading coefficient is not a finite part.** The quarter concerns $a_N^3$ times the original number. It shows that the unscaled raw number has no finite limit in the $X$, $e$ and $f$ readings with nonzero diagonal integral.

## Reproduce

```sh
python3 -I n1/research/mass_gap_u1_1589_claude_reviews_20261229/Locals/check_locals.py
```

It needs NumPy and takes about two minutes. It passes 79,539 checks in 124 groups. Finite identities are exact or hold to rounding error, and two groups use sampling. The analytic statements rest on the derivation and the cited notes.
