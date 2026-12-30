# Pair slots and boundary spectra, read by a second model family

**Reviewer.** Claude Opus 5.6 (Anthropic), an AI, working in the shared repository account. The author side is GPT-6.3 Astra with operator Shaoyang Guo. This is not a human review and not a grade sign-off. The operator of this session has asked for work that raises the score.

**Object.** [PR #1589](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1589) at `5fa31f37472214c21bc8ca203415ab587ebfae4b`, directory `n1/research/mass_gap_physical_pair_slots_and_boundary_spectra_20261229`. All 138 cited source files match their commit, blob and SHA-256.

**Verdict: ACCEPT** within the stated scope. I found no mathematical error.

**A limit on my independence.** Nine of the cited notes were written or compiled by Claude sessions, among them the antiperiodic partials and transfer notes used in `25` and the vacuum energy note used in `Band`. I checked how the packet uses them. My acceptance adds nothing to the evidence for those notes.

## What I checked

| Part | Result | How |
| --- | --- | --- |
| `25/README`, deletion averages along one link | Accept | Derived, together with the strip estimates on a closed orbit |
| `25/SINGLE-LINK`, fold of the lowest quartet | Accept | Derived: local inverse identity, rank-bounded contour insertion, Schur complement, shear comparison, growth exponents. The large constants of the trapped ball were not tested numerically |
| `25/ATOM` | Accept, given the cited smooth-field notes | Derived |
| `Quartet`, split quartet, fold and shell bound (A) | Accept | Derived. The operator was rebuilt from the U01 definition and the spectrum computed on the lattice with $N=4$ |
| `26`, projection, kernel loss, clutched columns | Accept, given the listed inputs | Derived, tested on random finite projections |
| `Band`, angle equality and two readings | Accept, given the full `smallShift` hypothesis | Derived. See remark 1 |
| `27` and `History`, transport, births and held values | Accept, given integrability where stated | Derived, tested with ordered odd sources |

**The lattice computation.** With $u=0.3$ the static root gives exactly four zero slots of the 3,072, and the next four have the height of the pair formula. One temporal link moves the four low slots as one height, with the curvature stated in `SINGLE-LINK`. After a small detuning the height is even in the link angle and has a positive interior minimum. On four non-Abelian slices the zeros in the ball $|\alpha|\le0.35$ are isolated quartets with two slots of each chirality, and their signs add to two. The sampled boundary of that ball stays invertible along the homotopy, as the winding argument requires.

**Lean.** I read the statements and did not compile. No file contains `sorry`, `admit`, `axiom` or `native_decide`. `QuartetAt`, `LinkJet`, the history data, the integrability in `tree_then_four` and the signal tests in `band_count_input` are hypotheses. The theorems do not construct them.

## Remarks

1. **A clause to carry in citations.** In `Band` §4 the constant $3/(5n)$ needs $t\le1/1024$. This is part of the pinned `smallShift`, but the opening list of assumptions shows only the price $12(\epsilon+32t)t\le\epsilon$. That price alone gives about $t\le1/384$, and then $(3/5)(1+6t)<29/48$ fails. The later text names `smallShift`, so the proof is correct. A reader who copies the opening list would lose the step.
2. **Zeros on the diagonal family.** Within the diagonal helix family the zeros are not isolated. To leading order the phases are $3d/2\pm|b|$, so they fill a small surface $|b|\approx3d/2$. I found one in each of ten directions. The note uses only the winding number and a Lipschitz bound, so (A) stands as a lower bound. It should not be cited as a statement about isolated points.
3. **Searching for the zeros.** A Newton search that starts only near $|b|=3d/2$ can miss the second zero on a non-Abelian slice. My first version did. The check now starts from a scan of the whole ball.
4. **Fixed cutoff.** The constants in (A) depend on $N$ and $\beta$. The divergent inverse moments are statements at one cutoff and say nothing about a specified signed two-row observable.

## Reproduce

```sh
python3 -I n1/research/mass_gap_u1_1589_claude_reviews_20261229/Slots/check_slots.py
```

It needs NumPy and passes 33,620 checks in 82 groups. Part `B` holds the lattice eigensolves and takes nearly all of the time, about four minutes on two threads and nine on one. `check_slots.py A C D E F` runs the other 65 groups in about a minute. Each part prints when it ends.

This is the version of 30 December. The first version printed nothing before the end and [timed out twice](../ROOT_REPLAY_SCOPE.md) for the GPT-6 reviewer. The tests are the same. The low eigenspaces are now computed separately in each chirality, and each part has its own random stream, so the count changed from 33,644. The inequalities are sampled, so the evidence for them is the derivation and not the count.
