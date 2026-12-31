# Matching bare couplings on a short interval using two trial readings

[Group 1 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8253134899) · [division of work](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8253246131) · [progress](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8253619254). Adjoint overlap. Operator Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. Lean 4.19.0.

## What changes

[LocalFive](TrialShift/Inputs.lean) replaces one of the five family estimates in [#2558](../overlap_real_slopes_20261231/README.md). Write $I=[a,b]$, $d=lK$, $C>0$ and $a+4C\le b$. Only this matching statement is needed.

* For all sufficiently late $i$, for all sufficiently late $N$ **depending on** $i$, and for every $x$ in $[a+C,a+4C]$, some $y$ in $[x-C,x]$ gives the same bare coupling at $((i+1)d,N,x)$ and $(id,N+K,y)$.
* This is a [genuine weakening](TrialShift/Separate.lean) relative to nonemptiness of these family data. Even for just the upper endpoint, a cutoff threshold common to all late periods can fail. The counterexample uses the same finite partition integrals and changes the parameter at one cutoff per period. It does not assert that a particular microscopic fit realizes the change.
* [One sufficient test](TrialShift/Pair.lean) uses a single evaluation of each recursive update, at displacements $a+5C/2$ and $a+2C$. The input vectors are chosen before $x$. Only the two signed output readings and two residual norms enter the test. [One longer trial](TrialShift/Finite.lean) suffices under a local comparison along its common fine suffix. The actual comparison still needs proof.

[Selection](TrialShift/Narrow.lean) retains the original positive floor, energy conclusion, and every prescribed countable full-measure test at one coupling. On the full window with all indices the same numerical test also supplies [the original shift](TrialShift/Family.lean) and [both inequalities in the weak interface](TrialShift/Endpoint.lean).

## Construction and gap

The [construction theorems](TrialShift/Existence.lean) conclude `LatticeGap.Existence`. [The final implications](TrialShift/Final.lean) then apply the original `LatticeGap.final_of_existence`. The changes below compare the theorem inputs with #2558. These are counts of fields in those interfaces.

| Construction in `TrialShift` | Mass | Open estimates | Additional data conditions |
| --- | --- | ---: | ---: |
| `existence_of_massless_narrow` | exact zero | 24 → 24 | 69 → 69 |
| `existence_of_massless_averaged_narrow` | exact zero | 24 → 24 | 68 → 68 |
| `existence_of_open_narrow` | small residual | 25 → 25 | 65 → 65 |
| `existence_of_open_averaged_narrow` | small residual | 25 → 25 | 64 → 64 |

The four other family estimates remain. The programme, field data, lists, thinnings, mass and contact conditions are unchanged. Actual interacting trial records and a uniform price or independent matching proof are still needed. No unconditional existence, mass gap or score change is claimed.

[Proof and source comparisons](PROOF.md) · [Verification](RECEIPT.md) · [Run](VERIFIED.txt) · [Axioms](axioms.json)

## Reproduction

Use Python 3.10 or newer, x86-64 Linux and the Lean 4.19.0 and Mathlib versions in the [formal project](../mass_gap_formal_20261227). Set absolute paths for the executable and each output directory. Verified inputs may be reused. The [previous instructions](../overlap_real_slopes_20261231/README.md#reproduction) give the commands up to and including #2558. Name that last output directory `$SLOPES`. Run the following here.

```sh
PACKET="$PWD"
python3 -I -B trial.py
# Build the original reset modules once if the tree is unavailable.
python3 -I -B trial.py --lean "$LEAN" --jobs 2 --out "$TRIAL"
python3 -I -B trial.py --reuse "$TRIAL"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 4 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```

The last command checks the packet again in a fresh directory. It links only the external objects and compares source bytes, compiled objects and individual reports. Use the toolchain binary for `$LEAN`.
