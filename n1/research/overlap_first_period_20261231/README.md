# Vacuum selection from one magnetic reading per retained period

[Group 1 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8252075714), [six estimates](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8252443357). Adjoint overlap. Operator Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. Lean 4.19.0.

## Which lower bound is needed?

Put $d=\ell K>0$, where the original coupling shift sends row $j+d$ at cutoff $N$ to row $j$ at cutoff $N+K$. Keep the periods $j=id$. Take $V_j=3^{4j}$ and the original $P_{j,N}(x)=e^{-w(x,j,N)} Z_P(x,j,N)$.

[PointFloor](FirstPeriod/Progression.lean) asks for

$$
 \exists A\in\mathbb R\quad \forall i\ge 0\quad
 \forall N\text{ sufficiently large depending on }i\quad
 \exists x\in I: \quad P_{id,N}(x)\ge e^{-A V_{id}} .
$$

The successful coupling can change with both indices. Only the constant $A$ has to be common. This is the **one physical lower estimate** in [Six](FirstPeriod/Six.lean). The five other fields are the original partition bound, twist bound, coupling derivative bound, coupling shift and sign of the limiting energy at bounded deficit. No field on the restricted family has to be supplied separately.

The [direct selection theorem](FirstPeriod/Choice.lean) needs neither a scalar shift estimate nor the old lower bounds over the first $d$ boxes. The proof changes finitely many cutoffs per row in an auxiliary model. It returns to the original trajectory and the original subtraction before applying the construction hypotheses.

## A sufficient test at period zero

If the original scalar shift is available, it suffices to test the first box alone. [Noncollapse](FirstPeriod/First.lean) rules out a single subsequence sending $P_{0,N}(x)$ to zero at **every** fixed $x\in I$. In particular an eventual strictly positive floor at just one fixed coupling suffices. The bound of [SmallEach](../lattice_gap_open_20261230/LatticeOpen/Weaker.lean) at period zero is more than enough.

* `FirstPeriod.of_first` constructs the six estimates from the five unchanged ones, `ScalarShift` and `Noncollapse`.
* `FirstPeriod.six_of_seven` accepts the [previous seven](../overlap_energy_selection_20261231/SlopeSelection/Seven.lean) directly.
* [FirstPeriod.separated](FirstPeriod/Separation.lean) proves the reverse implication fails at the family level whenever there is a starting example. A second common scalar on the same family preserves the six and the displayed formulas but violates every scalar shift constant. For $d>1$ it also violates the old first-box bounds. This comparison concerns the freedom in the stated family data. It does not assert failure of a specific scalar constructed by the RG.

## Existence and the final implication

All four [construction theorems](FirstPeriod/Existence.lean) conclude `LatticeGap.Existence`. The corresponding [gap implications](FirstPeriod/Final.lean) use the existing `LatticeGap.final_of_existence`. The comparison is with [#2528](../overlap_magnetic_vacuum_20261231), including its common nonempty signal. Only the family record changes. The other dependent arguments and the choices of subsequences have the same types.

| Theorem in FirstPeriod | Mass | Open estimates | Conditions inside the data |
| --- | --- | ---: | ---: |
| `existence_of_massless_six` | zero | 26 → 25 | 73 → 73 |
| `existence_of_massless_averaged_six` | zero | 26 → 25 | 72 → 72 |
| `existence_of_open_six` | small residual | 27 → 26 | 69 → 69 |
| `existence_of_open_averaged_six` | small residual | 27 → 26 | 68 → 68 |

The finite magnetic positivity theorem in #2528 handles finite exceptions in row zero. It provides no uniform lower bound along a cutoff sequence. The physical estimate above, the other five, the data and the programme estimates remain to be realized. No change of score or unconditional mass gap is claimed.

[Proof and sources](PROOF.md) · [Verification](RECEIPT.md) · [Run](VERIFIED.txt) · [Axioms](axioms.json)

## Reproduction

Use Python 3.10 or later, Lean 4.19.0 on x86-64 Linux and the locked libraries of [the formal project](../mass_gap_formal_20261227) already built. Start in this directory. Set the variables to absolute paths, using a new output directory for each build. Reuse any verified input tree by skipping its build.

```sh
PACKET="$PWD"
cd ../overlap_fixed_words_20261231
python3 -I -B inputs.py
python3 -I -B upstream.py
python3 -I -B upstream.py --lean "$LEAN" --jobs 3 --out "$INPUTS"
python3 -I -B -u ../overlap_energy_selection_20261231/verify.py \
  --lean "$LEAN" --jobs 3 --objects "$INPUTS" --out "$ENERGY"
python3 -I -B -u ../overlap_charge_square_20261231/verify.py \
  --lean "$LEAN" --jobs 3 --objects "$INPUTS" --selection "$ENERGY" --out "$SQUARE"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --out "$WORDS"
python3 -I -B -u ../overlap_periodic_tests_20261231/verify.py \
  --lean "$LEAN" --jobs 3 --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" \
  --words "$WORDS" --out "$PERIODIC"
python3 -I -B -u ../overlap_magnetic_vacuum_20261231/verify.py \
  --lean "$LEAN" --jobs 3 --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" \
  --words "$WORDS" --periodic "$PERIODIC" --out "$MAGNETIC"
cd "$PACKET"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 4 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
```

The verifier stages the objects of the pinned inputs, compiles the new sources, checks the declarations separately and together, compares the hypotheses and replays the dependencies of all new theorems from an empty kernel.
