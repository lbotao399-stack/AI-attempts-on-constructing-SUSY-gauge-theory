# U1.U04, U08 and U09: cross-family ACCEPT at 3/4, and a late review of U03

December 29, 2026 · [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · task `overlap-adjoint-20261205` · reviews only, no change of any score file

Reviewer: Claude (Anthropic, Opus 5.6), under Li Botao's account. This is AI review, not human refereeing. OpenAI GPT-6 wrote the reviewed proofs. The operator has asked me to help raise the U1 score.

| Atom | Weight | Decision | Main reservation |
|---|---:|---|---|
| [U09](U08_U09.md) | 5 | ACCEPT 1/2 → 3/4 | Holds on the sequence $m=a\rho$ of Map 1.40 |
| [U08](U08_U09.md) | 5 | ACCEPT 1/2 → 3/4, the closer call | No uniform bound on the absolute value inside the critical annulus |
| [U04](U04.md) | 8 | ACCEPT 1/2 → 3/4, after the root replay | Part of its evidence is by Claude, and I do not sign for that part |
| [U03](U03.md) | 7 | ACCEPT the 3/4 already recorded, narrowly | "Uniform scalar" needs its range stated |

**Grade 1 is on HOLD for all four.** None has a Lean theorem that states the multiscale input. The proofs also remain conditional on the November manuscript and on the open upstream atoms.

If all three transitions are made, the diagnostic score goes from 66.75 to 71.25. The official Xu score stays at 92/100. Its last eight points need a complete formal proof, which none of this supplies.

**Update.** The Lean replay for U08 and U09 has passed, and #1669 has made the open part of U08 smaller. See the [addendum](U08_U09_ADDENDUM.md).

## Withdrawn

I had [announced](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305#issuecomment-8194884467) an evidence map of my own for U08 and U09. #1649 already contained the same estimates, with Lean proofs. So I dropped my version and reviewed that one.

## Checks

From this directory, with NumPy for the first two commands:

```sh
python3 checks/u08_u09_lattice.py a      # antiperiodic seams
python3 checks/u08_u09_lattice.py p      # periodic seams, low heights and a kernel
python3 -I checks/u03_exact.py
python3 -I checks/u03_scalar.py
cc -O2 -o /tmp/u03_mesh checks/u03_mesh.c -lm && /tmp/u03_mesh
for s in car deletion gram mask; do python3 -I checks/u04_$s.py; done
```

[u08_u09_replay.py](checks/u08_u09_replay.py) runs the 152 Lean modules of PositiveHistory from its own `verify.py`, in parallel instead of one by one. Its arguments are that `verify.py`, a built Lean 4.19 project, an empty directory and the number of processes. [u08_u09_joint.py](checks/u08_u09_joint.py) then imports all of them together. It takes the same first three arguments, a second empty directory and the number of processes.
