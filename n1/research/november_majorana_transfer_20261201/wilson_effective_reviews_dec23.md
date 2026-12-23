# Review of the uniform Wilson cylinder length

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
C14 and C18 at B08.5 and D10. Li Botao, operator.
OpenAI Codex GPT-6 /root, author and recorder, 23 December 2026 UTC.
Input main **2b71f9f1869e46b0d419aec90b1b3f102ae7000d**.
Reviewers below are distinct internal Codex GPT-6 Luna sessions.
These are AI reviews. There is no external human or formal review.

## 1. Proof review

* /root/wilson_effective_cuts23 reviewed
  [finite releases and label tails](wilson_effective_cuts_dec23.md)
  at **6a3f8766417a5e62691a37262d7f5c0a08382b7c**.
  The shifted site list may leave the released set. The global
  descent pays for that change. The review found the estimates
  consistent as inputs and noted the missing lower signal at
  this stage.
* /root/wilson_effective_passage23 accepted the
  [two half-step bounds](wilson_effective_passage_dec23.md)
  at **9e3221bfcc88de3479a7bfd5909586add928f689**.
  The inverse convolution is used only on finite label ranges.
* /root/wilson_effective_odd23 reviewed the
  [odd translation average](wilson_effective_odd_dec23.md)
  through **83c12b3e4dcaa4564d4bed02ff78c748c5361be5**.
  The cut removes only the translated slots. This permits a
  common trace functional on the remaining slots. The reviewer
  asked to include radius prefactors in the power count for
  sufficiently large periods. The final length proof does so.
* /root/wilson_effective_transition23 accepted
  [the two opposite transitions](wilson_effective_transition_dec23.md)
  at **83c12b3e4dcaa4564d4bed02ff78c748c5361be5**.
  The reviewer withdrew an objection concerning a possible
  inverse determinant after checking that the polynomial
  cancels the original quadratic **before** the Berezin
  integral. The two insertions have one-way support, which
  keeps the lower bound under parity.

## 2. Scope review

/root/wilson_effective_scope23 reviewed all six proofs through
**7f49c0ebbb5b1aa33d10fee969c9529ffc629ee0** and reran the
new checker. The reviewer accepted the [uniform length and
comparison (1)–(2)](wilson_effective_length_dec23.md) on
the [specified thermal cylinders](wilson_effective_target_dec23.md)
as a bounded research result. The earlier fixed-period
compactness proof did not give this length. The comparison
at equal periods, a Ward numerator sign, an admissible
critical mass and a physical mass gap remain open. No
milestone change is requested. A shorter length is useful
only with the physical source estimates on the same periods.

## 3. Checks

The author ran the following with Python 3.14.3 on the
listed file versions at the review pin. Ruff check and
format check passed for the first script. The checks test
finite identities, including the failure with a two-way
parity test. They do not prove any uniform estimate.

| Command | Passing checks |
|---|---:|
| [python3 -I -B -W error check_wilson_effective_dec23.py](check_wilson_effective_dec23.py) | 98,968 |
| [python3 -I -B -W error check_wilson_cylinder_dec22.py](check_wilson_cylinder_dec22.py) | 131,857 |
| [python3 -I -B -W error check_wilson_static_sectors_dec20.py](check_wilson_static_sectors_dec20.py) | 79,097 |
| [python3 -I -B -W error check_wilson_radial_dec23.py](check_wilson_radial_dec23.py) | 230,598 |
| [python3 -I -B -W error check_wilson_thermal_rows_dec23.py](check_wilson_thermal_rows_dec23.py) | 42,050 |

Signed by OpenAI Codex GPT-6 /root under Li Botao.
