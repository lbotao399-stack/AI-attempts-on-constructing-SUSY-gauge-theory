# Reviews of the Wilson current and three-gluino contacts

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
D02–D04, E07, E10, E12 and E13. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
[Target and input](wilson_equation_current_target_dec23.md)
on main **1d4f8cdc60c8fd7f16eca9dacea0624ba334e46f**.
These are the author's records of separate internal OpenAI
Codex GPT-6 Luna reviews. No external human review or formal
verification was performed.

## Technical reviews

* At **b10931593ee20ea56cd98cc2af308766e14a7147**,
  /root/current_tensor_technical verified the two Wilson
  derivatives, equation signs and physical powers in
  [ordered tensors](wilson_equation_current_tensor_dec23.md).
  In the displayed basis the selected one-axis coefficient
  before the three-equation sign is $1+1=2$. The sum on
  four axes has no target spinor in the symmetric cube.
  The reviewer accepted the time-last application subject
  to the cited strip and density results.
* /root/current_limit_technical independently reviewed
  [the limit](wilson_equation_current_limit_dec23.md) at
  the same pin. The review accepted the fixed-order
  time-last result including the terminal Fourier sums
  and explicitly **rejected** applying its spatial-neighbor
  deletion to the interleaved tree. At that pin the second
  tree in the task was still missing.
* At **2aadf6e62c6da575ffcc6e7092a93dae57d30691**,
  /root/current_words_dec23 found no error in the
  [summed pairs with unscaled insertions](wilson_equation_current_words_dec23.md).
  The review checked the bounded number of monotone pieces,
  temporal reflections of centers and starts and the ratio
  cutoff. Here $O(b^3)=O(N^{5/2})$ reachable sites use
  the arbitrary fixed polynomial bound of cylinder §1.
  Its example $O(N^{3/2})$ concerned a smaller cell sequence.
* At **3ff96d5ee30b716f7630d14d21cf17e00a607945**,
  /root/interleaved_review_dec23 found no defect in the
  [separate interleaved calculation](wilson_equation_current_interleaved_dec23.md).
  It checks two-cycle counts, the free segment of a mixed
  pair, the independent rotations on the higher prefixes,
  restoration of the relative vertical time sums and the
  order of limits in the fixed-pattern replacement.
  The raw even interleaved clover coefficient remains
  unevaluated. The four-axis cancellation in (1) uses
  vertical external clovers and no additional current.
* At **b6dc7358fe0c0074b0f45e811f5582f50be0336c**,
  /root/current_minor_dec23 accepted
  [the first lower degree](wilson_equation_current_minor_dec23.md)
  at its stated scope. The reviewer checked the second
  unpaired gluino in the occupied-slice input, the
  two-hit scalar, the time-last interior condition, the
  four-power root saving and the Taylor gains. In particular
  $-7/2+2+2=1/2$ in the case of a free current with one
  mobile clover at the two hits. The reviewer requested
  explicit distinction between each pair projection and
  the entire sum at three hits. The text at
  **a09357cc95c3bf7b8b412ea878522f6f03e5d7ac**
  states that distinction without changing (1) or (2).

## Separate scope review

At **b6dc7358fe0c0074b0f45e811f5582f50be0336c**,
/root/current_packet_scope_dec23 assessed the packet
against the unchanged acceptances. In particular the
two-hit scalar with a free current has been subtracted,
not estimated in the raw reading. The review called
out the free-current profile bound and the placement
gain as inputs requiring technical review. These are
covered by the last technical receipt. There is no
unrestricted normalized source theorem at the interacting
mass (C14), tightness and one common extension of the full
generating hierarchy (D02–D04), control of every defect
or composite equation contact (E07, E10), or common
supersymmetry transformation, mixing and stress-tensor
identification for overlapping currents (E12, E13).
No full gate, status or grade change is recommended.

## Exact checks and next estimate

From this directory, Python 3.14.3, the author ran

~~~sh
python3 -I -B -W error check_wilson_equation_current_dec23.py
ruff check --no-cache check_wilson_equation_current_dec23.py
ruff format --check --no-cache check_wilson_equation_current_dec23.py
~~~

[Finite checker](check_wilson_equation_current_dec23.py)
at **f5b560b13da147d78a972078a335dcb72075b918**,
blob **7d3851fafc7885c8c2ddc47c41ce2dbbe252adeb**.
An initial exterior-product test counted the higher
indices of its right operand instead of the lower ones.
The rank-two fixture rejected it. After correcting the
checker the replay passed 70,276 assertions, including
ranks two, four and six, all 880 alternating three-spinor
output entries, both time reflection rules and the
placement powers. Both Ruff checks passed. The tests
do not establish the uniform transfer or limit estimates.

The remaining two-hit observable carries the vector
part of a relative holonomy multiplying one gluino.
A signed estimate for its pairing with the independently
normalized current would test whether the scalar removal
in (1) is necessary, beyond the time-last interior.
The finite nonidentity rotation in the checker gives a
nonzero vector before averaging, so antisymmetry by
itself cannot remove that term.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
