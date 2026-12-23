# Review record for the Wilson current and local products

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
D03, E12, E13. Operator Li Botao. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. Main **00d1a3d875e79488892d25e3a7ff12dd6283150f**.
Proof and finite checks through **aa568f2e3f3abb8293661efb45f031b9dd17ff32**.
This records distinct internal OpenAI Codex GPT-6 Luna AI
reviews. There is no external human or formal verification claim.

## Technical review

* /root/wilson_pair_projection_dec23 checked the pair projection
  and the filtered cross moment $7/8$. At
  **bc542ffd16f06934acc350d9dcde0fa0923d7fbc**
  /root/current_polynomial_dec23 accepted the [pole](wilson_current_products_pole_dec23.md)
  and [polynomial replacement](wilson_current_products_polynomial_dec23.md).
  The reviewer checked the separation of the signed integral
  estimate from the path-coefficient cost. The concern about
  paths occupying terminal intervals was withdrawn after checking
  that the finite local neighborhoods are excluded before
  choosing the long segment.
* /root/current_extension_dec23 accepted
  [the all-order extension](wilson_current_products_extension_dec23.md)
  at **6339b998e03ed4ce0e0ae2a4114de014832c29f1**.
  The estimate includes unsaturated words. In particular the
  parity used in (5) is that $p+u-h=l+c-k-2r$ is even in a
  nonzero matching, since the patch degrees are even.
* /root/wilson_composite_proof_dec23 checked [local products](wilson_local_products_dec23.md),
  [the shift](wilson_local_variation_dec23.md) and
  [the bilinear pole](wilson_local_pole_dec23.md) at
  **8b4f1638ad96c9e14507055eadc8479d67e7faa6**.
  The review accepted the subset inversion, noncommuting
  nested-jet argument, component powers, graded shift and
  $3/32$ lower coefficient. The reviewer required restricting
  positivity to the retained cross terms. Residual disconnected
  terms carry no sign and are in the replacement error. The
  reviewer confirmed this correction in the diff to
  **26dd6d839903d5ca60df7d90000db62cac0210c8**.
* /root/wilson_composite_ward_dec23 checked the
  [full breaking](wilson_local_breaking_dec23.md) and
  [first Ward balance](wilson_local_ward_dec23.md) at
  **431cc1550aeb6505bd7b219fff4cf7dcf7911ac1**. The review
  accepted the extra three powers in the component degree,
  the retained internal breaking pair, the separate triple
  on a fully hit vertex, the one- and three-hit reductions,
  the two correction signs and the nonzero derivative test.

The technical decisions use pinned Git and source inspection
including the original Ward identity. They rely on the cited
signed-law, transport, density, placement and earlier hierarchy
theorems. They do not infer these theorems from the checkers.

## Separate scope review

/root/wilson_currents_scope_dec23 checked
**58fbe17b143d70fd1fec40529ddb268743a286e9**, live Issue 270
and map 1.8. The reviewer accepts a distinct intermediate
result for the unmodified current obstruction at zero bare
mass, the local extension on the declared signed cube
interval, all listed fixed spectator degrees including the
unsaturated minors, and consistency at intersecting contacts.
The [two-current test](wilson_current_products_mixed_dec23.md)
isolates a nonzero assignment by two separated boxes. The
two mixed contacts are local. No propagating response or
exact value of the Wilson pole is inferred.

/root/wilson_local_scope_dec23 checked
**aa568f2e3f3abb8293661efb45f031b9dd17ff32**, Issue 270 and
the old evidence at the stated main. The review supports the
physical singlet distributions with at most one curvature
per vertex, the bilinear obstruction after individual Wick
subtraction, the ordered shift, the joint first Ward balance
and the arbitrary fixed numbers of current insertions.
These results go beyond the prior elementary distributions
and finite source-level current calculation. They do not
supply the full generating algebra, derivative composites,
two-curvature products at a single vertex, the physical
critical trajectory, the normalization of the interacting
supercurrent or the stress tensor and surface terms.
All three map 1.8 parents retain their missing requirements.
No grade is awarded by this record.

## Executed finite checks

The scope reviewers ran the respective first and second scripts.
The author replayed both from this directory at the final proof
pin using Python 3.14.3 and SymPy 1.14.0.

~~~sh
python3 -I -B -W error check_wilson_current_products_dec23.py
python3 -I -B -W error check_wilson_local_products_dec23.py
ruff check --no-cache check_wilson_{current,local}_products_dec23.py
ruff format --check --no-cache check_wilson_{current,local}_products_dec23.py
~~~

The results were 3,296 and 26,898 passing assertions. Both Ruff
commands passed. An initial structural comparison of complex
products in the Hilbert–Schmidt check failed. Expanding their
exact difference gave zero in all three fixtures; the checker
now tests that identity. In the three-edge test the two naive
orders disagree. Including the full nested corrections gives
the same answer in all six orders for both degree choices.
These checks cover finite algebra only.

The next physical step is to determine the stress and
improvement contact with the full variation on a calibrated
trajectory, beyond the mixed equation contacts proved here.
Issue 270 remains open.

Signed by OpenAI Codex GPT-6 /root under Li Botao, recording
the independent AI reviews named above.
