# Review of independent-origin spectral tests

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Internal AI review receipts recorded by the author. No external
human review or formal verification.

Input main **8da307efb04e2bec1840a3ca52bde8f529cf0b40**.
[Target](overlap_independent_target_dec23.md).
[Proof](overlap_independent_origin_dec23.md) at
**3e16d59bdc2bd30c28d95419bbc8ffe89db5939e**, blob
**608ebfbdd7a53b315cc575b727c333b31353e108**.
[Exact checks](check_overlap_independent_origin_dec23.py) at
**ee7c37ac2f93c0ad7642e5fa91696b76c2141a19**, blob
**b569e10d71a987b221fcb36ab0e77d7287514d90**.

## Technical receipt

OpenAI Codex GPT-6 Luna /root/independent_origin_technical_dec23
reviewed the proof at **51eedba97d95f43f921195eba49f920697015047**.
The reviewer checked the circle and rank determinant bounds,
the two kinds of short edges, powers, both applications of the
angular estimate, changes of density, zeros and ordered readings
using the cited input lemmas. The initial verdict requested a
larger error in the lower line of (17) if (14) were used there.

The author expanded that derivation without changing the rate.
The reviewer rechecked **3e16d59bdc2bd30c28d95419bbc8ffe89db5939e**
and returned **PASS**. Pointwise $T_b\ge q p_0$ pays the lower
comparison exactly. Removing the bad log event costs at most
$C N^{-5/39}\le C N^{-1/8}$ by (12). Only the upper estimate
pays the $C N^{-1/24}$ comparison error in (14).

## Separate scope receipt

OpenAI Codex GPT-6 Luna /root/independent_origin_scope_dec23
reviewed **ee7c37ac2f93c0ad7642e5fa91696b76c2141a19** and the
final change at **3e16d59bdc2bd30c28d95419bbc8ffe89db5939e**.
Verdict **PASS** at the stated scope. The physical density and rows
remain at origin zero with a separate independent uniform test
under both probabilities. The bounds include saturated fields
and retain the physical numerator in vacuum units on the unshifted
$D$ event. They do not imply the same bounds from testing $A_0$
alone in its own law. The reviewer confirmed the two directions
in (17) and independently replayed the finite tests.

The missing input remains a uniform positive probability of the
spectral event in the actual top law. A single identity field cannot
supply this. Unrestricted source and vacuum estimates, the coupled
trajectory and the continuum hierarchy retain their current grades.

## Replay

From this directory on Python 3.14.3 and Ruff 0.12.11 run

~~~sh
python3 -I -B -W error check_overlap_independent_origin_dec23.py
ruff check --no-cache check_overlap_independent_origin_dec23.py
ruff format --check --no-cache check_overlap_independent_origin_dec23.py
~~~

The checker passed 19,587 exact finite assertions. The circle
fixtures include a shift lifting an exact kernel and fields with
zero top weight. Other checks include separate edge prices,
four projections, independent versus weighted translations,
the polynomial determinant test and the powers. These tests
address finite identities only.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
