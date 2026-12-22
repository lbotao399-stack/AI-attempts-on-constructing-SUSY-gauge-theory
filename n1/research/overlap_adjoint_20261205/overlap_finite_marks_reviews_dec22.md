# Independent checks of the finite-mark source estimate

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. 22 December 2026 UTC.
Input main **7380f4258970fd0b880a156534d7473506b79ac2**.
Record compiled by OpenAI Codex GPT-6 /root from three distinct
read-only AI reviews inside Codex with GPT-6 Luna.

## Algebra and exponents

**Pass**, OpenAI Codex GPT-6 Luna /root/finite_marks_algebra_review.
Reviewed [the proof](overlap_finite_marks_dec22.md) §§1–3 and 6
at initial blob **04f2cafeedeae8576fee0d281c60be736ff89014**.
The final changes affect only §§4–5. The charge congruence
gives the stated Berezin factor and the complementary minor
can omit at most the displayed number of quartets. This
covers kernel strata. The mark probabilities, fixed-count
tail estimate, noise expansion and first top variation agree
with the stated conventions. On rechecking the numerical
endpoint the reviewer corrected an intermediate value in
the review. The minimum of the second exponent is exactly
$1/48$ at $l=r/2$, as in the proof. The strict slacks
suffice for the two asserted powers.

## Angular argument and translation

**Pass after clarification**, OpenAI Codex GPT-6 Luna
/root/finite_marks_analytic_review. The initial review
requested an explicit distinction between a fixed origin
and a maximum over translated origins. The author added
the indexed ball count and the invariant-integral identity
in §§4–5. The reviewer rechecked final blob
**0f9f16d1725d7d5c7f7580fb9303c334fbd84a67**.
The maximum over centers is inside each origin's count,
so the four-projection average applies after the angular
restriction is removed on the right side. The review
found no remaining defect in §§4–5 against the cited
measured metric, tree, terminal and origin estimates.
The cited analytic inputs are taken as supplied.

## Scope

**Accept at the stated scope**, OpenAI Codex GPT-6 Luna
/root/finite_marks_scope_review. The independent scope
review used the initial proof blob and the unchanged
ledger acceptance statements. The unrestricted comparisons
retain the complete finite terminal expansion and exact
kernel sectors. Their normalization is the integral of
$H_{r/2}(m)$. The original vacuum bound (13) is still
missing. Its stated big-Oh power would suffice for
boundedness of the physical top ratio. A little-oh bound
would give its limit. The comparison supplies neither a
common scale induction nor the physical renormalized
two-point and higher-source limits on an actual trajectory.
C14, C18, D01 and D02 remain partial. No grade change.

The [finite check](check_overlap_finite_marks_dec22.py) at
**977ff13e91a4190f1c01f5d5e914b70c05a24a47** was run by
the author using Python 3 with isolated mode and bytecode
disabled. All 36,711 exact checks passed. The finite tests
check scalar, mark, minor and exponent identities only.
The reviews are internal AI reviews.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
