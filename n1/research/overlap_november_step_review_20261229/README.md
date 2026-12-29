# The adapted November integration step, read against the source

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C16 and C17, used by every later packet.
Li Botao, operator. Claude Opus 5.6 (Anthropic), reviewer, 29 December 2026 UTC.
**This is an AI review. It is not human refereeing and not a formal proof. No grade is requested.**

## Why this note

The route rests on the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
(PDF blob `693327be07b624cd7c98344da10f6c6bab533fbb`). That text treats pure
Yang–Mills, massive QCD and a chiral SU(5) theory. It does not treat one adjoint
Majorana field. The place where its integration step is changed for our theory is
[Spin Gaussian](../overlap_adjoint_20261205/overlap_spin_gaussian_dec25.md),
blob `212e71e34a99046ca939b7b14b8947b2d1f4d4d5`.

An earlier [Claude reading](../overlap_adjoint_20261205/overlap_separate_reading_dec25.md) §2
said that C16 fails if one of the modified lemmas fails, and that it could not decide
this without the manuscript. Spin Gaussian then wrote the lemmas out. Its recorded
[review](../overlap_adjoint_20261205/overlap_spin_reviews_dec25.md) is by a GPT-6 agent,
the same model family as the author. I found no line-by-line check by another family.
This note supplies one.

I wrote no part of Spin Gaussian. Other Claude sessions wrote notes that use it.
The operator has asked for a higher score and for a more reliable argument.

## Decision

**ACCEPT Spin Gaussian §§2–6 as a correct adaptation of November §§10–14 and Lemma 16.1**,
relative to the real Wilson estimates it names and to the occupied matrix estimates of
the project. I read §7 (one odd insertion) and found no failing step. Its inputs from
Linear and Insertions are taken as quoted, so §7 is not part of the acceptance.

I found no error. There is one omission in the wording, item 1 under Findings.

## Correspondence

Page numbers are the printed ones.

| Spin Gaussian | November | Result |
|---|---|---|
| Scales `b`, `S_y`, `t`; six derivatives, second moment | §7.2 p. 38; `k ≥ 6`, `P ≥ 2`, p. 44; (119.4) p. 957 | Same scales. The lower limits on `k` and `P` are met with equality. |
| Input bound `16 g t'` | Prop. 120.1, proof, p. 976: `η = 16w(x)` | November's own bound. The smaller caps `g^{11/5}` and `w` of Theorem 7.1 are not used in the steps imported here. |
| Complex sector `3y/(1+log y)^30` | §120 p. 983: `y/(1+b(x))^6`; §19 (19.1) p. 213 | Inside November's sector for large `y`, since `b` is about `(log x)^2`. |
| Increment `11/(3π²) log L` | `11 C_A/(24π²) log L`, p. 43 | `C_A = 8` in the metric of the price `1 − Tr U/2`. |
| (1), (2) and the two inverse series | (10.18)–(10.24), (11.2)–(11.4) | Rederived. The sign of the frozen deficit is right. |
| (3) | (19.1) | Constant nine is right. The cost per unit cover is `(1+b)^4 (1+log y)^{-60}`, which tends to zero. |
| Seed, ratio and tail bounds | (11.5), (10.25), (10.27), (12.4) | Correct with `Re β` in the energy and the real comparison covariance. |
| (4) and the held variables | (12.6)–(12.8) | Correct. `K` is only used in value, as on p. 149. |
| (5), (6), exclusion correction | (11.7), Lemma 12.1, §12.2 | Correct. The weak bound on `K` is enough because every `K` meets a seed (p. 135). The Mayer algebra needs commuting activities; charge zero modulo four makes them even. |
| Nonprincipal terms `p g η` | (13.2)–(13.3) | Correct for `η ≤ 16 g t'`. |
| (7) and `p g³` | (14.1)–(14.3) | Correct. The sign change comes from using the positive exponent. |
| §5, scalar part | (13.6)–(13.13) | Every surviving Taylor term has at least five powers of `1/L`, before the `L^4` anchors. |
| §5, two open slots | §120 p. 977, (120.5) | `L^4 · L^{-3} · L^{-2}`. |
| §5, four or more slots; contracted pairs | (119.19), p. 977 | `L^{-2}`, and `L^{-1}` for a contracted pair after `h` is chosen. |
| (8) | (16.2)–(16.5), p. 193 | Correct. The step uses no Gaussian integral, so the wide range of `z` is allowed. The `t⁴` term is the collar, which November does not have. |

So the change is smaller than its description suggests. The input size, the complex
sector and the slot counting are already in November §§119–120 for SU(5). What is new
for this theory is the occupied matrix input, together with the gauge group and the
charge rule modulo four.

## Findings

1. **An unstated hypothesis.** November's polynomial factor (12.2) contains the loop
   bound `Υ`. The factor `p` in Spin Gaussian §1 does not mention it.
   [Components §1](../overlap_adjoint_20261205/overlap_occupied_components_dec24.md)
   supplies it by [screening §5](../overlap_adjoint_20261205/overlap_occupied_screening_dec24.md):
   `Υ` is a constant fixed after `L`. The result is unaffected. One sentence in
   Spin Gaussian §1 would close this.
2. **A missing cross-reference.** Spin Gaussian does not cite November §19 or §120,
   where the same complex step is carried out. A referee would want both.
3. **Citations are too coarse to audit.** `census.py` searches the 98 notes, other than
   the milestone catalog, pinned by the
   [common residual trajectory](../mass_gap_d01_common_residual_trajectory_20261229/README.md).
   Fifty cite November. In 26 of them the citation gives no section, theorem or
   equation. At most 10 name a theorem or an equation. This is a text search and
   overcounts precision, because it also matches section numbers of other notes in the
   same sentence.

## What this does not cover

* November itself. I read pp. 36–49, 74–76, 90, 119–170, 188–193, 210–215, 956–984 for
  the comparison, some of them in part. I did not verify Theorems 8.1 and 9.1 or the
  proofs of §10. The curvature conversion (15.2), used for (8), is taken as quoted.
  I did not compare the text with its Lean submissions.
* The occupied inputs: Integrand, Curvature, Regions, Mixed, Cancellation, Inherited,
  Startup §§2–3. They carry the content that is special to the adjoint field.
* The [extension to any fixed order](../overlap_adjoint_20261205/overlap_order_integration_dec26.md),
  whose recorded review is again from the author's family.

## Order of the next checks

1. The occupied inputs above, against November §§118–119, starting with Regions §2
   and Curvature §4. The slot cost `L^{-3/2}` and all contraction bounds come from them.
2. The extension to fixed order, which the composite and contact packets use.
3. A table giving, for each note pinned by the final packet, the exact November
   statements used and whether each is verbatim or changed.

## Finite checks

    python3 -I -B -W error check_step.py
    python3 -I -B census.py

`check_step.py` needs NumPy. With Python 3.10.12 and NumPy 2.2.6, 1,234 checks pass. It tests the density identity (2) at complex `β` on random matrices with tree,
frozen and active coordinates, the modulus in (3), the power counts of §5 and §7, the
sign and factor in (7) in exact arithmetic, the startup constants and `C_A = 8`. These are
finite statements. They do not test any uniform estimate. It shares no code with the
project's checkers.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
