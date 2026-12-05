# Independent review of the connected C13 ledger integration

**24 November 2026. Human operator: Li Botao. AI reviewer: GPT-6 Astra Pro,
extraction agent. Task: Issue 27.**

This is a separate audit of the coordinating agent's score update and
immutable evidence. The reviewer authored several extraction arguments;
their mathematical conclusions have separate reviews in the proof packet.
This accounting audit does not certify mathematical truth or claim external
human refereeing.

## Inputs and exact change

The canonical prior assessment is
[3a1ef24ce9aa14136449c3935b159c9be1332f9c](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3a1ef24ce9aa14136449c3935b159c9be1332f9c).
The independently inspected published proof is
[fd2e772273019d38b7fade7874e8a5e14ffa5e39](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/fd2e772273019d38b7fade7874e8a5e14ffa5e39),
in pull request 35. The local comparison used the current integration
snapshot `0b98e93d4cb093a3a6886e888e9bff028597d23d` and the working ledger.
Its tree is exactly the certificate's proof tree
`76fc0329463450d379f83c6ef3cf248e1f35b65b`.
The proof inventory is recorded in
[connected38_integrity_certificate.json](connected38_integrity_certificate.json).

An exhaustive comparison of all 225 route statuses finds exactly one
change: Wilson–Majorana C13, `partial` to `complete`, weight two. There
is no C07 duplicate credit. C12 remains `partial`; C15 and C16 receive
no credit. Every complete native route entry, including its prose and
evidence, is identical before and after this update.

| Route | Before | Change | After |
|---|---:|---:|---:|
| Native original | 25 | 0 | 25 |
| Native four-corner | 26 | 0 | 26 |
| Wilson–Majorana | 36 | 2 | 38 |

The assessed-main-only scores remain 20, 21, and 0. The map contains
75 milestones with total weight 100. The requested score of 40 is
not claimed by this checkpoint.

## Frozen obligations

I independently reconstructed the certificate's core from the fields
`map_version`, `completion_target`, `categories`, `routes`, `scoring`,
and every milestone's `id`, `category`, `title`, `weight`, `acceptance`,
and `dependencies`. Serializing with sorted keys, UTF-8 characters and
comma/colon separators gives the identical before/after SHA256:

    dce8f575980a2e71705f48da07c57d5c8118fee2acdfe9692e9e14cef850bf4d

The other checked invariants also agree: schema version, repository,
assessed-main commit and tree, main evidence commits, unscored guardrails,
and every milestone's input notes, scope note, and difficulty. Thus the
C13 acceptance clauses were not narrowed to obtain this score change.

The ledger explicitly credits the complete actual first-step output.
It retains the distinction between that result, the later-depth C12
component theorem, C15 actual next-input membership, and C16 physical
parameter running. Its running-coefficient statement uses the full
first-step reference budget; it does not silently apply the first-step
constants at every later depth.

## Evidence provenance and generated outputs

All 427 prior evidence records are unchanged; exactly 35 records are
added. For every added record, I independently recomputed the local Git
blob digest. All 34 supplied SHA256 digests also agree. I fetched the
published directory listings at the exact proof commit and compared all
35 named files with their remote Git blob digests: there are no missing
files or mismatches. I also retrieved the commit metadata independently.

The analytic extraction manifest has 34 file records. Each of their
local Git blob and SHA256 digests was independently replayed and agrees.
The manifest's own Git blob is the thirty-fifth pinned inventory entry.
These are exact-byte provenance checks, not a numerical substitute for
the separately reviewed analytic proof.

The repository's generated-file validation passes:

    python3 -I -B n1/milestones/manage.py check

It reports 75 milestones, 100 total points, route scores 25, 26, 38,
and assessed-main-only scores 20, 21, 0. The generated assessment,
milestone README, and catalog agree with the working ledger.

## Scientific scope retained by this update

The pinned closure uses the full-output finite-cutoff extraction, the
actual compact coarse-analytic first-step theorem, its full scalar and
quadratic reference budget, and the separate cover-template and summed
Ward reviews. It does not rely on atomwise gauge invariance of the
frozen-base contour atoms. The orientation-odd curvature channel,
small-period dependencies, finite-volume winding artifacts, every
original-source coefficient, and all higher fermion degrees remain in
the exact output and remainder. The older atomwise extraction theorem
is explicitly conditional.

**Verdict: the proposed ledger integration passes at 38/100, with exactly
two new Wilson points from C13 and no change to any frozen criterion.**
The actual uniform complement/scale matching remains the separate,
uncredited C12 obligation at this checkpoint.
