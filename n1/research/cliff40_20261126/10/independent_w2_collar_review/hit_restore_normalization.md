# Exact overlap restoration must precede normalization

This is a **synthetic** three-stratum regression for [pinned #156 §5 (23)–(26), §7 (29)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99659dfc3f2bd752fd64dc763bc05c4aa2155a59/n1/research/cliff40_20261126/10/README.md). It does not establish an actual forced-sector identity, a C15 closure, or any physical price.

Three mutually exclusive strata \(G,A\setminus B,A\cap B\) carry positive Haar-surrogate masses \(2,3,5\), with \(B=A\cap B\) in this fixture. Each stratum has one Schur probe \(F\), one score \(S\), and a direct mixed derivative \(K\). The original numerator moments are the sum over the full three strata, in coordinates \(Z=(Z_{00},Z_{10},Z_{01},Z_{11})\) with \(Z_{11}=\int(FS+K)\,d\mu\). For any fixed mark-independent signed restoration with indicator identity \(1=1_G+1_A+1_B-1_{A\cap B}\), this identity applies coefficientwise to **unscaled numerator** tables, also to the unmarked denominator. One must restore that table first, then normalize once through \(Z_{11}/Z_{00}-Z_{10}Z_{01}/Z_{00}^2\).

| Exact replay | Mixed response |
| --- | ---: |
| Original full table; identical to signed numerator restore | \(-461/100\) |
| Retain the healthy stratum only | \(0\) |
| Apply inclusion–exclusion to separately normalized responses | \(-367/64\) |
| Omit the \(-A\cap B\) numerator term | \(-322/75\) |

Restoration reads are not identical to the evaluated source reads. In the fixture, \(F,S,K\) read site 0, flag \(A\) site 1, flag \(B\) site 2. The overlap row needs sites \(\{0,1,2\}\), strictly more than either \(A\) or \(B\) alone. It is the union of both original flag reads plus the physical coefficient reads, even if the \(B\) row and overlap row happen to have the same numbers on this input. Exact numeric cancellation at one source value does not prove support may be dropped on a neighborhood.

## How to check the actual missing evidence

For each actual original restoration occurrence collect the signed row ID tied to its **original** label, original hard flags and positive copy multiplicity; the fixed minimally safe union of physical, tagged prediction and flag/copy reads; one base integrand/tag normalization fingerprint shared by every row; coefficient index, direct contact contribution, signed weight and authenticated evaluator/interval provenance. Include whole-sector support and mask/restoration identity on the stated common neighborhood. Gate the algebra as follows:

1. Bind counts and row IDs to the supplier's declared complete fixed occurrence list. Reject unknown/duplicate/missing rows, mixed shared-base fingerprints, zero-mark denominators of mismatched definitions, and nonsmall reference/contact deletion.
2. Validate inclusion/exclusion or the supplier's actual signed multiplicity identity independently, before any arithmetic. For a *finite* state input use exact pointwise checks of flag membership. If the proof is analytic, record real proof artifacts rather than trusting a Boolean. Check every support encloses the union of all actual original reads; reject an unsupported flag footprint even when its row cancels in one finite replay.
3. Add interval enclosures of signed unnormalized Taylor rows with outward rounding, demand a positive original body lower bound, and compare the resulting output against an independently evaluated original table and normalized response. Debt for any omitted source index, jet, or copy remains explicit.
4. Keep signed cancellation out of the absolute invoices: independently replay each affected original label's coefficientwise Healthy and rooted support price. Validate the marked restoration parameters/inequality (29) with its separate reserve. The same-law table only tests identity and response; it cannot certify these numeric estimates.

Replay: `python3 hit_restore_normalization.py` (standard library exact fractions). The synthetic three-stratum signed identity is not a substitute for the full original W5 signed copy restoration.
