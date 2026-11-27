# B08 integration and frozen-criterion scope decision

27 November 2026, Asia/Shanghai. Human operator: Li Botao.  
Integrator and component reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.

This decision joins the three separately authored components against
the original Wilson B08 criterion. The integrator authored the packet
index and this decision, not the component proofs. Their distinct
internal AI reviews and exact replay receipts are linked from the
index. The root is not described as an independent reviewer of its
own integration prose. A separately tasked integration review follows
in `transport/reviews/integration_review.md`.

## 1. Exact source and regulator contract

The scientific input is PR166 at
`74550a0e38db543b07de0ee34fc4efd85aec0222`, tree
`e7060cf6d8cc4c9b129de69cee25bca1265138ae`.
The observed main revision was
`d752d60d42443378ada25f04e6d5d80e5b13b9bc`.
The original criterion remains pinned at
`b1ad828db63243a62941cc7416fe970710ffc654`.
Open-PR inputs are labeled as such; they are not claimed merged.

Every theorem uses the original Wilson gauge plus adjoint Wilson
Majorana route and its full source family. The inherited positive
physical transfer, signed cap `|m|<=1/2592`, source dictionary and
antiperiodic thermal prescription are imported with exact source pins.
The original-native and four-corner routes receive no transferred claim.
The original renormalization condition credited to Claude Code in
PR75 is retained through the parent; its attribution is not changed.

No common scalar physical partition floor is assumed. The relevant
Ward ratio and homogeneous Gram estimates already cancel that
partition. A blocked empty source coefficient is not substituted for
the physical denominator. Both complete coarse copies and final Berezin
saturation remain part of the physical comparison.

## 2. What is proved, and why the results do not yet compose to closure

| Result | Actual scope | Missing input to original B08 |
|---|---|---|
| Macroscopic time-smoothing inequality | Fully interacting positive-transfer trace; complete physical source and both thermal orientations; constants49/36 | Earlier unmarked current magnitude and small relative constant against the Wronskian |
| Two ordinary mass derivatives of source maps | Arbitrary compact links, complete degree, bounded spatial mass direction, polar derivatives included; constants6,11,29 | Differentiated thermal/density/propagation terms and connected physical susceptibility |
| Physical-scale normalized kernel comparison | Exact81path full-Haar law on its stated real intake; complete coefficient quadratic norm; constant6380/27 | Actual fine-factor comparison, signal-scale norm and complementary fine-field domain |
| Identical-later-kernel history estimate | Full probability history; later normalized gauge laws identical | Physical Majorana/source factors stay in the function being bounded; changing later laws need their own conditional intake |

The first theorem is already a statement about the actual integrated
physical theory, but its right side is an unknown macroscopic
interacting correlation. The second supplies explicit source marks
inside the physical differentiated word, but leaves the other marks.
The third supplies an auxiliary integration estimate for the exact
kernel used by the physical construction; it leaves the physical
integrand norm. These boundaries cannot be erased by concatenating
the theorems.

The original point-split cubic defect is retained through the integrated
Ward identity, so its cross terms and degree-six contribution are not
silently discarded. The connected Gram subtraction is retained. The
time bound uses the earlier time `N/3-floor(N/6)`; replacing it by the
central time requires another estimate. The kernel exponent is a
multiple of the full squared fine displacement; it is not bounded
independently of an unrestricted extensive perturbation.

The exact transfer-mark counterexample disproves a tempting abstract
response inference. Its positive local Loewner bound and full odd-source
embedding coexist with a derivative larger than the proposed relative
multiple. Therefore pointwise real-mass inequalities, including the
time-smoothing bound, cannot simply be differentiated to supply the
missing physical covariance. This is not a counterexample to B08.

## 3. Acceptance decision

The frozen Wilson B08 asks for the interacting gauge-invariant soft-mass
condition and the required bare trajectory, including the additive
Wilson tuning and its compatibility with the needed source/locality
domain. Its original physical endpoint and nondegeneracy obligations
are unchanged. The parent correctly distinguishes fixed-bare RC from
fixed-output RC-prime; this packet preserves that distinction.

The new evidence does not establish the actual critical mass, the
physical endpoint signs, or the determinant margin along the required
trajectory. No construction point is earned. Original B08 remains open
and the accepted Wilson score remains40. No full C14 or C15 theorem,
physical mass gap, exponential physical clustering, or infinite-volume
spectral premise is added as a necessary condition for B08.

The next scientific step is to prove the macroscopic unmarked current
size and complete connected parameter response at the original raw
determinant scale. The source-map prices can then control the explicit
source marks. Where the actual fine-factor comparison needs the coarse
kernel, equation (23) in the kernel proof gives the complete quadratic
norm that must be bounded on the same domain. Critical-mass matching,
endpoint signs and admitted trajectory control still require explicit
proof after those estimates.

## 4. Verification actually performed

The root read the three proofs and complete verifiers and independently
ran each finalized script in `--check` mode for its acceptance
receipt. Observed outputs were124 named force assertions,25,013 declared
mass checks, and71,720 declared transport checks. The scripts compare
their existing certificates without regenerating them. Repeated runs,
visited matrix entries and metadata checks are not counted as additional
scientific evidence.

The mass script's full64-state differentiated intertwiners are exact
rational identities. Its every-degree4096-coefficient checks use the two
declared finite fields; that distinction is explicit. The force fixtures
retain their full64-state/four-spinor data. The transport script counts
every original path on periods six and nine and all4096 coefficients of
its auxiliary polynomial. The arbitrary-volume, coupling and full-Haar
claims come from the written proofs, not the sizes of these fixtures.
No proof-assistant declarations or builds are supplied.

## 5. Bounded publication and handoff

The new files are confined to
`n1/research/cliff40_20261126/15/b08_physical_bounds/`, with a signed
append to `AGENT-DISCUSSION.md`. Existing source blobs, criteria,
milestone statuses, scores and coordination records are preserved.
Issue149 retains its human owner; the continuation does not claim
the broader C15 task complete. The current contribution is submitted
to the existing branch and PR166 under the user's authorization.

The index, review receipts, frozen manifest and reproduction program
make the bounded result reviewable without promoting it to the full
milestone. A branch-head lease and a complete Git-tree comparison are
required at publication so concurrent work is preserved. The resulting
commit and next unresolved estimate belong in the PR and short Issue
handoff; no Issue is to be closed by this submission.
