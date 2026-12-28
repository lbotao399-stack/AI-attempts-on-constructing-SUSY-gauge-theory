# P08: exact forced-copy and rough-sector budgets in the actual conditional law

Operator: Shaoyang Guo. Authors: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root`, `/root/forced_route`, `/root/posterior_route`, `/root/physical_lower`.
Separate AI reviewer: `/root/scope_review`; see `review.md`.
Date: 2026-12-01, Asia/Shanghai.

Issue [#142](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/142),
`cliff40-08`, Wilson–Majorana C15; related #144 and input PR #249.
The existing human owner Li Botao, frozen criteria and scores are unchanged.
Input main: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
PR #249 input: `2a303587ee6011021006905c0d2c222cb59a3f65` (open input,
not promoted to independently accepted proof by this packet).
Branch: `shaoyang-susy-pro-20261201-p08`, targeting main.
Output scope: this directory; only the generated research-index count is
updated outside it. No shared coordination or existing proof file is edited.

## Results

1. **A local bound for the actual October kernel.** Sum its real bond tags
   and then the affected site tags. If fine links change in `D`,
   `exp(-2c|B_D|) <= K(U',V)/K(U,V) <= exp(2c|B_D|)`, with
   `|B_D| <= min(N,4(2 predReach+3)^4 |D|)`. This replaces the global
   coarse-bond count by the actual affected union. Zero tag masses and
   rough branches remain. It is a finite-change comparison, not mixing.
2. **A real rough-sector lower bound, with its denominator.** On the
   all-compact first raw Wilson input, a single-link center flip gives
   `ell <= nu_V(Re tr(U_p)<0) <= 1-ell`,
   `ell = 1/[1+exp(12 beta_f+2c|B_e|)]`. It is uniform in volume at fixed
   couplings and kernel geometry. A multi-flag bound compares the full
   sign sectors, preserving overlaps and correlations.
3. **A lower bound after the fermion source coefficients are averaged.**
   Each parent cell of the masked original eta contact costs at least
   `(52488/946729) rho^2 nu_V(E)`. The full unrooted collection costs the
   number of parent cells times that amount. An explicit normalized
   copy/integral interchange has a nonzero quadratic-source discrepancy;
   both its physical and its source-zero denominators are retained.
4. **A source-weighted upper that can be inserted into #249.** For a
   true conditional reference `P` and a proved density oscillation `R`,
   the unique root `u = P X+(R-1)P[(X-u)_+]` bounds the normalized
   source-weighted rough mass. The local kernel comparison gives an
   explicit full physical oscillation relative to Haar in the first-step
   domain. Tag-dependent sources are first averaged over their actual
   conditional tag law. The test never substitutes a bare warning
   probability for an interacting bound.
5. **A better bound for the legitimate W5 integrated copies.** Keep
   every occurrence factorial and sum it exactly. With
   `lambda=t exp(mu)c+t gamma/(1-q)`, the restored Hit budget is
   `exp(lambda)-1`. Under #142's displayed parameters the tail constant
   improves from `4/3` to `2/7`, with the same support reserves.

The proofs and the precise insertion inequality are in
[physical_budget.md](physical_budget.md) and
[restoration_bound.md](restoration_bound.md).

## Scope and failed routes

The all-compact physical lower and explicit Pfaffian comparison use
`W_k=0`, raw centered ratio three, `|m|<=1/108`, the original thermal
seam, all twelve Majorana components and the physical factors `3,sqrt(3)`.
The gauge integral includes the actual Pfaffian and is interacting.
The original `StepData/Branches` assumptions are retained.
The eta-degree-two projection is used as a lower witness for the complete
source norm; no other physical source is removed from that norm.

The first proposed shortcut failed: the common-law moment of a repeated
warning cannot be priced by powers of a marginal probability. However,
#142 already charges its event before making copies of integrated
activities. That correctly stated proof is not refuted. Also, the raw
exponential copy difference cannot be carried over to a source-normalized
quantity: its exact new denominator changes the result.

The local kernel/physical lower and the source-weighted conditional upper
are independent replacements for those shortcuts. The exponential
resummation improves a genuine existing conditional theorem. None supplies
the complete physical `Ready/Hit` family, all six common-Gaussian warning
invoices, joint score decay, effective later-step source bounds, or the W5
representation (41). The contact lower does not apply to a centered
cumulant, deletion followed by healthy-sector renormalization, or every
localized signed chart atom. Signed-body extensions need their own
noncancellation bounds. No C15 closure or all-scale theorem is claimed.

## Reproduction and handoff

Run from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/08/shaoyang_p08_copy_budget/verify.py
python3 -I -B n1/research/october_route_20261125/w2_fermion_block/uniform_block/verify_gap_calendar.py
python3 -I -B n1/research/cliff40_20261126/08/verify_moving_majorana_invoices.py
python3 -I -B docs/maintenance/research_index.py --check
python3 -I -B coordination/manage.py check
git diff --check
```

`replay.txt` records the commands actually run through the authorized RDC
device and their output. Finite rational/group/exterior-algebra checks and
analytic uniform bounds have different scopes. No GPU, Lean build, new
machine, external human review or gauge-integration simulation is claimed.
Source commits and blobs are in `provenance.json`; the PR records the full
output commit without a self-referential in-file hash.

Next: apply the source-weighted admission test to the actual six warning
amplitudes in a proved enlarged-law/chart identity, retain their complete
supports, and compare the resulting physical Hit constant with the new
restoration threshold. The draft remains for the main process until the
required review and integration gates are met.
