# Internal review of the measured Wilson paths and physical thresholds

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana.
Li Botao, operator. OpenAI Codex GPT-6 /root, author and recorder.
23 December 2026 UTC. Input **b1544566e6d40d8c351fbe0f8e2df8d6c1883e63**.
All reviews below were by distinct GPT-6 Luna sessions inside
Codex. They are AI reviews, with the cited earlier analytic
inputs taken at their stated scopes.

## 1. Technical review

* /root/marked_paths_tail23 accepted the [joint frequency
  estimate](wilson_marked_paths_tail_dec23.md) at
  **b899f00f97b2705f58da7b3c0b0b55b219e2a690**.
  The two convexity steps keep $b+2h=N$ also on odd periods.
  The cutoff gives a tail of $N^{-2N}$ and (6) requires the
  two stated Schatten bounds for any subsequent pairing.
  A small marginal alone fails on the two-state example.
* /root/marked_paths_gram23 accepted the [three
  columns](wilson_marked_paths_columns_dec23.md) at
  **65caa4d0501c755347018261f054b94d9f8f0092**. At
  **0585e2d2aad1b5664547d49fe8e8b829eb81747e** the author
  clarified that it is the three Gram integrands that vanish
  on the energy diagonal. The last two columns can have
  nonzero entries there. This reviewer accepted the
  [sharp rate and truncation](wilson_marked_paths_threshold_dec23.md)
  through **ef200cd09850a3eb809fb963263397624d9b46bf**.
  The nonatomic reflected interval gives a uniform scalar
  Gram even when the thresholds merge. The two opposite
  orientations and the time shifts in the majorant are needed.
  The reviewer checked the constants of (4)–(6), including
  the subexponential condition for the shrinking-width
  quotient approximation.
* /root/marked_paths_history23 requested a separate derivation
  of the high-label norm on one slice at
  **51641499ed1de13f0669e42152a2f6da2b2df911**.
  The [revised proof §2](wilson_marked_paths_history_dec23.md)
  holds both exterior kinetic variables fixed and uses constant
  coherent directions on the selected bonds. The reviewer
  accepted it and [the measured law](wilson_marked_paths_law_dec23.md)
  at **53b8dd0eb451ccc53d2ad2096837d7aa437194ac**.
  The initial question about the column multiplier was resolved
  by cancellation of both factors $\sqrt{f_{N/2}}$. The two
  placements leave $\cosh(NE/6)$ in its denominator. No
  independence of unaveraged neighboring histories was inferred.

## 2. Scope review

At **56082693a5ba8bdb24d6705a368740d6ead4f34a**
/root/marked_paths_scope23 compared the proofs to the actual
map 1.10.0 clauses and replayed the finite check. B08.3.5
remains open. The high-energy error in (5) is controlled
in Wronskian units. The retained mixed terms are not proved
to satisfy (6) at a sequence of admissible masses for every
physical precision. In particular neither a sign at the
lower endpoint nor a regular residual witness follows.
Keep B08.3.3 partial and B08.4 open. The scope review left
C14, C18, D01–D04, D10 and E07 at their existing partial
statuses. No credit requested. The massless physical source
hierarchy, the unrestricted defect and the compatible critical
trajectory remain open.

## 3. Reproduction

In this directory, Python 3.14.3, run
`python3 -I -B -W error check_wilson_marked_paths_dec23.py`.
The [exact checker](check_wilson_marked_paths_dec23.py)
passed 59,870 assertions in 30 groups. These include even
and odd trace powers, the rare-state obstruction, disjoint
cyclic translations, spectral signs, both placement factors,
the diagonal limit, affine combinations, the two independent
determinants and projected errors. The same Python flags
passed the existing checkers for charged tails, current
threshold, thermal grid, thermal path, thermal lift, Ward Gram,
Ward secants, Wronskian rate and measured patch. Ruff check and
format check passed for the new script. These finite tests
do not validate the asymptotic bounds, a physical root or a
numerical answer for the interacting mass.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
