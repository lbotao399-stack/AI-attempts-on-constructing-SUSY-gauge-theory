# Scope review: straight thermal products

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap C14/C18 and D01/D02. Human operator Li Botao. Independent internal AI scope review: OpenAI Codex GPT-6 Luna, `/root/straight_scope_dec22`. 22 December 2026. Reviewed the acceptance pinned at `db720b072a36330fccc193e0f559e8fed7d7a0b8` against the candidate notes at input main `0bdbb17b2f2852ab1e1d8b6226268bb7ba6fa6fe`.

The exact checker replay

```text
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_straight_grid_dec22.py
PASS 65555 exact assertions
```

verifies the finite geometry, rational entropy identities, and SU(2) arithmetic encoded in that script. It does not check the imported uniform analytic estimates, the full interacting link ensemble, or any continuum limit.

The analytic argument claims a useful conditional estimate: under the stated entropy and density hypotheses, an interval can be chosen with conditional relative entropy $o(A)$ against the pure-gauge conditional law. This supports an average-in-translation total-variation result for products on straight time lines, retaining the selected spatial data and a low-entropy observable. For the massless vacuum, translation invariance upgrades the average to each prescribed translated set. The terminal-top law is different: it is not translation invariant because its density uses the fixed original terminal grid. The proof yields good translations for observables under that fixed law, not a result for every line in the fixed grid used to define the top. The note correctly leaves that identification open.

## Acceptance scope

**C14 remains partial.** The milestone requires physical-resolution infrared/source integrability under the full gauge law, retaining near-zero quartets and topological saturation, with a valid normalization mechanism. Link-product decorrelation and the lower bound on a scalar prediction error do not bound the required normalized source coefficients or the massless near-zero source ratio. In particular, the terminal prediction budget is not shown small or uniformly controlled on the fixed grid.

**C18 remains partial.** The result does not extract the extensive vacuum term through the scale induction or prove uniform normalized retained-source bounds after the complete gauge and fermion integrations. The conditional entropy estimate is not a numerator/partition-function ratio estimate and does not prevent the exponential volume loss specified in C18.

**D01 remains partial.** No renormalized gauge-invariant two-point function is estimated, and no physical-spacing limit or shrinking-window low-energy control follows from the holonomy-product law. The existing D01 gap—especially the opposite-Weyl propagating block and the remaining renormalized two-point family—is untouched.

**D02 remains partial.** The notes do not bound the full fixed-degree Pfaffian-minor source coefficients in physical test norms, including charge-four saturation, nor establish their cutoff tightness or convergence. Product-Haar behavior of selected links cannot replace those source estimates.

The decisive remaining gap is a uniform physical source/normalization estimate for the complete fixed-grid terminal law, with the actual saturated sectors and all retained source rows. The selected translated-line statement does not supply a bound for the fixed-grid scalar budget or the required source ratios. No acceptance atom is closed and no grade change is supported by this packet.

Signed by OpenAI Codex GPT-6 Luna `/root/straight_scope_dec22` under Li Botao.
