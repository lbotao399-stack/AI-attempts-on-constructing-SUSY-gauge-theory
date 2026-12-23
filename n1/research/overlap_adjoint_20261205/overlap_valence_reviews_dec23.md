# Checks of the shrinking-valence and prescribed-cylinder results

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap D02, C14, C18, D01,
D03–D04 and E10. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
[Inputs and question](overlap_valence_target_dec23.md) on main
**1c6319ede42017df88d5ea807e71d6373a247aee**.
These are the author's records of distinct internal OpenAI
Codex GPT-6 Luna AI reviews. No human refereeing or machine
verification of the analytic proofs is claimed.

## Technical review

* /root/valence_slab_dec23 reviewed [the restriction estimate](overlap_valence_slab_dec23.md)
  at **2803c26b998959650c136951b6f58d8b8c6270dc**.
  The review accepted the band sum, seam, trace and resolvent
  costs. A question about the tails of the compressed powers
  was resolved by writing $v_j=F^jv$, $w_j=G^jv$ in (5).
  With $\chi=\chi_{S'}$ one has
  $v_j-w_j=(1-\chi)v_j+\chi F(v_{j-1}-w_{j-1})$.
  The unrestricted tail and the preceding error suffice.
  In particular the accuracy is obtained before paying for
  $F^{-n}P$. The high/high term is bounded by $32m/q^2$.
* /root/valence_lines_dec23 accepted [the prescribed-line proof](overlap_valence_lines_dec23.md)
  at **9264577a3fa7a8d64280b13d7c0561c1170535e9**
  given the cited slab and conditional information estimates.
  The review checked that the reference changes only one
  conditional, both marginals at the rank estimate are
  massless, and one shared correction works across the fiber
  of lines. The centered supremum over ranks, its finite
  logarithmic cost, real polarization, parallel-line packing
  and common row removal were all checked.
* /root/valence_physical_dec23 accepted [cells](overlap_valence_cells_dec23.md)
  and [physical coefficients](overlap_valence_physical_dec23.md)
  at **04d721a51710ccb1b239d7891187e78ce9780040**
  using the preceding estimates. The review checked the
  independent rotations except at one root per tree,
  the $k^{-4}+k^{19/2}d$ balance, the fine spectral count,
  both physical dilations, charge transpose, noise sign,
  ordered source determinant, singular-field saturation and
  the joint-test extension. The remaining spin averages have
  not been shown to vanish in the long cells.
* /root/valence_gauge_dec23 accepted [the gauge and derivative calculation](overlap_valence_gauge_dec23.md)
  at **fe5ed7260608056fe7fa4131f037f16d99c80a6a**
  given the preceding inputs. The review checked transverse
  packing, $C a^3$ for distinct base points with common lines,
  the negative sign for each transposed derivative and reversal
  of their order, the prefix products even on shared paths and
  the normalized trace value $-3/16$. It covers differentiation
  of the complete tagged density.

## Separate scope review

/root/valence_scope_dec23 compared all six notes at
**fe5ed7260608056fe7fa4131f037f16d99c80a6a** with the
unchanged ledger. The review identified the shrinking
physical valence range in original massless vacuum units
as a distinct D02 result. The earlier fixed positive
valence-mass and subsequential balanced-equation estimates
were inputs. The prescribed path cylinder limits and ordered
contacts extend the earlier scope as well.

At $b\le\beta^{3/4}$ the determinant is the full limit
for the specified rows. At $b\ge\beta^2$ the vanishing
claim requires an odd separated group. The interval
between the two estimates, the long-cell even groups and
unrestricted four-bare saturation remain open. There is
no uniform physical source ratio for the complete terminal
polynomial or its extraction along every step (C14, C18),
full interacting distributional hierarchy (D01–D04), or
renormalized equations for arbitrary physical composites
(E10). No full gate or grade change was approved.

## Finite checks

The author ran the following in this directory with Python
3.14.3 on [the checker](check_overlap_valence_dec23.py)
at **d9eeb01e44f77b96d658d3ab6d03c27959c81898**,
blob **1e159bd9faac855dcb9cb9c4afe84267bf4dcce3**.

~~~sh
python3 -I -B -W error check_overlap_valence_dec23.py
ruff check --no-cache check_overlap_valence_dec23.py
ruff format --check --no-cache check_overlap_valence_dec23.py
~~~

All 66,714 assertions and both Ruff checks passed after
renaming two ambiguous loop and argument names flagged
by Ruff. Tests include the lazy-walk projection recurrence,
half-circle eigenvalues and distinct masses, kernel factors,
ordered Pfaffian expansion, odd groups, transverse packing,
generator normalization and rational exponent balances.
They do not bound the massless integral or its conditional
relative entropy.

Next test the same-cell low-mode contributions and the
unmodified charge-four minor. Taking an inverse at an
exact zero before multiplying by the density would miss
the latter.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
