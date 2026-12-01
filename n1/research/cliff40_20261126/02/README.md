# Cliff40-02: exact centered-origin obstruction and a paid thermal defect

Task [#136](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/136),
under #134/#116. Human operator: Li Botao. AI authors: ChatGPT, GPT-6 Astra
Pro, `task_map_audit` and coordinating root. Input main:
`8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`. Wilson–Majorana; unchanged C15.

## Two different symmetry questions

1. [The centered-block proof](thermal_centered_obstruction.md) computes the
   actual full trace change under a unit fine translation. With its
   rational link parameter `t`, the change is
   `2176 t^2/[243(1+t^2)^2]`. It remains nonzero in arbitrarily small
   link/curvature neighborhoods. The normalized Majorana polynomial's
   next mass coefficient changes by half that value times the stabilizer.
   Thus the literal October incoming `Rep.Lawful` symmetry cannot hold
   for this fixed-origin body factor on an open mass interval. Exact
   thermal seam, source, axial and origin-family covariance are retained.
   A conditional electric/magnetic curvature replacement keeps its
   nonzero anisotropic residual.
2. [The winding proof](thermal_winding_bound.md) concerns changing spin
   structures at a fixed centered origin. For the complete bare operator
   it proves an explicit volume-independent local logarithm bound and
   first/second ordered gauge-derivative bounds. At zero bare mass and
   unit stabilizer, its contraction is `236195/236196` and the first
   possible winding index is `ceil(N/16)`. This supplies a paid boundary
   effect; it does not repair the different centered-origin defect.

The [centered review](centered_independent_review.md) is by the coordinating
root, outside the author's task. The [winding review](thermal_winding_independent_review.md)
is by the separately tasked `determinant_curvature` agent. Both are
internal same-model-family AI reviews, not external human refereeing.

## Reproduce

```sh
python3 -I -B n1/research/cliff40_20261126/02/verify_centered_obstruction.py --output /tmp/cliff40-centered.json
python3 -I -B n1/research/cliff40_20261126/02/verify_thermal_winding_bound.py --check
```

The integration reproducer compares the first temporary certificate with
the tracked one. All arithmetic is exact. The source registry pins the
actual October declarations and their file hashes. The winding verifier's
identity-block free model is an explicitly distinct finite control of
the general trace identity, with all 3072 spin/color/site coordinates;
the ratio-three analytic application is proved in the note.

## Remaining work

An actual intake retaining the block-origin family and thermal spin
structure, or a different exact source-preserving organization, is still
required. The generated interacting operator, all-depth winding prices,
and the complete reset theorem are not supplied. Possible isolated mass
coincidences are not excluded by the polynomial argument. No new
counterterm, source restriction, regulator change, milestone credit or
Lean proof is asserted. Issue #136 remains open for the positive producer.
