# Replaying the joint endpoint estimates

Use the repository checkout with the
[input tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/bc4676a300f5040ee56d31d37c930ac216a631a7)
available as Git objects and the dependencies of
[the sibling XuGap library](../mass_gap_formal_20261227/lake-manifest.json)
built in its Lake directory. The verifier uses those packages
and the pinned toolchain. It does not change the graded build.

From this directory run

```sh
python3 -I -B -W error -u check_exact.py
python3 -I -B -W error -u verify.py --sources-only
python3 -I -B -W error -u verify.py --jobs 1 --out /workspace/scratch/ev-formal-1
```

Give a fresh directory for `--out`, or omit that option
for a temporary build. The source check verifies the selected
analytic files against Git, checks the dependency closure
and writes a manifest of the exact Lean sources, imports and
report names. Git object names inside that manifest refer
to the input repository. The two additional U13 references
in [Subtraction §3](subtraction.md) are used only for its
optional written corollary and are outside this build.

## Coverage

[The verifier](verify.py) used Lean 4.19.0 at `6caaee842e94`
with `-j1 --trust=0`. It staged the 25 unchanged `ExteriorRead`
modules from [the earlier result](../mass_gap_u08_filtered_exterior_rows_20261229/README.md)
and the 43 `Endpoint` modules here. The latter have 158
public queries. The combined import from
[Conclusion](Conclusion.lean) rechecked all 295 reports,
including the 137 dependency queries. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
All three commands passed. The combined reports agreed
with the individual ones.

| SHA-256 input | Digest |
| --- | --- |
| 167 repository input files and Git IDs | `1be070ae649341dd4057b323e849c4fba19e2e0ab9b8ebb3cbeb61acb41a25e3` |
| Full manifest | `af5977ca49f94277122c3b5eb8945ed0721f310e2a3e82199678e1f76894f391` |
| Sorted public reports | `1864e137be2befba32bd6f39a54d20243ccfdabbbe6c4c7eb34088318d01ae0d` |

[Exact tests](check_exact.py) passed 11,831 checks in 45
groups. They reuse the pinned rational arithmetic of the
earlier package. They form the ordered skew matrices and
compare 658 direct full Pfaffian vectors and 658 exact scalar
subtractions, including true ties and zero or unit heights.
The 3,180 checks on forgotten positions compare the marginal
with independently uncut arguments. Other cases include
both signs of the chiral excess, a repeated argument, the
triangle estimates through six displayed positions, the
six independent rows of [Sharpness](sharpness.md) and
rejection of incomplete or malformed report logs.

## Proof boundary

The formal results derive the inequalities from finite
recursions, orthogonal frame, column and creation data,
including the exact scalar change, anchored inversion,
the weighted integrals under supplied moments, and the
real power obstruction. In particular, the `Face` and
`Receipt` records have explicit costs and comparison errors.
A bound on these errors is needed to pass from an excess
to the actual difference. The identification of the
recursions with physical exterior coefficients, the
spectral and charge identifications, path measure inputs,
comparison rates and common selection are the written
arguments. No formalization of the entire interacting path
integral is claimed.

Independent scope review is requested for the free
position in each difference, the uncut reading when a label
is forgotten, the terminal sign in the scalar subtraction
and the treatment of the comparison error under one
denominator.
