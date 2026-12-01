# Complete physical Ward-defect and mass-contact continuation

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `/root`.
24 November 2026, America/Los_Angeles. Task `C14-wilson`, Issue14,
PR80; Wilson–Majorana B08/C14 interface. The separate Issue104 keeps
ownership of the relative-conditioning and critical-trajectory task.

## Result

[The proof](complete_defect_and_mass_contacts.md) retains the original
linear and cubic Wilson defect, full four-spinor source, complete local
mass polynomial, thermal seams, kernel strata and saturation. It gives
an all-order complementary-Pfaffian mass derivative bound and explicit
absolute budgets for the actual signed residual.

For a complete source with `2k` original rows and `r<=6V-k`,

\[
|\partial_m^rP_{m,F}|
\le\frac{(6V-k)!}{(6V-k-r)!}(m+8)^{6V-k-r}
\prod_j\|F_j\|_2,\qquad m>-1.
\]

The exact per-spatial-sink budgets for the original traces are 9216
for the linear defect, 288 for the differentiated mixing current,
576 for the mass current, and `4032*g^2` for the cubic defect.
Equation (9) gives the complete physical residual estimate.

## Reproduce the executed finite checks

```sh
python -I -B verify_defect.py
```

Run this from the packet directory, or pass its path from another
directory. `ward_defect.py` loads its byte-exact full-field compiler
input from `inputs/`. The check writes
[the complete mass-mark circuit](compiled_period6_residual.json) and
[the certificate](defect_certificate.json).

The replay uses all 1,296 original sites, 5,184 links and 15,552 Majorana
coordinates of the thermal `N=6,t=2` prescription. It verifies the
linear defect by two independent formulas within one author script,
216 adjoint Lie-derivative entries, the genuinely nonzero cubic defect,
and 72 complete source mass-derivative identities with all 7,776 mass
marks. This includes 559,848 explicitly vanishing repeated-source
contacts and full saturation.

The computational output is an exact coefficient-evaluation program
and the full source/mass-mark circuit. It is not a full expanded
quaternion-polynomial compact-Haar integration. The distinct AI
review is separate from the author's alternative-formula check.

The [distinct AI mathematical review](review/independent_review.md)
accepts the analytic derivative and residual-budget theorems. Its
[independent exact checker](review/verify_independent.py) additionally
tests a different full noncommuting background, fundamental-matrix
gauge forces, every differentiated hopping entry on its selected
edges, and gauge covariance of all four linear and cubic spinors
across the thermal seam. The reviewer is `/root/milestone_route_audit`,
ChatGPT, GPT-6 Astra Pro. This is AI review, not external human
refereeing or formal proof verification.

## Remaining estimate

The determinant in the physical Ward mass and the complete residual
still require a relative bound on an admitted refining interacting
critical interval. The new absolute bound is volume dependent.
No B08, C14 or C15 completion point is claimed; Wilson remains 40/100.
The exact input files and their hashes are in `source_manifest.json`.
