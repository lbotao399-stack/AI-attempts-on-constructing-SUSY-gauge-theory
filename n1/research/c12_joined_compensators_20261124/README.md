# Joining strong compact collars: exact identities and connected bounds

**Wilson--Majorana C12/C13 research, 24 November 2026.**
Task [Issue 46](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/46),
continuing Issue 27. Scientific input:
`4afe352b91ec4deee2944fc347680fc0d9c4bc6d`.
Human operator: Li Botao (`lbotao399-stack`).
Authors and separately attributed AI reviewers: ChatGPT, GPT-6 Astra Pro.

This packet resolves the exact soft-label algebra and proves connected
fermion and correlated-Gaussian estimates at every finite collar order.
The estimates retain complete source polynomials and explicit local
costs. Their physical application still requires the stated source
envelopes, reference-density stability and analytic support estimates.
**C12 and C13 remain partial; no milestone point is added.**

## What is proved

| Result | Proof and precise scope |
|---|---|
| Exact soft-label expansion | [Binary labels](labels/exact_soft_labels.md): an exact partition of the original integrand; idempotent auxiliary gates; unrestricted exterior labels sum to one before absolute coefficient norms. |
| Analytic damping survives every coarse coefficient | [Good-weight damping](labels/analytic_good_damping.md): the existing radius retains half of the real damping, with the explicit twelve-coordinate factor. |
| Full strong Majorana collars join through trees | [Fermion cumulants](fermion/joint_strong_cumulants.md): all degrees, actual shifted fields, covariance attachments, unchanged replica Gram constant and a fully explicit tree count. |
| Correlated Gaussian product and pair estimates | [Density comparison](boson/correlated_collar_bound.md): exact marginal normalizers, local dimension costs and a two-collar connected factor, under a complete pointwise source envelope. |
| Correlated Gaussian connected estimates at every order | [All-order cumulants](boson/connected_cumulants.md): covariance-density interpolation on the partition-convex domain, degree-dependent complex Cauchy radii, and one decaying covariance factor on each tree edge. Hard indicators are never differentiated. |
| Soft bad weights retain a connected tail | [Soft-weight corollaries](boson/connected_cumulants.md): positive majorants inside the density integral give an explicit small factor per marked cell; the complete local envelope and fixed-law scope remain hypotheses. |
| Exact physical joining terms remain visible | [Fermion note, section 6](fermion/joint_strong_cumulants.md): the reference Pfaffian ratio and every term of the conditional-then-unconditional cumulant identity are retained. |

The forest formulas themselves are established external results, cited
at their exact theorem numbers. The contribution here is their
quantitative application to the full strong collar problem with the
repository's sources, radii, covariance metrics and compact domains.

## Two useful quantitative consequences

The symbols in the following formulas retain their definitions in the
linked proofs: `h` is the inherited fine-field reserve, `Lambda` the
covariance coefficient bound, `(5)(x)` the exact curvature compensator,
and `Gamma_i` the specified collars. For `n>=2`, the full conditional
fermion cumulant obeys

\[
 \|\kappa_{G_j}(F_1,\ldots,F_n)\|_{\rm attachment;,2,\rho}
 \le
 e^{48h^2\sum_i\sum_{x\in\Gamma_i}\|(5)(x)\|_s}
 \left(\frac{\Lambda}{h^2}\right)^{n-1}
 (n-2)!\binom{3n-3}{n-2}.
\]

The bosonic theorem retains its individual normalized cross-covariance
blocks `A_ij`. Apart from the fully written local envelope and tail
factor in its equation (5), its connected cost is exactly bounded by

\[
 \left(\frac{256}{\alpha}\right)^{n-1}
 \sum_T\prod_{\{i,j\}\in T}\|A_{ij}\|
             \prod_i\deg_T(i)^{\deg_T(i)/2},
 \qquad
 \sum_T\prod_i\deg_T(i)^{\deg_T(i)/2}
 \le(n-2)!\binom{3n-3}{n-2}.
\]

Here `alpha=1/(981504 pi^2)` is unchanged from the input stability
theorem. The actual covariance assumption is `||A||<=alpha/256`.
This gives connected edge decay without an assumption of independent
collar variables. It is still a theorem conditional on the complete
local envelope in equation (3), at fixed real coarse background.

## The first remaining physical estimate

The fermionic cumulants are sums of actual covariance/background atoms.
They are not functions of only the original geometric bad collars.
The bosonic theorem requires factors local in their declared bosonic
variables. An application must therefore prove a complete insertion
bound for those attachment atoms in the same joint norm, keeping the
strong source cost confined to where it is incurred. Enlarging every
strong collar along an arbitrary covariance path can introduce a
strong exponential cost along that path; the existing decay exponent
does not automatically absorb it.

In addition, changing the fermionic reference retains the exact fine
Pfaffian ratio. A soft-tail estimate under the original positive law
cannot be silently applied to the new normalized law. Coarse
derivatives of the changing law, all normalization terms, and intrinsic
background support must be controlled together. Spatial family sums
and later-depth scalar/scale compensation remain after those steps.

These are explicit unresolved estimates. Neither finite replay nor the
conditional all-order Gaussian theorem establishes them.

## Review and replay

Read [the independent joining review](review/independent_joining_review.md)
alongside [the independent boson and soft-weight review](review/independent_boson_review.md)
and [the separate damping review](review/good_damping_review.md).
The damping author does not independently review that lemma. Review
is by distinct AI agents, not external human refereeing or formal
verification.

From the repository root, the focused exact controls are:

```sh
python3 -I -B n1/research/c12_joined_compensators_20261124/labels/verify_soft_labels.py
python3 -I -B n1/research/c12_joined_compensators_20261124/fermion/verify_joint_strong_cumulants.py
python3 -I -B n1/research/c12_joined_compensators_20261124/boson/verify_correlated_collars.py
python3 -I -B n1/research/c12_joined_compensators_20261124/boson/verify_connected_cumulants.py
```

The soft-label verifier uses SymPy; the other script dependencies are
recorded in their source and the [verification manifest](verification_manifest.json).
All finite identities are distinguished from the written analytic
theorems. The singular full 12+12-coordinate control keeps a zero
scalar moment and a nonzero fully saturated source coefficient.
The four-cell soft-label replay includes every binary assignment and
every good/bad/free cylinder prescription. Full-cell Gaussian tests
retain the actual 732-coordinate cell count.

The [work packet](work_packet.md) records the original obstruction,
unchanged acceptance criteria, exact provenance, task boundaries and
author/reviewer allocation.
