# Scope review of the common multiplet gap implication

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** for the conditional Lean implication
[gap_of_multiplet](FieldMatch/MultipletGap.lean) lines 40–109.
I found no blocking mathematical error within this scope.
The review assigns no grade and supplies no human or cross-family approval.

| Frozen item | Git identifier |
|---|---|
| Base | d7ebde1970d4f4e2751d8981480fbb55891721dd |
| Reviewed commit | 5d6a8b42f5aec5cd768a437e32b9ed1ce9c0c2e9 |
| Root tree | 5307df9e7d8bdcf1af19931a3e8afcb9581dedb9 |
| FieldMatch tree | e215e902c87f91e2bd32e069bbe30f60ae8800ab |
| MultipletGap.lean blob | 9e2757822327edf937cadbc07a60ef2c9cc22786 |
| Physical fields | 7b72523421c6cbf519dd818ef1742df0d329fef5 |
| Operator transfer | 03b11175347e48548a4370d8c6b165182f017add |
| Strict spin | ce5ad8dd8c53563b3724c22ac87cefa64a8a72f8 |

## Common core, fields and mass threshold

Both presentations use the same Hilbert space and the smooth submodule
of the given joint spectrum. Equality of the two superalgebras is an
input. [SameMultiplet](FieldMatch/SameMultiplet.lean) transports the
point multiplet along that equality. The two energy cuts coincide
for every nonnegative threshold by uniqueness for the same time
generator. In [AxisMatch](FieldMatch/AxisMatch.lean) the derivative
of the first slot contributes the conjugate of the imaginary unit.
Symmetry of the generator cancels the second slot. Evaluation at
the endpoints and exhaustion give the sign in
$m.U(\mathrm{coordinates}\,w)=J.\mathrm{move}(-w)$.
[PhysicalMatch](FieldMatch/PhysicalMatch.lean) first identifies the
compressed Hamiltonians on the core and then on the Hilbert space.
At zero energy [SpinCompact](FieldMatch/SpinCompact.lean) uses the
unique vacuum line. No choice of common vacuum phase is needed.

[GradedLabels](FieldMatch/GradedLabels.lean) requires both graded
compact readings and representatives for every label, including
the central spin and statistics conditions.
[ResolvedPoints](FieldMatch/ResolvedPoints.lean) preserves the
energy blocks, compact actions and locality predicate.
[PointMatch](FieldMatch/PointMatch.lean) uses uniqueness of the
continuous value at the origin after splitting complex tests.
This identifies the regular extension on arbitrary smooth vectors.
It does not identify an arbitrary unregularized form away from
finite energy. The inverse descent phase in the real charge
cancels the phase of both rotated actions. The compact derivative
carries the minus sign from differentiating the test.

[GeneratedProbes](FieldMatch/GeneratedProbes.lean) constructs the
centered scalar, ray current, transverse one-form and moving primitive
using the same real smears. The unit contributes exactly the integral
of the test. For probe spinor $z$, the ray current uses $\bar z$ and the
one-form uses $z$ as in [SpinRows](FieldMatch/SpinRows.lean). The exceptional component
is the rotated quartic of the same multiplet.
With zero for even and one for odd, the four parities, boost
weights and low-energy powers in
[FourWeights](FieldMatch/FourWeights.lean) and
[FourPowers](FieldMatch/FourPowers.lean) are respectively
$$
 (0,1,1,0),\qquad (0,3/2,1/2,2),\qquad (2,5/2,5/2,3).
$$
The three estimates passed to [SixProducts](OperatorTransfer/SixProducts.lean) are
the first, third and fourth. The ray estimate is also derived there.

For one $d>0$, the physical projection acts as
$s.P(d)w=\langle s.\Omega,w\rangle s.\Omega$, both compressed
Hamiltonians vanish at $d$, and the second cut has the vacuum
line as range. Every stated projected tensor value vanishes at
$2d$. For a point $z$ of either joint support,
$$
 z=0\quad\text{or}\quad (z.1)^2-\|z.2\|^2\ge d^2 ,
$$
where the two entries are energy and spatial momentum. Positivity
is explicit for the physical support and follows from the given
future cone for the other. This is one sector, including odd states.
There is no uniformity claim over sectors and no equality of spectral
measures in the conclusion.

## Trace freedom and the auxiliary scalar

For [TraceKernel](FieldMatch/TraceKernel.lean) subtract the canonical
tensor with metric correction zero from the symmetric stress. The
nonzero factor $2i\kappa$ cancels. For the difference $K$, the
polarizations $(1,0),(0,1),(1,1)$ force the two equal dotted
components to vanish and the mixed pair to be alternating.
Symmetry then forces the undotted pair to be alternating. Thus
$$
 K(u,v)=g(u,v)K((0,0),(1,1)).
$$
As an independent check, I reduced the polarization matrix over
the rationals. It has rank 9 on 10 symmetric components, with
the supplied metric in the kernel. Without symmetry the rank
is 12 on 16 components. [TracePolynomial](FieldMatch/TracePolynomial.lean)
uses the zero metric correction only inside the projection.
Compact conservation and the stress translation law stay on the
original measured stress. The axial identification retains its
component sign. No vanishing physical trace follows.

In [ScalarShift](FieldMatch/ScalarShift.lean) the auxiliary angular
word gains a constant term with coefficient $\eta-\xi$ and field
$\mathrm{one}$. Its separated test gains exactly the same evaluation.
The remainder is unchanged. The finite part preserves constants, so
$$
 \mathrm{part}(\mathrm{add\_scalar}\,\Phi\,(\eta-\xi)\,\mathrm{one})
     -\eta\,\mathrm{one}
 =\mathrm{part}(\Phi)-\xi\,\mathrm{one}.
$$
The extra term in the descent vanishes by moving the derivative
to the constant field. The proposition selecting the primitive
is unchanged, so the chosen primitive agrees by reflexivity.
[TensorShift](FieldMatch/TensorShift.lean) keeps both collision
outputs and the actual compact site. Choosing $\eta=v^2$ uses
the assumed nonzero vacuum value $v$. This proves no identity
between the original undifferentiated coefficient and $v^2$.
The auxiliary constant field lives in the collision space. The
normalized unit of the physical chart is a separate input.

## Residual physical work

The continuum sectors, vacuum uniqueness, generator and charge
laws, graded locality of the bounded graph projection corners,
Hilbert cyclicity, Ferrara–Zumino data, the normalized unit,
graded identifications, spin matching, cap lift, symmetric stress
identity, tested stress and axial identifications, conservation,
stress action and nonzero scalar vacuum expectation remain hypotheses.
The vacuum graph equation uses the supplied ground state.

The same angular data, finite part, cut maps and collision output
functions must work for every probe of every covered finite chart
set. Inner expansion witnesses may depend on the probe.
[StressProbes](FieldMatch/StressProbes.lean) uses the two finite
requests of [SingleRequests](OperatorTransfer/SingleRequests.lean).
Read the comment at [StressGap](FieldMatch/StressGap.lean) lines
6–9 narrowly. No separate tested six-product bound or timelike
suppression estimate is assumed. The
[tensor expansion](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/TensorExpansion.lean)
still contains substantial analytic hypotheses. These include
the scalar descent after subtraction, angular motion, Wilson
words with decaying remainders, polynomial cut bounds, the
weight-two primitive point expansion, higher tensor realizations
and matching to the actual inward product expressions. The
theorem supplies no construction of these data on the original
continuum and volume limits.

## Independent checks and trust boundary

I inspected the frozen changes with `git show` and
`git diff --check`. The change from 597306e070eb951db37dd91bd8cfab7aff6a28f2
removes two trailing blank lines and updates the corresponding pins.
I used the second local replay, match2, with the trusted incremental
union joint1. I did not rerun the Lean build or count the separate
in-progress clean replay as evidence.

Using Python 3.13.2 with `-I -B -W error`, independently of the
two new drivers, I read the frozen blobs with `git cat-file --batch`,
recomputed the source hashes for 1,302 distinct modules, reconstructed
the two generated parent imports and checked the 37-module import
closure from MultipletGap. I compared all 1,304 recorded source and
log entries, read all 6,338 reported theorem names and axiom sets,
and rehashed the 1,269 parent objects against their local manifest.
The endpoint report in the joint import agrees with the isolated
one. All 119 new reports use exactly `propext`, `Classical.choice` and `Quot.sound`.
The 6,219 parent reports use subsets of those three.

| Evidence | SHA-256 |
|---|---|
| Matching source manifest | 738ca0e5691acb4eeff0f9045e15ef8f2fe2290db968eafaea851e10e377e0c2 |
| Parent inputs | 9ffe194a6945ec11639c35298f9eae103f8d6d7d9083fcb3dcb373d63b6069e0 |
| Parent audit | 45fab8b1b1f62dea831e3387c660b10059b86a992b8bfa1b36474a04cbb44bcf |
| Matching inputs | fca1a6b7ea4ec27a548cd868f43c4edf3c22f090a60410515997b22cecfe9670 |
| Matching audit | 8c0fb7987279ba5aeaf185b4118dae3a98cb3457bab9cf1ed89b199d5cdb9ce2 |

The [union driver](FieldMatch/verify_union.py) and
[matching driver](FieldMatch/verify_match.py) use Lean 4.19.0,
commit 6caaee842e94, with `-j1 --trust=0` for the new modules.
The pinned inputs and reports constrain the replay. The local
object manifest cannot independently authenticate the origin of
the imported objects. The trusted flags require a trusted prior
build. For an independent build omit both cache flags and use
the locked dependency environment. The source-only mode does
not check proofs. This review covers the new implication and
its interfaces. It does not reprove all parent mathematics.

Signed by OpenAI Codex GPT-6 /root/heat_audit under Li Botao,
28 December 2026 UTC.
