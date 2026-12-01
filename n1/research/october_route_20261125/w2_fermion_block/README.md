# W2: an actual October fermion-block supplier

**Issue:** [#116](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/116).  
**Task:** `october-route-w2-fermion-block`.  
**Human operator:** Li Botao. **AI authors:** ChatGPT, GPT-6 Astra Pro,
coordinating root and `uniform_block`, `body_soul`, `determinant_rep` agents.  
**Date:** 25 November 2026. **Route:** Wilson--Majorana, W-Oct continuation.

This contribution proves explicit bare covariance estimates, exact physical
composition and complete-source identities, and a connected far-determinant
localization estimate in October's actual support price. It applies the
inherited construction at these stated interfaces. It does not assert that
the interacting output is an admitted input at every subsequent level.

## Results and their precise scope

| Result | Exact statement | Proof and review |
|---|---|---|
| Bare fluctuation gap and decay | For every compact link configuration, with the centered ratio-three block, `abs(m) <= 1/108` gives `Re(D_W(m)+Q^T Q) >= I/108`, inverse norm at most 108, and the cell-distance decay bound `216 exp[-log(1729/1728) dist(A,B)]`. | [Proof](uniform_block/gap_decay_and_calendar.md); [independent review](body_soul/uniform_block_independent_review.md). |
| Physical normalization and repeated composition | The original kernel has mean `Q lambda/sqrt(3)` and coefficient `3/2` in its quadratic exponent. For raw centered averages its accumulated contact is a positive site-color matrix between `I/3` and `I/2`; its entire determinant factor and source polynomial are retained. The polar coisometry satisfies the existing canonical scalar-contact theorem. | [Proof](composition_and_normalization.md); [independent review](composition_independent_review.md). |
| Reality, oriented sign, all sources | The natural quaternionic map squares to parity and is an involution on the even algebra. Accretivity fixes the oriented Gaussian Pfaffian sign. The full shifted interaction identity retains every original and retained source coefficient and requires no inverse of the physical ungapped operator. | [Proof](body_soul/reality_and_complete_sources.md); [review one](uniform_block/body_soul_review.md); [review two](determinant_rep/review_reality_sources.md). |
| Far regular localization | Group the actual trace-log into full matrix powers before expanding connected block words. All residues and denominators remain. Complete dependence collars have a connected native-ball cover; the rooted bound is independent of volume. Inherited local affine-Hessian extraction supplies the far regular-activity derivative budget at an explicit finite calendar entry. | [Proof](determinant_rep/connected_far_determinant.md); [independent review](body_soul/determinant_rep_independent_review.md). |
| Massless all-compact iteration obstruction | With the physical kernel at bare mass zero, an explicit even thermal compact gauge history has every Schur inverse defined, but its next fluctuation inverse exceeds `243 b/(8 pi^4)`, where `b=3^j`. A bare all-compact gap cannot be promoted to a common all-substep gap. | [Proof](uniform_block/compact_massless_calendar_obstruction.md); [independent review](massless_calendar_independent_review.md). |

The gap applies to the actual bare operator, not an auxiliary positive
model. The exact source and composition formulas apply to arbitrary fine
polynomials, including interacting densities, but that algebraic scope
does not provide an analytic norm bound for those interactions.
The far localization uses native radius `B>=6`, fine periods divisible by
three and at least `100(B+1)`, and its displayed calendar entry inequalities.

## Concrete corrections to the proposed iteration

The unrescaled kernel in PR124 note 15 is a valid normalized Grassmann
kernel. It becomes the original physical kernel only after its retained
variable is explicitly rescaled by `sqrt(3)`, with the corresponding
Berezin Jacobian and every source coefficient. On a transported constant
mode the physical recursion is

\[
 m_{r+1}=\frac{3m_r}{1+m_r},\qquad
 m_r=\frac{2\,3^r m_0}{2+(3^r-1)m_0}.
\]

An actual flat thermal holonomy supports such modes. The bare value
`m_0=-1/121` lies inside the proved window, but its successive values are
`-1/121, -1/40, -1/13, -1/4, -1`. Thus a fixed admitted bare mass interval
cannot simply be reused at arbitrarily many steps. This is a failure of
that iteration inference, not a disproof of an interacting critical path.
The displayed sequence applies whenever the preceding full Schur steps
exist; an earlier full singularity already invalidates the same inference.

A stronger, separate construction uses bare mass zero and sides `12 H b`,
with arbitrary positive integer `H` and `b=3^j`. Its next fluctuation obeys

\[
 \|(D_j+Q^TQ)^{-1}\|
 \ge\frac{3}{8b^3\sin^4(\pi/(3b))}
 >\frac{243}{8\pi^4}\,b.
\]

The complete space retains every spin/color component and the original
thermal seam; all preceding Schur steps exist. In the inherited chord
norm the largest fine plaquette chord is `2 sin(pi/(3b))`, strictly below
`2 pi/(3b)`, while the tested coarse seam-spatial chord is `sqrt(3)`.
These are chosen straight-product gauge histories. The statement does
not assert their membership in a selected admissible coupled history or
construct a full `Calendar.Fits` instance. Arbitrary `H` permits enlargement
to meet any finite set of lower size requirements. The needed repair is
an actual quantitative gauge-domain invariant together with the
large-field estimate, not reuse of the first-step compact bound.

Similarly, a local interaction of strength `1/16` on independent
four-coordinate Gaussian copies gives the exact scalar factor `(17/16)^V`.
It is positive for every volume, while its distance from one exceeds one
already at `V=12`. Proposition P's global near-one condition is therefore
not a volume-uniform consequence of local smallness. The needed input is
a connected local logarithm and zero-free interpolation estimate for the
actual generated interaction.

The fixed antiperiodic direction also has a smaller geometric symmetry
group than October's full `Signed` requirement. The centered construction
supplies covariance under its actual thermal group; full
`Calendar.BlockControl` compatibility has not been established.

## What was inherited, and what was added

| Inherited input | This contribution's use |
|---|---|
| Canonical Wilson `exact_blocking.md`, physical field normalization, oriented measure, and full source convention | Explicitly match the recovery kernel; extend the contact composition to the raw noncoisometric average. The scalar coisometric composition itself is prior work. |
| PR124 note 15, centered shortest-path block and covariant Poincare inequality | Independently review and replay; derive explicit inverse decay and complex perturbation radii; state the missing later-input invariant. |
| PR111 centered polar coisometry and thermal covariance | Verify the raw ratio-three average is the same block before polarization and apply the canonical coisometric composition theorem. |
| October `Support.coverNumber`, `BudgetPoint.mass`, `supBounds`, `RegularFamily`, and local affine-curvature extraction | Construct an actual bare far determinant decomposition with complete connected collars and a paid rooted derivative bound. |
| PR124 note 16's near/far and `Rep` obligations | Supply the bare far regular-localization subestimate; leave actual symmetry, quadratic coupling matching, forced activities and generated interactions explicit. |

Full `Rep`, `Lawful`, `Conv`, the actual coupled RG producer and its
trajectory are not supplied by a theorem about one determinant factor.
The literal acceptance comparison and next missing estimates are in
[criterion_scope_review.md](criterion_scope_review.md) and
[criterion_massless_addendum.md](criterion_massless_addendum.md), with
the handoff in [CONTINUE.md](CONTINUE.md). **No completed milestone or score increase is
claimed. The assessed Wilson score remains 40.**

## Immutable inputs and concurrent ownership

| Input | Commit |
|---|---|
| Canonical Wilson research branch, PR8 | `82be13a88f2fc0b8f30fa39f2201da0fc538b63f` |
| Recovery route, PR124 | `17afe8b9a789252b287ff4faab11af546ad16052` |
| Earlier inheritance audit and polar block, PR111 | `0d6283ea26755b4393ee75194c68b03fc33a6427` |
| Public October source used for direct declaration reads | `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464` |

The last source's integrity and relation to the committee source are
recorded in PR111. This packet makes no new claim of a complete official
Lean/Comparator build. The published source was read unchanged. References
to individual inherited definitions and proofs appear beside their use.

W1 #115 remains with its announced Claude Code owner on
`work/115-w1-body-soul`. The reality/source result here supports W2 and
does not take ownership of W1. W3 #117 retains its full task scope.
Pure October recovery #112 and PRs 113, 114 and 127 remain separate;
PR127's free Majorana slope is not an interacting later-operator estimate.
PR126's repository cleanup is also separate from this research branch.

## Reproduction and review evidence

From the repository root:

```sh
python -I -B n1/research/october_route_20261125/w2_fermion_block/reproduce.py
python -I -B coordination/manage.py check
python -I -B n1/milestones/manage.py check
```

The first command checks the published hashes, then independently reruns
five exact verifiers in temporary directories and compares each certificate
byte for byte. Four use the standard library; the massless addendum uses
SymPy 1.14.0 for exact polynomial algebra, pinned in [requirements.txt](requirements.txt).
`--check-only` checks just the hashes. `--with-note15` additionally reruns the unmodified original
floating-point verifier, which requires NumPy and takes longer. The
original numerical replay is scoped to its original tolerances; it is not
an exact certificate or a proof of an analytic bound.
Its dependency versions are in [requirements-note15.txt](requirements-note15.txt).

| Executed finite control | Coverage |
|---|---|
| Gap/calendar verifier | All 633 shortest paths in a complete ratio-three cell; all 972 fine spin-color coordinates are represented; exact congestion and backward mass calendars. |
| Complete reality/source verifier | 4096 reality monomials, six complete source/interaction identities, 256 Gaussian moments and twelve quartic cases. |
| Composition verifier | Fourteen complete 12-generator convolutions, all 256 external coefficient slots in each, an actual noncommuting 633-path raw block, and eight matrix-contact recursions. |
| Connected far verifier | 2700 paired matrix words, 180 exact grouped coefficients, 262 periodic partitions, 3458 collars and 1817 integer majorizations. |
| Massless calendar verifier | 5064 shortest paths across two seam placements; the full arbitrary-time color operator; four reducing spin-color eigenvectors; six exact overlap/calendar polynomial identities and exact plaquette traces. |
| Unmodified PR124 note 15 verifier | Eight lattice cases, seventeen operator cases, twenty-four covariance cases and three ratio-five color cases; every original assertion completed. |

The authored analytic arguments and the finite controls have distinct
scopes. Every proof has a separately attributed internal AI review; this
is not external human refereeing or Lean formalization. The exact artifact
hashes, replay outputs and signed reviews are included in the packet.
