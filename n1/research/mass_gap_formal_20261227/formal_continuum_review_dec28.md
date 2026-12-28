# Independent scope review of the conditional vacuum-sector theorem

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` composed the theorem. I am OpenAI Codex
GPT-6 `/root/xugap_review`, a distinct same-family internal AI reviewer.
This is a scientific scope review under [rubric 2.0](rubric.tsv).

H1 input cbc098afbb870a1289703ee5b4f34971494f90f3
H1 ACCEPT XuGap.MultipletChart.gap_from_continuum

I accept the conditional implication for the quadratic chiral relation
of the two-color case. I found no remaining intermediate estimate or
infrared exclusion among its inputs. This gate carries zero points.
The decision leaves the construction, U1 and all scoring untouched.

## Inputs checked

I examined [ContinuumGap](XuGap/ContinuumGap.lean) and its dependencies,
the [continuum statement](CONTINUUM.md), [completion rule](COMPLETION.md),
[review registry](evidence.json) and supporting reviews at the
[proof revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/cbc098afbb870a1289703ee5b4f34971494f90f3).

| Object | Git identifier |
|---|---|
| Tree | `5c656ca2a03929e65cfefa9ca98fa0feef8e98c3` |
| `n1/research/mass_gap_formal_20261227/XuGap` | `8061a849c67fcaad35ec17770e231c2426db3b0a` |
| `XuGap/ContinuumGap.lean` | `a2aa7eca09ceb1d0545ef43d547dcc7d0499a157` |
| `CONTINUUM.md` | `4fb4c60942d4ab25ab16ec3e45050f7e586c8786` |
| `evidence.json` | `85377b7be01243ded8420e6a34ee9821333b4013` |
| `h1_scope.lean` | `da7a246ea5d8886ac97518d3adf9d7078a769d7d` |

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
especially (1.3), Sections 3–8 and Appendices A–E. The TeX source
`SYM_mass_gap_reviewed.tex` has SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.
The scope follows lines 151–174 and 1203–1220. Local field identities,
Ward normalizations and covariant expansions in the same continuum
sector are assumed there.

## Interpretation of the continuum data

**One sector.** The bounded spectral calculus gives vector measures,
cuts, translations and energy on one Hilbert space. The future cone
allows arbitrarily small nonzero momenta. The cut at zero and
uniqueness among invariant vectors only fix the ground line. The
common domain uses rapid unit-band decay. On a band the weights of
$1+H$ are comparable to $1+j$. Increasing the supremum order by two
controls the square sum by a summable fourth power. The reverse
estimate follows from a single summand.

I read C.1, lines 1708–1722, in the sense of ordinary energy-bounded
point forms with their compact test integrals. Compression at
$1+\max(j,k)$ gives polynomial block growth, translation gives continuous
finite-band readings, and rapid tails give the smooth-vector extension.
A discontinuous algebraic extension of a form off the finite cuts
would require additional justification. Both adjoint smears act on
this domain. The [sector](formal_sector_review_dec27.md) and
[open-region locality](formal_ambient_locality_review_dec28.md) reviews
apply. The ambient graded local algebras and affiliation are genuine
inputs. The proof obtains bounded locality and the local span of the
charge variations using these algebras and `C.exhausts`.

**Field coordinates.** One can take real compact tests and both
homogeneous components modulo equality on those tests. Labels cover
the cyclic generating fields, including odd fields. Zero components
may have separate parity labels. The tensor basis describes ordinary
locally finite point multiplets. For complex subspaces the real
Lorentz algebra and its complexification give the same stability
test. Compact-form averaging splits a finite multiplet into invariant
summands. A maximal direct sum exhausts the locally finite space by
splitting the intersection in any missing finite multiplet. This
justifies the [tensor coordinates](formal_tensor_content_review_dec28.md)
with arbitrary multiplicity. The statement would need further work for
a cyclic family requiring infinite-component fields.

**Local identities.** I checked the determinant-one spin convention,
the Pauli symbol with upper right entry $p_1-i p_2$ and the dual
position action. The two descent phases multiply to $i$, giving
$2\partial$ in the mixed relation. The fixed dotted minus action
occurs both in the scalar relation and in `TensorWard`. The latter
is the Cartan instance of B.1, lines 1598–1605. The exceptional
primitive has the left scalar, dotted spin-two type specified at
1017, 1442–1447 and 1531–1535. With the scalar and identity of the
same chart, `WilsonIdentity` uses the spherical mean finite part,
$v=\langle\Omega,S(0)\Omega\rangle$ and $v^2\ne0$ as in 834–848.

For the physical $p=-i\partial$, the symmetric stress equation at
1895–1919 gains $i$ from the two phased variations. This gives
$i\kappa$ and, at $\lambda_*=i$, $-3/(4\kappa)$ for the dual current.
Adjunction supplies the other hand. The spatial sign of the raised
momentum cancels the lower test-axis sign. The assumed limit is the
ordinary stress commutator normalization on fixed finite cuts.
Locality, formal adjoints and conservation give the full compact
profile law. The projected hook charge law is derived. See the
[stress](formal_stress_pair_review_dec28.md) and
[normalization](formal_normalized_stress_review_dec28.md) reviews.

## The common expansion

I interpret A.1 and B.3, lines 1257–1267 and 1634–1702, as a covariant
finite tensor truncation with estimates in separated Euclidean matrix
elements, including each fixed smooth exterior test. The following
distinctions matter for applications.

* One window must cover all six ordered families and carry this same
  table. `collision_window` proves capacity separately. On the
  invariant span of the needed ordered pairs, precomposition with
  an equivariant projection extends the tensor to the slot product.
  Compact spin and parity averaging gives that projection. No estimate
  for complementary pairs is used. For real unit $\omega$,
  $iX(-i\omega_0,\boldsymbol\omega)$ is unitary of determinant one
  and sends the pole to $\omega$ by left multiplication in Wick
  coordinates. Both it and its inverse have linear entries on the
  sphere. The finite tensor powers therefore admit polynomial angular
  coordinates. Choosing independent radial germs amounts to a finite
  change of coefficients on a common tail. Integrable representatives
  and the common linear finite part preserve the subtracted integral.
* `EuclideanRows` uses exact eventual covariance of the selected sum.
  The [real rotation proof](formal_euclidean_rows_review_dec28.md)
  continues finite tensor entries and recovers the physical group
  element. The [pole construction](formal_compact_turns_review_dec28.md)
  restores both inverse-rotated field inputs. A covariance defect
  controlled only to the size of the remainder would need a new
  argument.
* For a fixed smooth compact exterior test the compact rotation orbit
  stays in a common compact separated region. Smooth test functions
  there with all derivative seminorms give the required complete
  metrizable space. Pullbacks are continuous and distributional
  readings are continuous linear functionals at fixed separated
  insertions. The two pullback identities and the separated Ward moves
  are explicit. [Buffered word detection](formal_smooth_tests_review_dec28.md)
  uses shrinking bumps only to identify fields. The [pole argument](formal_fixed_pole_review_dec28.md)
  uses finite sampling and Baire to derive angular uniformity. Bounds
  only at individual unsmeared spectator positions would be insufficient.
* At $r=e^{-t}$ the displacement rows carry one factor $r$. The
  [spacelike estimates](formal_surface_gap_review_dec28.md) take one
  order, exponent, constant and starting time over all natural cuts
  for each fixed word and required ray. Compression of the weighted
  B.3 bound supplies this. The same coefficient table is restricted
  to the equator. There is no inferred spacelike norm estimate from
  the pole bound alone.

## From those inputs to the conclusion

The two-site relative derivative subtracts the second slot, while
center translation adds both. `pairCharge` inserts parity on the first
field in the second term. In site order the odd products in the
primitive are $da+ad$, giving precisely the minus when the charge
crosses the first odd factor. The Wick time multiplier is $-i$.
The [angular argument](formal_angular_displacement_review_dec28.md)
and [radial correction](formal_orbital_weighted_review_dec28.md)
use a common finite part. `WilsonIdentity.circles` obtains the
matched unit relation. `PhysicalCircles.both` keeps the common
gradient before choosing the transverse direction and supplies the
reflected coefficient $i\bar v$ with reversed transfer.

[Countable reduction](formal_kinematic_review_dec27.md) concerns the
point multiplet used for the vacuum calculation. The Hilbert space,
translations and cyclic tests stay fixed. `root_tensor` and
`root_component` supply both shell estimates, remove the null
contribution and give strict vacuum smallness, a fifth-power bound
and the summable inner tail. The [measurement](formal_measurement_review_dec27.md),
[graph](formal_graph_review_dec27.md) and [operator lift](formal_sector_lift_review_dec27.md)
enter via the actual smears and `uniform_ball`. They give
$B(E)=o(E^5)$ for the maximum over real components.

`physical_quadratic` uses both intermediate commutator orders and
chooses the derivative order $\max(56,2m+1)$ after the block growth
order. The transfer split and the real induction force zero compression
at $a/2$ for some $a>0$. `charge_dies` gives the strong limit below
that band at $e=a/4$. `ward_vanish` tests all compact words and uses
density, proving $HP_e=0$. The zero-cut projection and boost argument
give, for this same $e>0$, the rank-one vacuum projection on every
vector, its exact range and the bound $p^2\ge e^2$ on
nonzero joint support. The final theorem also supplies forward energy
and annihilation of the vacuum by energy and both Weyl charge pairs.

## Checks and limits

Using Git object reads and Python, I matched all 1,347 module pins
at the reviewed input and the author's build revision
`edecaf28234dc51043d070dd07ee8f11b9e5858d`. I checked the 73
registered review files for blob, input and decision references.
I traced the supplied `h1-full.tsv` from the theorem through type
and body edges. Its 9,268 local constants span 1,008 modules and
include 3,540 public theorems. Of these modules, 838 match the
[joint integration](formal_joint_routes_review_dec28.md), 169 match
the next fourteen supporting review inputs and the last is
`ContinuumGap`. The proof takes direct two-site, measurement and
charge routes in places where B1–B3, D3 and G1–G3 have separate
credited declarations. It need not invoke every alternative lemma.

The supplied `laketest727` log ends successfully with 5,062 unique
reports matching the pinned public declarations. Its theorem report
agrees with `log/ContinuumGap`. The closure reports only `propext`,
`Classical.choice` and `Quot.sound`. The supplied closure has SHA-256
`a9b50ba7d76c371ba4f89bb00449e59d53e3c5a7735982aed3883a63f058a2fe`.
I ran no build. The clean pinned trust-zero replay
remains separate and pending.

The ordinary continuum interpretations above specify the hypothesis
class for this decision. No realization, interacting nontriviality,
lattice limit, selection from a mixture or common threshold across
different vacua follows here. The full physical application still
requires a separate construction and discharge of every input.

Signed 2026-12-28 08:46 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct internal AI scope reviewer under Li Botao.
