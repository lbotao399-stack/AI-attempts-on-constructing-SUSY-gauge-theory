# Disintegrating completed products on the original vacuum sectors

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November inputs including the profile and support
estimates of Proposition 118.6 and Lemma 118.7 on pp. 954–955,
and the cited adjoint estimates. The donor's (126.22) on
pp. 1038–1040 uses separation. Only the adjoint Products
prescription will be used at coincident arguments.

* [Center (1)–(4)](overlap_diagonal_density_center_dec26.md)
  **affe0b5d61507114c7eec2b98d59a63fd796f69a**.
* [Slab (1)–(5)](overlap_diagonal_density_slab_dec26.md)
  **3baf44b89977cfbce4ebb808ea7e96fdb85e9341**.
* [Local (1)–(4) and corollary](overlap_diagonal_density_local_dec26.md)
  **35515869cc1bde938293cc00fcd9a11ad9090df2**.
* [Operators §§1, 3–7, (1)–(10), (19), (24)–(28)](overlap_schedule_operators_dec26.md)
  **5fdc4007b02847b5bae766d53876d553a19fee4e**.
* [Sectors §§1 and 4, (1a), (2)–(6), Theorems 1–5](overlap_schedule_sectors_dec26.md)
  **6796a9758621aeedf3eb7ae0f3dc992f681d19de**.
* [Positive energy (1)–(6)](overlap_full_action_cone_dec26.md)
  **bcb145815c642316efb7af87b585df84a3adaf51**.
* [Covariance (1)–(5)](overlap_full_action_covariance_dec26.md)
  **1557853631869268666bd7bf68d3ff42cfce6106**.
* [Spacetime §§1–4, (1)–(6)](overlap_full_action_spacetime_dec26.md)
  **96ff6408c49d9aea6939e35f77c443f345327355**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.

## 1. The operators on a single set of full measure

Use the hypotheses of Center on the same massless
adjoint Majorana overlap with periodic SU(2) links,
four antiperiodic spin axes and trivial center
background. The microscopic limit at fixed period
and the selected period limit retain all saturated
coefficients and the one original vacuum normalization.
This note concerns local polynomial products.

Use Sectors (4) for the Hilbert space $\mathcal H$
of Local. Write $\mu$ for its probability measure
on $\Lambda$, $\lambda$ for the sector, and
$\mathcal H_\lambda,\Omega_\lambda,H_\lambda,
\mathbf P_\lambda$ for its Hilbert space, unit
vacuum, Hamiltonian and momentum. These are the
same sectors as for the real-time fields by Center
(4). Use $\mathcal Z$ for the algebra of all
diagonal bounded multipliers and $\mathsf E_0$
for the projection to zero energy. Sectors
Theorem 3 and the forward cone give
$$
             (\mathsf E_0)_\lambda
                    =|\Omega_\lambda\rangle\langle\Omega_\lambda|
                         \quad\text{almost everywhere}.
                                                                    \tag{1}
$$

By Center (2) each completed slab operator
$\mathbf O(E,\tau)$, for positions strictly in
$0<x_4<\tau$, is decomposable. Its fiber
$\mathbf O_\lambda(E,\tau)$ has norm at most the
global norm almost everywhere. Here we use the
bounded direct integral theorem on the separable
space of Sectors. Concretely, a bounded operator
commuting with the indicator of every measurable
set acts on each member of a countable fundamental
family of square-integrable sections. For every
rational complex combination the squared norm
inequality holds integrated on every measurable
set, hence pointwise off a null set. Taking all
combinations gives a bounded map on a dense
subspace in each fiber, with a unique extension.
Multiplication by simple functions and density
give the original operator. This also proves
uniqueness up to null sets. Sums, products and
adjoints of bounded decomposable operators are
computed fiberwise.

The following choices can be made **simultaneously**
with Sectors Theorems 1–5.

* Use the countably many finite lists of basis
  components at finite tops, rational slab widths,
  compact rational boxes or finite unions of them
  in the open slab, and countable dense sets of
  smooth tests there. Include finite rational
  complex combinations, products on separated
  intervals, reflected tests, rational translations
  with margins and the empty words. Use an exhaustion
  with larger boxes for tests on boundaries.
* On each such compact set Slab (2) gives a bound
  by a fixed finite test seminorm. Take the fiber
  norm bounds simultaneously, also for differences.
  The continuous extensions agree on overlaps by
  including dense tests on intersections and using
  the bounds in a larger compact set. The extension
  is still a representative of the global operator
  by norm convergence. In particular
$$
       \|\mathbf O_\lambda(E,\tau)\|\le
       \|\mathbf O(E,\tau)\|\le C\|\Phi\|_{C^r}                      \tag{2}
$$
  for the joint test $\Phi$, with the order and
  constant of Slab. Finite-dimensional linearity
  extends the field components. Include both
  presentations of Covariance (5) and all terms
  of their finite changes.
* The empty product is $e^{-\tau H_\lambda}$.
  For the same $E$ and a larger width $s$ one has
  $\mathbf O_\lambda(E,s)=
    \mathbf O_\lambda(E,\tau)e^{-(s-\tau)H_\lambda}$
  at rational widths. Thus for arbitrary width
  choose a smaller rational one above the top of
  the support, and multiply on the right by the
  remaining heat. This is independent of the
  smaller choice. Norm continuity at positive heat
  time gives (2) for every width by passage from
  rational ones. On a compact support and nearby
  widths the same smaller rational choice works.

On this same set we have, for compact insertions
$E,F$ in slabs of widths $\tau,s$ respectively,
$$
 \begin{aligned}
 \mathbf O_\lambda(E,\tau)\mathbf O_\lambda(F,s)
   &=\mathbf O_\lambda(E\,T_{\tau e_4}F,\tau+s),\\
 \mathbf O_\lambda(E,\tau)^*
   &=\mathbf O_\lambda(\Theta T_{-\tau e_4}E,\tau),\\
 \mathbf O_\lambda(T_{\mathbf x} E,\tau)
   &=e^{-\mathrm i\mathbf x\cdot\mathbf P_\lambda}
        \mathbf O_\lambda(E,\tau)
             e^{\mathrm i\mathbf x\cdot\mathbf P_\lambda}.
 \end{aligned}                                                       \tag{3}
$$
Here $e_4$ is the time direction, $\Theta$ the
time reflection with reversal and $T$ the indicated
Euclidean translation. The identities hold on
the common core of Positive energy §4 and hence
as bounded operators. Pass first to the countable
data, then use (2) and the strong continuity of
translations. Strict margins permit the rational
approximations. The same argument gives Slab (3)
in every fiber. Exact linear relations on lists
and joint tests with continuous operations and
open support conditions pass by this procedure,
provided they are operator identities on the
original space. For instance for two separated
groups in a single slab the product specified by
the completed list agrees with the juxtaposed
groups. The first line of (3) asserts operator
composition only when consecutive time intervals
are used.

## 2. The functional and its reflection space

For an arbitrary compact product $E$ put all
positions into an open time slab by a translation
$T_{t e_4}$ and choose a width $\tau$. Define
$$
       \omega_\lambda(E)=
        \langle\Omega_\lambda,
             \mathbf O_\lambda(T_{t e_4}E,\tau)
                                  \Omega_\lambda\rangle .
                                                                    \tag{4}
$$
Lengthening the slab at either end adds heat
next to a vacuum by (3). Any two intervals containing
the supports in the original coordinates are in
a common longer one. Thus (4) is independent of
the choices, invariant under all translations and
normalized at one. The adjoint identity follows
from (3). The original $\omega(E)$ equals the
integral of (4) against $\mu$ by the common
operator decomposition. There is no change in
the single-field mean subtraction or the contact
coefficients upon taking (4).

For positive supports define
$[E]_\lambda=\mathbf O_\lambda(E,\tau)\Omega_\lambda$
with any sufficiently large $\tau$. Apply (3)
with the same width for both factors, shifting
the reflected pair together by $\tau e_4$. This
gives
$$
 \begin{aligned}
 \omega_\lambda((\Theta E)F)
       &=\langle[E]_\lambda,[F]_\lambda\rangle,\\
 [T_{s e_4}E]_\lambda&=e^{-sH_\lambda}[E]_\lambda\quad(s\ge0),\\
 [E] &=\int_\Lambda^\oplus [E]_\lambda\,d\mu(\lambda).
 \end{aligned}                                                       \tag{5}
$$
The full polynomial form in (4) is therefore
reflection positive. All the indicated vectors
are smooth for energy by a positive margin
on the left of the heat formula.

The completion of (5) is exactly $\mathcal H_\lambda$
on one set of full measure. Take a countable family
of positive separated words on strictly ordered time
intervals with total span in $\mathcal H$, using the
lemma in Slab and test continuity. Use (5) on those
sections. Their fiberwise closed span is measurable,
by successive orthogonalization with zero residuals
omitted. The resulting decomposable projection fixes
every section in the total family and is therefore
one. Remove its exceptional set. This proves the
assertion even for separated generating vectors.
The same argument works simultaneously for a
countable base of positive open boxes. Shifting by
positive heat as in Local §4 gives density in all
fixed energy graph norms in the full half-space.

## 3. Rotations and comparison with separated fields

For every compact list $E$ use the covariant
presentation $T^\circ$ of Covariance (1), with
the original presentation recovered by (5) there.
For $u\in\operatorname{Spin}(4)$ let $uE$ act
on the test and components in that presentation.
After translating both lists independently into
positive time, Spacetime (4)–(5) gives
$$
     \mathsf E_0[uE]=\mathsf E_0[E].
$$
Use (1), (4) and (5) of this note to get
$$
                \omega_\lambda(uE)=\omega_\lambda(E).              \tag{6}
$$
Indeed the difference multiplied by the unit
section $\Omega_\lambda$ vanishes in the direct
integral. First take countable dense lists and
rotations with a common margin on each compact
range. Then use (2), the finite continuous changes
of Covariance §4 and continuity of the pullbacks.
Translation invariance allows different choices of
positive times. Thus (6) holds on the same set of
full measure for all compact lists. In original
coordinates it includes the triangular local mixing
of Covariance (5). It does not assert invariance of
each original numerical counterterm separately.

For one centered field, the decomposition is that
of Sectors (1a) by uniqueness, using the bounded
heat-sandwiched argument of Sectors §4. Hence (3)
identifies (4) with the previous sector expectation
for single fields on strictly ordered disjoint
time intervals. For any tuple of distinct points,
a proper Euclidean rotation separates all their
times, since the excluded time directions lie in
finitely many proper hyperplanes. The same rotation
works on sufficiently small product neighborhoods.
On them (6), Sectors §4 and Operators (25) give
agreement with the previous separated correlation
function. Reorder with the prescribed parity
sign and use finite partitions and test continuity.
A single separated null label gives the zero
operator after centering, since its matrix elements
between separated classes vanish and these are
dense. This takes care of the representative
choice. Arbitrary original one-point means are
restored as the same numbers in every sector.

This comparison uses only separated positions.
On the diagonals (4) supplies an actual extension
in the fixed scheme. The rotation and reflection
identities come from the completed operators and
the invariant projection. Neither uniqueness
among all extensions nor an unsmeared product at
a common real-time point is asserted.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
