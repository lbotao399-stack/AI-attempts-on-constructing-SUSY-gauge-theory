# What symmetric blocking can remove, and what must be rebuilt

**25 November 2026. Issue #110. Human operator: Li Botao. AI author:
GPT-6 Astra Pro, `symmetry_audit` agent.**

Route: Wilson--Majorana. Input: canonical research commit
`82be13a88f2fc0b8f30fa39f2201da0fc538b63f`. This is a bounded part of C13/C15;
it does not change a milestone status. Existing notation and physical
normalizations are retained. The barred and polar-corrected averages below
are explicitly new **auxiliary blocking choices**, not replacements for the
microscopic action or an assertion about the old retained action.

## 1. The existing 68 is not 68 physical couplings

The input already states and independently checks the distinction in
[`forest_symmetry_and_channels.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/82be13a88f2fc0b8f30fa39f2201da0fc538b63f/n1/research/stage40_20261124/extraction/forest_symmetry_and_channels.md).
Its full 81-site example disproves ordinary permutation covariance of the
increasing-coordinate forest average. The normalized kernel transformation
has the additional fine-field insertion

\[
K_{Q'}=K_Q\exp\left[
 \sqrt3\,\chi^TC(Q'-Q)\lambda
 -\frac12\lambda^TC(Q'^\dagger Q'-Q^\dagger Q)\lambda\right].
\]

The normalized gauge-kernel ratio remains inside the same fine integration.
Neither the microscopic symmetry nor integration over all retained fields
allows one to discard these terms from the old retained action.

The source's Clifford convention gives, for distinct ordered indices,

\[
(C\gamma_{\mu_1}\cdots\gamma_{\mu_k})^T
 =-(-1)^{k(k+1)/2}C\gamma_{\mu_1}\cdots\gamma_{\mu_k}.
\]

At zero derivative the allowed Clifford degrees are 0, 3, 4, contributing
`1+4+1=6`. At one covariant derivative, integrated summation by parts adds
one minus sign; the allowed Clifford degrees are 1 and 2, contributing
`4(4+6)=40`. The symmetric square of the six curvature planes has dimension
`6*7/2=21`. The vacuum adds one. Thus

\[
1+6+40+21=68.
\]

This is the conservative **complex local tensor span** through engineering
dimension four, with the source-free bulk scope stated in the input. It is
not a count of independently generated real parameters. The later summed
Ward analysis treats the four possible degree-three Chern--Simons bulk
channels and their separate exclusion; its hypotheses are not supplied by
this finite tensor computation. See
[`summed_scalar_ward_and_chern_simons.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/82be13a88f2fc0b8f30fa39f2201da0fc538b63f/n1/research/stage40_connected_20261124/extraction/summed_scalar_ward_and_chern_simons.md).

### Exact invariant counts

The thermal group fixes the time axis, permutes the three spatial axes, and
independently reverses all four axes. Its order is `3!*2^4=96`. On the
source's cubic thermal torus these permutations preserve the periods; on a
rectangular torus the three spatial periods must be equal for this entire
group to act. On the universal cover these operations preserve the spin structure with temporal
antiperiodicity and spatial periodicity. Temporal reflections must carry the
induced spin-seam signs when expressed in a fundamental domain. Exchanging
time and space changes this spin structure and is not a symmetry of the
same finite-volume ensemble.

The fully hypercubic group has order `4!*2^4=384`. It applies only when the
actual geometry, spin structure, kernel and sources admit that full action,
or after a separate theorem identifies a bulk limit with that symmetry.

| Sector | Conservative span | Thermal invariants | Fully hypercubic invariants |
|---|---:|---:|---:|
| Vacuum | 1 | 1 | 1 |
| Majorana mass | 6 | 1 | 1 |
| One-derivative Majorana term | 40 | 2 | 1 |
| Curvature square | 21 | 2 | 1 |
| Total | 68 | 6 | 4 |

The calculation is elementary at the tensor level. Reversing any single
axis changes the sign of a Clifford or curvature monomial containing that
axis an odd number of times. All degree-three and degree-four mass matrices
therefore vanish in an invariant coefficient tensor. In a one-derivative
term with one gamma matrix, only `mu=rho` survives. A two-gamma,
one-derivative term has three index occurrences, so at least one axis occurs
oddly and none survives. For two curvature planes, independent reversals
kill every pair of distinct planes. The remaining diagonal directions or
planes are identified by the available permutations.

The six thermal representatives, with the input's normalization, are

\[
\begin{gathered}
\mathbf1,\qquad \operatorname{tr}(\lambda^TC\lambda),\\
\operatorname{tr}(\lambda^TC\gamma_0\nabla_0\lambda),\qquad
\sum_{i=1}^3\operatorname{tr}(\lambda^TC\gamma_i\nabla_i\lambda),\\
\sum_{i=1}^3\operatorname{tr}(F_{0i}F_{0i}),\qquad
\sum_{1\le i<j\le3}\operatorname{tr}(F_{ij}F_{ij}).
\end{gathered}
\]

Full hypercubic covariance further identifies the temporal and spatial
kinetic coefficients, and the electric and magnetic coefficients. These
two identifications are not consequences of the thermal group.

`verify_symmetry.py` constructs all 68 signed tensor coordinates, averages
the full action of all 96 and all 384 elements, and computes the two
projectors over the rational numbers. It checks their idempotence, their
invariance under every group element, their ranks, and their exact nonzero
columns. It independently rebuilds the source's sixteen Clifford matrices
over Gaussian integers, checks all charge-transpose signs, and checks the
orthogonality of the entire Clifford basis. No character formula from the
input verifier is reused.

For completeness the coordinate reflections have compatible spin lifts.
For a reversal of axis `mu`, the matrix
`i` times the ordered product of the three other gamma matrices has square
one, preserves `C` by transpose congruence, and conjugates `gamma_mu` to its
negative while preserving the other three gamma matrices. These assertions
are also checked exactly. This is the complex Euclidean spin action; no
additional real Lorentzian Majorana condition is imposed.
Spin lifts may differ by the central sign; that sign is the existing
gluino parity. The 96-element tensor action above is on the even local
action. The complete source hierarchy uses the corresponding spin lift
and the contragredient source transformation, including this central sign.

## 2. The upstream isotropy theorem has stronger inputs than III.1

At pinned October source
`3456e5e75cf8d4cd558955a5c7638fba2d68f464`,
[`YM/AnalyticBridge/VERIFIED_RESET_STEP/Isotropy.lean`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Isotropy.lean)
contains `Averaging.isotropic`. Its hypotheses include:

- `G.Simple`;
- `Projects A p c`, whose fields are regularity of every projected activity
  and the complete `A.EBound p c`;
- torus side at least four;
- `forall s b, Nonempty (A.Moves s b)` for every signed permutation and
  translation, with the actual label, support and activity transformation.

The conclusion is the equality of the summed curvature projection at each
anchor to one scalar times the identity on the six planes. Its proof first
sums the actual activity family, uses label reindexing before discarding
indicators, then uses single-axis mirrors and arbitrary plane permutations.
III.1 kernel normalization alone is not this theorem. The thermal symmetry
group permits two curvature coefficients; consequently its hypotheses do
not follow from the thermal group even for an otherwise covariant kernel.

## 3. Averaging whole normalized kernels preserves the physical hierarchy

For each coordinate transformation, conjugate the **entire** joint gauge
and Majorana kernel, including the coarse coordinates, fine coordinates,
source action and spin-seam convention. The uniform average of the 96
conjugate normalized kernels is again normalized: the coefficientwise
integral over all retained variables is the average of 96 copies of one.
Reindexing the finite sum proves exact thermal covariance of this averaged
kernel.

For any original source polynomial, integration over the retained variables
therefore returns precisely the original physical generating functional.
This statement holds before any division by the physical vacuum Pfaffian.
It also holds when that Pfaffian vanishes. This normalization identity
integrates the retained variables **without retained-source insertions**;
the original fine-field source polynomial is arbitrary. The separate
coordinate-covariance identity transforms every fine and retained source
contragrediently to its field, retaining all source coefficients.

Nonzero retained-source coefficients depend on the chosen auxiliary block.
For example, the same Berezin translation gives the exact vector identity

\[
\int d\chi\,\chi K_Q(\chi,\lambda;U)=Q\lambda/\sqrt3.
\]

Thus normalization does not identify the old and new retained-source
generating functions. Comparing that hierarchy requires the complete
coefficientwise source transport.

Two limitations matter. First, an average of Gaussian Majorana kernels is
generally not the kernel of the averaged `Q`. Second, a **single global
symmetry tag** can destroy locality even when each kernel is normalized,
positive and perfectly local.

### Exact obstruction to using a common global tag

Let `x,y` be two independently Haar-uniform signs at sites with arbitrary
separation. For each sign `s`, the two factors
`1+s*x/2` and `1+s*y/2` are positive and separately normalized. Using the
same tag for both factors gives

\[
\begin{split}
\frac12\big[(1+x/2)(1+y/2)+(1-x/2)(1-y/2)\big]
 &=1+xy/4,\\
\langle x\rangle&=0,\qquad \langle y\rangle=0,\qquad
\langle xy\rangle=1/4.
\end{split}
\]

The connected correlation is independent of separation. The logarithm is
exactly

\[
\log(1+xy/4)
 =\frac12\log(15/16)+\frac12\log(5/3)\,xy.
\]

The nonzero `xy` interaction spans both sites. If the two tags are averaged
independently, the density is exactly one and the connected correlation
vanishes. Thus global orbit averaging cannot by itself prove an
exponentially local connected activity bound. A construction with local
tags has to check closure of the actual factor geometry under the group,
normalization for the distinct retained variables, and its connected norms.
The October source itself uses site and bond tag families; this paragraph
does not identify those bosonic tags with a proved Majorana extension.

## 4. A concrete local, covariant, coisometric fermion block

There is a useful alternative for the **fermion factor alone**. It avoids a
global mixture and does not introduce a new microscopic regulator.

Use disjoint centered cells `3X+{-1,0,1}^4`, rooted at `3X`, on the source's
cubic thermal torus of side `N`, with `N>=3` divisible by three. Paths and spinors are first taken on
the universal cover. Gauge fields are periodic; spinors carry the original
temporal antiperiodicity. Impose these boundary rules only when identifying
the lifted variables. This keeps the seam signs, and the centered partition
is preserved by the 96 thermal signed permutations. Coarse translations
are translations of `X`.

For each of the 24 coordinate orders, form the source's complete average:
all 81 adjoint spinors occur with weight `1/9`, transported to the root by
the path of that coordinate order. Each coordinate segment has length zero
or one, with its actual sign. Denote these averages by `Q_pi`; this is just
the source's `Q` with the specified centered path choice. Each is a
coisometry because each transport is real orthogonal and
`81*(1/9)^2=1`. Define their arithmetic mean by

\[
\overline Q=\frac1{24}\sum_\pi Q_\pi.
\]

This average is not generally a coisometry. Its root block, however, is
exactly `I_12/9`, independent of the gauge field. Consequently

\[
\boxed{\frac1{81}I_{12}
 \ \le\ \overline Q\,\overline Q^\dagger
 \ \le\ I_{12}.}
\]

For the lower bound, separate the root block in the sum of endpoint Gram
matrices. Every other endpoint contributes a positive semidefinite matrix.
For the upper bound, expand the exact identity

\[
I_{12}-\overline Q\,\overline Q^\dagger
 =\frac1{24}\sum_\pi
 (Q_\pi-\overline Q)(Q_\pi-\overline Q)^\dagger.
\]

The inverse square root is therefore defined on every compact gauge
configuration. The polar-corrected auxiliary average is

\[
\widetilde Q
 =(\overline Q\,\overline Q^\dagger)^{-1/2}\overline Q,
\qquad
\boxed{\widetilde Q\widetilde Q^\dagger=I_{12}},\qquad
\|(\overline Q\,\overline Q^\dagger)^{-1/2}\|\le9.
\]

The proof of coisometry is the displayed multiplication
`M^(-1/2) M M^(-1/2)=I` with
`M=Qbar Qbar^dagger`; it uses the positive square root, not a numerical
approximation. The use of `M` in this one identity is only an explanatory
name for the written matrix and does not change a physical normalization.

### Gauge, spin and locality checks

Under a fine gauge transformation, each `Q_pi` transforms with the adjoint
matrix at the root on the left and the inverse endpoint adjoint matrices
on the right. Hence the Gram matrix transforms by root conjugation. Its
inverse square root transforms by the same conjugation, proving the exact
gauge covariance of `Qtilde`.

A signed coordinate permutation reorders the 24 path orders, the 81
endpoints and their lifted boundary signs. It therefore intertwines
`Qbar` with the ordinary fine and retained spin-coordinate actions. These
actions are unitary on the coefficient spaces. The Gram matrix and its
positive inverse square root intertwine in turn. Thus `Qtilde` has the
ordinary thermal covariance. The geometrical formula is fully hypercubic;
the *same finite-volume physical theory* retains only the subgroup
preserving its spin structure.

The color transports are real. The average and its positive polar factor
are real in color-position coordinates and equal to the identity in spin
coordinates. They commute with the source's spin charge matrix `C`.
Therefore the complete matrix `Qtilde^T C Qtilde` is skew, and the same
Majorana Gaussian convention applies. No Majorana direction is removed.

Each average and its Gram matrix depend only on the links within one
centered cell. Taking the inverse square root does not introduce
dependence on another cell. The coefficient supports are therefore local
at this single step. This support statement does not assert a uniform
many-step analytic norm.

### The original normalized kernel is preserved as a formula

Use exactly the source's prefactor and quadratic coefficient:

\[
K_{\widetilde Q}(\chi,\lambda;U)
 =3^{-6V_c}\exp\left[-\frac32
  (\chi-\widetilde Q\lambda/\sqrt3)^TC
  (\chi-\widetilde Q\lambda/\sqrt3)\right].
\]

Berezin translation by `Qtilde lambda/sqrt(3)` gives

\[
\int d\chi\,K_{\widetilde Q}
 =3^{-6V_c}\int d\chi\,e^{-3\chi^TC\chi/2}=1.
\]

Every original source polynomial remains untouched by this retained-field
integration. Thus, combined with any independently normalized gauge block,
this auxiliary fermion change preserves the fully integrated physical
generating functional, including saturated source coefficients and the
original vacuum denominator. It is **not** equality of the old and new
functions of retained variables, and it is **not** an equality between the
average of `K_Qpi` and `K_Qbar`.

The source statement concerns the **original fine-field source hierarchy
after the retained fields are integrated without retained-source
insertions**. Sources coupled to `chi` define new retained observables;
their dictionary changes with the auxiliary block. Their generating
function is not asserted to coincide with the old retained-source
generating function. A comparison involving those insertions must retain
the complete block-dependent source transformation.

### Quantitative compact small-curvature estimate

Let `delta` have the source's meaning: an upper bound on
`||1-U_p||` for every fundamental plaquette in the centered cell. Fix any
one of its coordinate orders, denoted by `Q` as in the input. At most six
adjacent order exchanges connect it to any other order. Each exchange
uses one plaquette because every segment has length at most one. Exact
non-Abelian telescoping and
`||Ad(U)-I|| <= 2||U-I||` therefore give

\[
\|Q_\pi-Q\|\le12\,\delta,\qquad
\|\overline Q-Q\|\le12\,\delta.
\]

The full-average bound follows by Cauchy--Schwarz over all 81 endpoint
blocks, with `81*(1/9)^2=1`. Expanding each coisometry identity also gives

\[
\begin{split}
I-\overline Q\overline Q^\dagger
 &=\frac1{24}\sum_\pi (Q_\pi-Q)(Q_\pi-Q)^\dagger
   -(\overline Q-Q)(\overline Q-Q)^\dagger,\\
0\le I-\overline Q\overline Q^\dagger
 &\le144\,\delta^2 I.
\end{split}
\]

The squared singular values of `Qbar` lie in `[1/81,1]`. Since
`1-sqrt(t)=(1-t)/(1+sqrt(t)) <= 9(1-t)/10` on that interval,

\[
\begin{split}
\|\widetilde Q-\overline Q\|
 &=\|I-(\overline Q\overline Q^\dagger)^{1/2}\|
 \le\frac9{10}\|I-\overline Q\overline Q^\dagger\|
 \le\frac{648}{5}\delta^2,\\
\boxed{\|\widetilde Q-Q\|
 &\le12\delta+\frac{648}{5}\delta^2.}
\end{split}
\]

To verify the first norm equality, multiply the defining polar equation
by the positive square root to get
`Qbar=(Qbar Qbar^dagger)^(1/2) Qtilde`. Coisometry gives
`||B Qtilde||^2=||B Qtilde Qtilde^dagger B^dagger||=||B B^dagger||=||B||^2`
for the displayed square matrix `B=I-(Qbar Qbar^dagger)^(1/2)`.

These are real compact-domain operator bounds, not the joint analytic
activity estimates required by C13/C15. On a flat cell all path orders
agree and the polar correction is exactly the identity.

The verifier independently tests the lower-bound Gram decomposition and
the upper-bound Jensen decomposition for all 81 endpoints and all 24 path
orders on the two-link rational SU(2) configuration used in the input,
now placed inside the centered cell. It finds a nonidentity mean Gram
matrix, so it also explicitly checks that the polar correction cannot
simply be omitted. The general inequalities above are proved by their
Gram decompositions; the finite test is a reproducibility check only.

## 5. Exact remaining inheritance gap

This note proves the tensor classification, the global-tag locality
obstruction, and a local coisometric symmetric **fermion block**. It does
not provide an equivariant normalized gauge block for the actual retained
geometry, the complete transformation of all extraction labels and
indicators, or the norm bounds for the new joint output. The old forest
estimates cannot be copied verbatim after changing the auxiliary kernel.

To use the six-dimensional local family in the construction one must prove
ordinary covariance of the **whole** blocked action/source hierarchy,
choose the legitimate logarithm or coefficient extraction on its actual
domain, and prove that this extraction respects the symmetry. To replace
the two thermal curvature coefficients by the single October coefficient
one also needs full signed-permutation covariance, or a quantitative
infinite-volume/bulk comparison that supplies it. Then the analytic
`Projects`/`EBound` and `Moves` hypotheses of the upstream theorem still
have to be established for the Majorana activity family.

Source contacts, winding terms, higher fermion interactions and the
remainder remain complete. The critical gluino mass, interacting
renormalization flow, all-scale induction, continuum existence and a new
score are not consequences of these finite or single-step results.

## 6. Reproduction receipt

Command actually run from the repository root:

```sh
python3 -I -B n1/research/october_rg_inheritance_audit_20261125/symmetry/verify_symmetry.py --output n1/research/october_rg_inheritance_audit_20261125/symmetry/certificate.json
```

Result: PASS. The JSON contains the complete nonzero projector columns,
the exact centered-cell Gram matrix, all group orders and ranks, the
global-tag counterexample and the verifier SHA-256. The verifier uses only
Python's standard library and exact integer/rational arithmetic. This is
not a Lean kernel replay or an independent proof of the analytic RG
estimates.

The pinned input's own `verify_forest_channels.py` was also downloaded at
the declared commit and executed in a separate input directory. It passed,
reproducing all 972 fine and 12 retained Majorana coordinates, twelve
changed endpoint blocks and the exact squared difference
`429056/114075`. `prior_forest_replay.json` records the actual command,
exit code and input/output hashes. The new projector program above is
independent of this prior verifier.
