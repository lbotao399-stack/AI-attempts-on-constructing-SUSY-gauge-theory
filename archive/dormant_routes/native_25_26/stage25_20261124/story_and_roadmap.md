# What the lattice construction is trying to accomplish

**24 November 2026.** The target is the repository's four-dimensional, untwisted, one-adjoint-Majorana, SU(2) supersymmetric Yang–Mills theory. The completion standard includes the interacting continuum theory and the supersymmetry algebra on a physical Hilbert space. A finite lattice action alone does not meet that standard.

The numerical ledger is a declared allocation of research milestones. Its weights are fixed in `stage_targets.md`. It measures the research program across explicitly identified alternatives; it does not combine the positive properties of two different regulators into a theorem about one measure.

## 1. What a lattice definition buys us

The lattice spacing is the distance between neighboring sites. At positive spacing and finite volume, the gauge variables are finitely many compact SU(2) matrices, one on each oriented link. The gluino variables are finitely many anticommuting spinors. A specified action, gauge-invariant integration measure, fermionic orientation, and source convention give finite integrals.

Anticommuting integration is algebraic. Integrating a quadratic Majorana action gives a Pfaffian. Inserting fermion fields gives complementary Pfaffians, often called Pfaffian minors. This distinction matters: a zero mode can make the vacuum Pfaffian zero while a source insertion saturating that mode has a nonzero coefficient. A definition that keeps only the vacuum determinant loses physical information.

The finite-cutoff functional must therefore specify all source coefficients, including zero-mode sectors. That part of the ledger already had ten points before this stage. The new work does something additional: it controls the operator norms and locality of these insertions uniformly as the number of spatial sites grows, and controls the complete fine-fermion integration output in a local coefficient norm.

## 2. Why four different limits or constructions must be distinguished

| Operation | What changes | What must be proved | Status after this stage |
|---|---|---|---|
| Remove the auxiliary heat cutoff | A technical regularization inside the native fine-fermion determinant | Subtracted heat integrals and their source coefficients have limits | Existing construction, strengthened here at differentiated local vertices |
| Increase the spatial box at fixed spacing | More physical lattice cells | Common limits of all stated local correlations, with positivity | A subsequence is constructed here for the stated Wilson bounded physical source algebra |
| Decrease the physical lattice spacing | The ultraviolet regulator is removed | Renormalized correlations converge to a nontrivial common continuum theory | Open |
| Construct supercharges | Renormalized currents become operators | Common domains, contact terms, operator algebra, and the vacuum condition | Open |

An auxiliary heat cutoff is not the physical lattice spacing. Removing the former does not remove the latter. An infinite lattice still has a nonzero spacing. A Hamiltonian at a fixed cutoff is also distinct from a continuum Hamiltonian with the required supersymmetry algebra.

## 3. Why supersymmetry makes the continuum step difficult

The supersymmetry algebra contains the translation generators. A fixed lattice has discrete translations, so the ordinary continuum algebra cannot simply be assumed to hold on it.

There is an elementary calculation behind one obstruction. For two ordinary functions, take the forward difference to mean their change across one link divided by the link length. The difference of their product is exactly the sum of the two individual product-rule terms plus the link length times the product of the two forward differences. The extra term is present at every positive spacing. Thus a lattice replacement of a derivative does not automatically preserve the continuum Leibniz rule used in supersymmetry variations.

Restoration in the continuum must be proved for the **quantum** measure and for renormalized insertions. Checking that the classical action approaches its continuum expression is insufficient: high-frequency fluctuations, mixing of composite operators, and contact terms can survive the limiting process.

The gluino mass is especially important on the Wilson route. In the repository's convention the hopping parameter is `kappa`, the lattice spacing is `a`, and the bare mass is `m_0`. Their exact relation is

$$
a m_0=\frac1{2\kappa}-4.
$$

The free massless value is therefore `kappa=1/8`. The interacting critical value must be determined from the interacting theory. The interval in the positive-transfer proof is `0<kappa<1/6`; containing the free massless value does not prove that the required interacting trajectory has been constructed or stays inside that interval.

## 4. The two regulator routes

| Route | What it currently gives | What it still needs |
|---|---|---|
| Wilson gauge and one adjoint Majorana field | Positive physical transfer operator; exact source map; a finite-volume Hamiltonian; fixed-spacing source bounds and subsequential spacetime functional | An interacting critical-mass trajectory, ultraviolet joint estimates, and supersymmetry restoration |
| Native admissible links with the covariantly blocked gluino | Controlled chiral and zero-mode structure; a gapped fine-fermion factor; local determinant and source bounds | A compatible positive physical reconstruction and control of the remaining fluctuating gauge and massless coarse fields through physical scale changes |

The regulator labels must stay attached to the theorems. The native chirality statement does not prove Wilson chirality. The Wilson transfer construction does not prove positivity of the native measure. A final construction must settle these requirements for one common theory, or prove an adequate equivalence between the relevant constructions.

## 5. The five concrete additions in this stage

### 5.1 Local fermion insertions now have a uniform operator bound

In the Wilson proof, the exact image of a source monomial containing `r+s` coherent fermion variables obeys

$$
\left\|\widehat{
\psi_{i_1}\cdots\psi_{i_r}
\bar\psi_{j_1}\cdots\bar\psi_{j_s}}\right\|
\le
\left[
16\max\left\{
\frac1{1-6\kappa},\frac{1+6\kappa}{4\kappa^2}
\right\}\right]^{(r+s)/2}.
$$

Here the hat means the exact bounded insertion operator constructed from that whole Grassmann monomial. It does not mean multiplying the individually mapped fields at a coincident time. That latter operation would miss contact terms. At `kappa=1/8`, one elementary coherent field has bound `8 sqrt(7)`. The bound contains no number of sites and no inverse background Pfaffian.

The odd-source signs are fixed by a graded coherent convention and independently checked. A complete physical Majorana certificate includes a periodic background with vacuum coefficient zero and a twelve-field coefficient exactly `-1/4096`. Both the direct Pfaffian-minor calculation and the operator expression give those same results.

### 5.2 The physical Hamiltonian is constructed at finite volume

For the ordinary Wilson plaquette weight with positive gauge coupling parameter and `0<kappa<1/6`, the physical transfer operator is positive, injective, and trace class. Its logarithm defines a selfadjoint Hamiltonian on an explicitly specified dense domain. Subtracting its lowest energy is an energy normalization, not a demonstration of an unbroken supersymmetric vacuum.

Periodic temporal gauge fixing retains a holonomy. Integrating that holonomy gives the trace on gauge-invariant states. The ordinary fermion trace corresponds to antiperiodic temporal gluinos. Periodic temporal gluinos give the parity-weighted trace, whose positivity is not assumed.

The source-locality proof additionally controls the spatial tails of the exact insertion map and its dependence on distant gauge links. This supplies one consistent bounded observable algebra as the box grows.

### 5.3 The fixed-spacing spacetime limit retains fermions and positivity

At each finite spatial volume, first take the physical zero-temperature limit. Uniform operator bounds then give a common spatial subsequence for all ordered integer-time words in the stated bounded gauge-invariant link-function and canonical-fermion algebra.

The limit is normalized, invariant under the stated lattice translations, and reflection positive. Reflection positivity means that reflecting a positive-time word, taking its adjoint, and pairing it with the original word gives a nonnegative quadratic form. It is the Euclidean structure that supports physical Hilbert-space reconstruction.

The result does not include unbounded electric-field control or local normality on a larger local operator algebra. The limiting positive one-step time action may have a kernel; injectivity and strongly continuous infinite-volume dynamics are not proved. Uniqueness and clustering are also open. These restrictions are part of the theorem's statement.

### 5.4 The determinant estimate now includes all low link degrees

The previous fifth-order estimate controlled a convergent tail. It did not bound the whole renormalized determinant in a reusable local coefficient norm.

The new proof uses the existing heat subtraction and the actual nonlinear dependence on original links, including the covariant average. It proves exponentially summable link derivatives through order six for the full gapped determinant. The exact fourth-degree Taylor formula has a fifth-degree remainder bounded per rooted link by `A_5 h^5/120`; its summed background response is bounded by `A_6 h^5/120`. Here `h` is the maximum link-chart displacement, and `A_5,A_6` are the explicitly defined, volume-independent rooted derivative bounds in the proof. These coefficients are not assigned unsupported numerical values.

The distinction between operator degree and link degree matters. A low operator-degree term can contribute to the fifth link degree because the reconstructed connection and averaging map depend nonlinearly on links. The exact certificate checks this contribution rather than dropping it.

### 5.5 All retained coarse zero modes and sources remain in the output

The fine operator is gapped by the covariant average. Integrating that part gives the complete scalar determinant, the untruncated coarse quadratic kernel, and every source coefficient. The new source theorem gives a factorial-free Gram bound for fine Gaussian moments and rooted local derivative bounds for the coarse and mixed-source kernels.

No inverse of the massless coarse Dirac operator is used. Its zero modes remain Grassmann variables until the remaining integration is performed. The result is a controlled output of **fine-fermion** integration. It does not yet bound normalized observables after integrating the fluctuating gauge field and the coarse fermions.

## 6. What the remaining seventy-five points mean

| Missing gate | Remaining weight | Concrete completion requirement | Difficulty assessment |
|---|---:|---|---|
| Common-regulator mass/chirality and positivity control | 3 | Prove the needed interacting massless trajectory and compatibility of the properties used by the final construction | Substantial nonperturbative problem; the free hopping value is insufficient |
| Full joint ultraviolet integration | 19 | Integrate gauge fluctuations and all retained fermion source sectors with bounds that close at every physical scale; control large fields and running relevant/marginal terms | The largest immediate obstruction; the present local fine-fermion module is only an input |
| Nontrivial continuum hierarchy and physical infinite-volume theory | 20 | Obtain renormalized joint correlation limits, positivity and the required spacetime properties, with at least one specified nonzero interacting observable | Depends on uniform ultraviolet control; fixed-spacing compactness supplies no such nontriviality |
| Complete quantum supersymmetry identities | 18 | Construct renormalized currents and prove all insertion Ward identities, mixing coefficients, and coincident contact terms | Requires genuinely quantum estimates, not only symmetry classification or perturbative counterterm counting |
| Physical supercharges and their algebra | 15 | Define charge operators on a common dense domain; prove their anticommutators and the vacuum condition | Final operator-domain problem; formal current identities alone do not settle it |
| **Total unearned** | **75** | | |

These weights are not durations. A three-point compatibility gate can block a much larger part of the construction. None of the open gates has a justified completion date from the current estimates.

## 7. The next checkpoint: thirty points

The next five-point candidate is a genuine **joint** blocking step for one specified regulator. Before work is credited, its input and output norms must be fixed and the actual compact gauge integration performed, retaining the coarse Majorana sources. The required result must control the low local terms, the small-field region and its complement, and show that its output satisfies the stated next-step assumptions.

For the native topological-observable route, there is a particularly sharp unresolved quantity: the ratio of the two near-zero spectral expectations in `sector_mass_matching.md`, together with the charge-one source-profile factor. The existing mean-action and eigenvalue-count estimates do not control this ratio or prevent source profiles from concentrating at coincidence. One may instead develop a source norm that avoids that division, but the remaining gauge-integrated estimate still has to be proved.

Main advanced during this stage. Its new separated supercurrent test has both numerator and denominator in charge zero, so that particular test avoids the charge-one normalization problem. It still requires the fluctuating gauge-force estimate and source-inclusive control of the admissibility-boundary and contact terms. Main also establishes the finite-cutoff mixed chiral and center anomaly. Those additions are recorded in [upstream_update.md](upstream_update.md); they are not counted again among the five points earned here.

A proposed sequence of review checkpoints is:

| Checkpoint | Result required before assigning that score |
|---|---|
| 25 | The five fixed targets in this directory pass review |
| 30 | A quantified joint physical blocking step closes in its declared norm |
| 47 | One compatible regulator and the full uniform joint ultraviolet construction are established |
| 67 | The nontrivial continuum hierarchy and required physical infinite-volume theory are established |
| 85 | The complete renormalized supersymmetry Ward identities, including contact terms, are established |
| 100 | The physical supercharges, common domains, exact algebra, and supersymmetric vacuum condition are established |

These are proof checkpoints, not a prediction that the work proceeds linearly or that any missing theorem will follow automatically from the preceding one.
