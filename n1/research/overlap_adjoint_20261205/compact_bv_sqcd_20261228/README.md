# Compact groups, SQCD and BV with the global SUSY ghost

Continuation of [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task `overlap-adjoint-20261205`, following the [BV proposal](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305#issuecomment-8143826656). Human operator Li Botao. OpenAI Codex GPT-6, 28 December 2026 UTC. Author-side work for review. No grade, independent review or change of the [acceptance criteria](../../../milestones/catalog.md) is claimed.

**[Start with the short guide](RESULTS.md)** for the regulator, the flavor thresholds, a worked BV contact and the remaining continuum questions. The sections below give the longer derivations and tests.

**What survives a change of group?** The finite one-gluino measure extends to any compact Lie group. The gauge and chiral Ward calculations can be performed directly on this measure, including at fermion zero modes. At nonzero spacing the SUSY identity has an explicit breaking. A global commuting spinor ghost records the breaking, its square and the contacts that have to agree across insertions. The algebra does not itself supply bounds on their continuum limits.

**What changes with squarks?** Even at fixed spacing, removing a mass from the most direct vectorlike action can make the normalization infinite. In the convention below a complex scalar in a real color module of dimension $n$, with maximal real orbit dimension $k$, gives an escape factor $t^{-(n-k)}$ at soft squared mass $t\downarrow0$ in the undeformed model. For $SU(3)$ with two fundamental pairs the exponent is four. There are distinct options for constructing a finite integral. A boundary phase can leave the bulk action and Yukawa coefficient unchanged, a supersymmetric mass changes the spectrum, and a confining superpotential changes the theory. These choices have different limits.

**How far does this go?** Separate statements below treat finite interacting integrals, fixed-box asymptotics, four-space limits with zero interaction, and extensions conditional on the repository's interacting estimates. There is no general interacting four-dimensional SQCD existence theorem here. In particular localization at each fixed box is insufficient for the logarithmic interacting sequence. The reference throughout is the massless adjoint half-overlap route with periodic links, supported gauge weight, four antiperiodic spin axes, zero angle and no imposed flux unless explicitly changed.

## Start with one of these calculations

| Goal | Read in order | Scope |
|---|---|---|
| Build a model for a new group | [Regulator](regulator.md), [representations](representations.md), [local fields](jets.md) | Finite compact integral, local polynomial bases and exact counts |
| Work through SQCD, including vacuum normalization | [Flat directions](flat_directions.md), [all real modules](higgs_limit.md), [mesons and baryons](mesons.md) | Fixed spacing, fixed nonzero coupling, small soft mass |
| Follow the global SUSY ghost | [Gauge and SUSY](bv.md), [matter](matter_bv.md), [local profiles](profiles_bv.md), [R action](rigid_extension.md) | Full weighted finite master defect and the classical continuum master equation |
| Use the SU(2) construction at other simple groups | [Separated mass condition](simple_ward.md), [occupied spaces](simple_start.md), [fitted history](simple_flow.md), [vacuum division](simple_vacuum.md), [all local columns](simple_columns.md), [positive functional](simple_positive.md) | Conditional interacting estimates with color-dependent constants |
| Take an arbitrary compact connected group | [Products](products.md), [center-sector transfer](flux_transfer.md), [connected groups](connected_groups.md), [mixed local fields](mixed_fields.md) | Folded local action, full sector sum, common physical charges and ghosts. Conditional for interacting factors |
| Include disconnected compact groups | [Component sum](component_sum.md), [twisted index](component_index.md), [blocking](component_blocks.md), [reflection](component_reflection.md), [limiting state and ghosts](disconnected_limit.md) | Conditional pure theory. The folded action keeps the actual component extension and all supported topologies. |
| Derive the charge algebra | [Supercurrent](simple_current.md), [flux and stress tensor](simple_flux.md), [running mass](simple_running.md), [trace and vacuum derivative](simple_trace.md), [smoothness and sign](simple_smooth.md), [vanishing vacuum term](simple_energy.md) | Enclosing currents and a zero-energy selection under the stated inputs |
| Reconstruct the physical fields | [Translation on all fields](simple_translations.md), [closed supercharges](simple_charges.md), [vacuum rotations](simple_rotations.md), [sparse insertions](simple_sparse.md), [operator energy bounds](simple_operators.md), [real-time locality](simple_wightman.md), [localized charge products](simple_local_charges.md), [finite generating set](simple_generation.md) | Conditional point forms and real-time operators on a common domain |
| Use the interacting physical ghost law | [General equation contacts](simple_contacts.md), [completed products](simple_completion.md), [physical BV](simple_bv.md), [finite source actions](finite_source_bv.md) | Global ghosts and all orders of detected contacts under the same hypotheses |
| Compare alternative observations | [Periodic spin without flux](simple_periodic.md), [noise on measured paths](noise_paths.md) | Spin dependence and a measured path law under the specified scalings |
| Understand the contact problem in #305 | [Local columns](local_ward.md), [transfer proof](local_transfer.md), [nonzero divergence](local_covariance.md), [canonical BV change](local_bv.md) | Conditional interacting SU(2) comparison after explicit subtractions |
| Get an actual continuum example | [Abelian law](torus.md), [Maxwell charges](maxwell.md), [compact singlets](singlets.md), [matter charges](free_matter.md) | Free limits, including a joint four-space sequence for compact color and paired matter |

### Compact groups, center quotients and components

[Central backgrounds](flux_blocks.md) gives the cochain transported by each blocking step and proves the rank-difference condition. [Flux reflection](flux_reflection.md) derives the character inequalities on the heat integral. [Comparison in flux](flux_transfer.md) gives the conditional transfer to the actual massless integral, with one common vacuum divisor. [Vacuum multipliers](vacuum_multipliers.md) identifies the resulting four-space local sector, including its contacts and mass witness. This calculation is for the **full sum** in [Products (3)](products.md), using its folded action. There is no assumption of a flat representative or of suppression of all nontrivial center classes.

* [Products](products.md) keeps the sector sum of a central quotient. It gives a conditional interacting extension to certain products with a torus. The comparison in flux above keeps the semisimple classes without such suppression.

[Connected groups](connected_groups.md) combines these results for any compact connected pure group. The finite check tests [diagonal center characters and the SUSY signs](check_connected_groups.py). [Mixed fields](mixed_fields.md) constructs local products from different factors with a common spacetime argument, with [the abelian translation and energy tests](check_mixed_fields.py).

[Disconnected groups](component_sum.md) derives the finite sum over component holonomies, obstructions and twisted central corrections. [The calculator](component_data.py) computes their finite cohomology and multiplicities. [Torus backgrounds](component_torus.md) gives the surviving holonomies, including the saturation factors from compact Haar measure and the periodic gluino zero modes.

[Index in a component sector](component_index.md) computes the adjoint chiral residue in all types using closed coweight lifts, including permutations and triality. [The index calculator](component_index.py) implements it. [The tests](check_component_index.py) use a second method on the permutation cover.

[Blocking with holonomy](component_blocks.md) checks the conditional sector comparison on the actual permutation covers, using the fixed untwisted fit. See the [finite tests of descent and coloring](check_component_blocks.py).

[Reflection with a component insertion](component_reflection.md) works on boundary gauge invariants before the center split. It gives positive matrices for every representation of the finite temporal centralizer. See [the nonsplit test](check_component_reflection.py).

[Simultaneous lifts](simultaneous_lifts.md) gives two finite counterexamples to testing holonomies on smaller subtori. Even if every triple admits commuting representatives, a quadruple can force empty gauge support. See [the exact rank checks](check_simultaneous_lifts.py).

[Unequal separations](nested_scales.md) gives the cluster expansion with individual distance costs. [Euclidean extension](mixed_extension.md) uses it recursively to construct a product at coincidences, including mixed vertices. [Mixed Ward identities](mixed_bv.md) derives a global master equation and a local profile identity in this prescription. Check [the powers](check_nested_scales.py), [a solvable shell model](check_mixed_extension.py) and [the graded change of contact](check_mixed_bv.py). The interacting argument is conditional and this prescription can differ by contacts from the original one.

[Matching to the original sources](original_sources.md) keeps the original renormalized products on their domain, including the scalar correction and the redundant sources. It gives a triangular canonical map on physical variables, a separate substitution on redundant inputs, and their intertwining identities. See the [cotangent lift](source_change.py) and [finite QME check](check_source_change.py).

### Topology, chiral symmetry and flavor

An anomaly calculation has to use the representations on the same admitted links. [Common index](common_index.md) constructs a shared connection. [Winding](winding.md) gives a cancellation criterion and counterexamples for a collar that only looks small in a single representation. [Center](center.md) gives the phases for central fluxes and combined baryon backgrounds. [Index current](index_current.md) gives a local divergence formula for the density. [Axial Ward](axial_ward.md) and [flavor BV](flavor_bv.md) apply it to the actual chiral columns and interactions. The exact flavor master equation requires the stated anomaly and superpotential conditions.

[Compact flavor on both spinors](compact_flavor.md) gives an involution for vectorlike matter, its BV canonical transformation, and a free symbol obstruction for a single real gluino under the specified symmetries. [Tests](check_compact_flavor.py) include the canonical shear with noncommuting flavor ghosts.

[Integrating at fixed sum](summed_density.md) gives a unit exterior density and a shift formula for every principal and auxiliary spinor row. [The measured-field master equation](summed_bv.md) has a compact R action, commuting SUSY ghost and an explicit comparison to the original contacts. See the [exterior](check_summed_density.py) and [BV checks](check_summed_bv.py).

[Minimal kernels](minimal_kernel.md) constructs a common smooth connection with no accidental opposite-chirality pairs and transfers the result to the half-overlap. [Chiral sectors](simple_chiral.md) gives strictly positive localized probes, including center flux, and a [position sampler](chiral_sectors.py). [SQCD sector tests](sqcd_chiral.md) isolate the corresponding mixed gluino and quark coefficient in the matter integral.

At the logarithmic Wilson coupling [bulk pressure](simple_pressure.md) gives a common leading energy $3\dim(G)/2$ in units of $\beta$ per site for these positive gauge laws. [Microscopic fields](simple_microscopic.md) gives a Gaussian total variation limit on slowly growing patches, including a reconstruction of all gauge links. These two estimates do not require the interacting renormalization group inputs. Run `python3 -I -B verify.py minimal_kernel chiral_sectors microscopic` for the finite checks.

[The local mass norm](local_mass_norm.md) identifies the squared norm of the **whole** fermion coefficient vector with a positive mass polynomial squared at every occupied rank. [Microscopic gluino words](simple_letters.md) uses two scalar readings to get a conditional comparison in total variation on the full gauge history for any fixed number of sites. The finite algebra test is [check_mass_norm.py](check_mass_norm.py).

[The continuum short-distance estimate](simple_short_distance.md) gives finite lower tests for renormalized fields on this history. [The normalized Ward equation](simple_breaking.md) uses them to close the separate chirality estimates and distinguish the unique nonzero conserved direction. [The full equations](simple_equations.md) identifies the number of independent separated components at each weight and gives their equation-source contacts. These results are conditional on the indicated interacting inputs.

### Choices for matter and the order of limits

[Finite heat action](heat_action.md) specifies a separate regulator, its gauge determinant and the chiral and BV defects. [Positivity](heat_positive.md) proves reflection positivity and a strict volume-exponential vacuum lower bound at all finite couplings for confining onsite SQCD. See [the dense implementation](heat_overlap.py), [source tests](check_heat_action.py) and [charged slab checks](check_heat_positive.py).

[Row transfer](heat_transfer.md) constructs a self-adjoint Hilbert–Schmidt transfer and the fixed-spacing pressure limit with an inverse-side error bound. [The transfer checks](check_heat_transfer.py) keep the signs of every ordered crossing event.

[Infinite volume at fixed spacing](heat_local.md) gives uniform bounds on separated marks and local convergence in weighted total variation on subsequences. [Time-slice operators](heat_scalars.md) proves closability and nonzero reflected norms for independent invariant polynomials. Check [the reflection geometry](check_heat_local.py) and [the scalar states](check_heat_scalars.py).

[Sparse measurements](heat_sparse.md) bounds joint densities by a cost per distinct measured link or site, even with odd heat-time insertions. See [the sign and geometry checks](check_heat_sparse.py).

[One extra spinor](heat_lift.md) represents the heavy factor and the kinetic kernel together, with a local insertion rule and a reflection contact. [BV in infinite volume](heat_bv.md) gives the marked equations of this action, the physical pushforward and the rigid-ghost restriction. See [the implementation](heat_lift.py), [all one-site words](check_heat_lift.py) and [double variations](check_heat_bv.py).

[Finite layers](layers.md) gives a local action with only neighboring layers and physical sites. [Full reflection](layers_positive.md) includes the extra variables, the transfer and all marked BV equations. [One-step positivity](layers_transfer.md) proves a stronger sign test and gives a counterexample at large mass. [The pressure estimate](layers_refinement.md) is uniform in the four-dimensional volume. See the [implementation](layers.py), [block tests](check_layers.py), [cyclic signs](check_layers_positive.py), [spectra](check_layers_transfer.py) and [refinement checks](check_layers_refinement.py).

[Large real orbits](higgs_reduction.md) reduces the sign-kernel model to the stabilizer with its remaining charged matter and gives the extra determinant for the original vertex. [Moving-frame BV](higgs_reduction_bv.md) includes the ghost correction and [the residual limits](higgs_reduction_limits.md) separate a free charged sequence from a conditional interacting pure sector. See the [column filter](higgs_filter.py), [fermion and boson checks](check_higgs_reduction.py), [ghost signs](check_higgs_reduction_bv.py) and [rank and corner tests](check_higgs_reduction_limits.py).

[Principal orbits](principal_orbits.md) shows that even the complex principal D-flat points have one compact stabilizer type. Equation (4) separates the gauge law of the original unpinned theory from the full quotient law. [The projected vertex](principal_filter.md) leaves the pure stabilizer law in this limit. See [the implementation](principal_filter.py) and [the complex $SO(5)$ example](check_principal_filter.py).

[The split propagator](principal_spinors.md) computes the full projected spinor matrix and its fifteen additional corner residues when the complex normal is not real. The summed field cancels them. [BV over the quotient](principal_bv.md) retains these contacts. [The physical sequence](principal_continuum.md) gives the elementary weak master equation and the status of an unpinned interacting color sector. See [the spinor inversion](check_principal_spinors.py) and [the moving frame and ghost calculations](check_principal_bv.py).

[Massive pairs](paired_mass.md) separates the exact heavy determinant from its zero-mode phase. [The unit-mass vertex](unit_mass.md) keeps the summed spinor and the gauge and chiral Ward identities. [The split fields](unit_spinors.md) now have an exponentially local correction. [Linear tuning](unit_tuning.md) is another possibility on a real orbit. See [the matrix implementation](unit_mass.py), [phase checks](check_paired_mass.py), [derivative and rank checks](check_unit_mass.py), [split inversions](check_unit_spinors.py) and [mass table](check_unit_tuning.py).

[The phase and the global ghost](phase_bv.md) gives a compact rotation including the modulus antifield, discrete changes of frame and the original split-spinor contacts. [Interacting limit with the phase](phase_continuum.md) extends the conditional pure-color construction to the unit-mass vertex with transported physical products. See the [angle and source checks](check_phase_bv.py).

[The inherited collar](wrapped_collar.md) computes the original convolution on a small group chart. [The Cartan phase](cartan_phase.md) gives the root and flux formula, strict positivity of the gauge integral and the weak limit. See [the convolution check](check_wrapped_collar.py) and [the cochain and phase check](check_cartan_phase.py).

[A chiral word in the original SQCD measure](sqcd_pole.md) gives the exact, finite, positive small-mass limit of a full-color meson determinant times $N-f$ positive gluino bilinears and its higher-sector versions, at fixed sufficiently fine cutoff. The proof uses [the meson angle](sqcd_phase.md), [forced matter slots](sqcd_forced.md), and [a Wilson perturbation lifting fourteen corners](complement_kernel.md). See [the matrix calculation](check_sqcd_pole.py), [the singular-stratum bounds](check_sqcd_forced.py) and [the actual Wilson derivative](check_complement_kernel.py).

[Pressure for the chiral word](sqcd_pressure.md) bounds the logarithm of its residual ratio by $O(V\beta^{-1/9}(\log\beta)^{8/9})$. It compares local microscopic curvature laws and keeps the reduced determinant at the doubler corners. [Coefficient checks](check_sqcd_pressure.py) cover the analytic continuation.

[Nonzero index at higher flavors](sqcd_rank.md) bounds the surviving rank by $N-2$. [The two-color formula](sqcd_two.md) computes the first allowed coefficients at $f\ge N-1$ as finite charged integrals with $f-N+2$ pairs. The rank-$r$ meson law uses a rectangular Wishart matrix. See the [rank](check_sqcd_rank.py) and [reduction](check_sqcd_two.py) checks.

[Yukawa couplings of zero modes](yukawa_kernel.md) uses distinct quadratic Casimirs to control the matrix between chiral kernels. [Positive scalar response](sqcd_response.md) proves nonvanishing at $N_f=N_c-1,N_c$ for generic Yukawa strength, and gives an energy insertion at the exact bare strength. At equal ranks the single-site leading moment vanishes by extra flavor symmetry. See the [spin and color](check_yukawa_kernel.py) and [response](check_sqcd_response.py) tests.

[Independent kernel products](kernel_products.md) removes the Casimir condition. On open dense sets of smooth connections, scalar tests on any fixed ball give every complex coupling matrix allowed by the slot symmetry, also on sufficiently fine samples. Repeated adjoints give symmetric matrices. [Checks](check_kernel_products.py) test the representation argument and transverse derivatives.

[Chiral probes for compact groups](compact_response.md) derives the minimal positive and negative gluino counts in the first Yukawa coefficient from the charge graph. It proves strict positivity of that coefficient with the full D interaction and ordinary nonvanishing at generic soft mass for the bare coupling. [Calculator](chiral_probe.py) accepts Dynkin labels or half-indices. [Tests](check_compact_response.py) include product and exceptional groups.

[Component kernels](component_kernels.md) treats irreducible colors with multiplicity and permutations under component holonomies. [Twisted chiral observables](component_response.md) covers the extra flat zero modes when spin and component cuts cancel. [Checks](check_component_kernels.py) include an actual reflection-twisted overlap integral.

[Above equal flavors](sqcd_excess.md) treats every $N_f>N_c$, with negative gluino insertions. The residual Gram determinant includes regular propagation on the complement of the zero modes. A point-source argument gives strictness on separated regions. [Matrix checks](check_sqcd_excess.py) include extra zero pairs.

[Small-mass expansions](soft_expansion.md) give power and logarithm asymptotics of the signed finite integrals at fixed lattice for general compact groups. [A scalar window](sqcd_window.md) resolves a strictly positive part of the two-color SQCD response at every positive coupling, including $y=g/\sqrt2$. [A site weight](sqcd_site.md) gives nonvanishing of the ordinary word for a small generic modification of the action. [Radial](check_soft_expansion.py) and [matrix checks](check_sqcd_window.py) cover the exponents and angular factors.

[Simultaneous removal](higgs_soft.md) treats $s=t^{-1/2}$ and a pinned real orbit $R$ with $R/s\to\infty$, including charged light matter. It compares the full residual measures to order $s/R$. [The BV comparison](higgs_soft_bv.md) keeps the correction to the gauge ghost. [The $SO(4)$ test](check_higgs_soft.py) includes a divergent imaginary displacement with controlled differences.

[Cubic reduction](higgs_cubic.md) includes a growing superpotential Hessian and the three-adjoint example. [The central gauge term](extended_reduction.md) explains the background shift of the gauge-ghost antifield. Check [the mass powers and ghost profiles](check_higgs_cubic.py).

* [Local operator counts](operator_counts.md) separate spin, color, flavor, free field equations and total derivatives. [The SQCD counterterm basis](sqcd_operators.md) gives the complete low-weight neutral scalar list under its stated symmetries and the ambiguity left by D-flat matching.
* [SQCD one-loop matching](sqcd_matching.md) gives the induced mass and a short-range alternative with zero bare scalar mass, including an interval certificate. [Finite-box stability](sqcd_stability.md) and [the holonomy comparison](sqcd_tubes.md) give signed normalization for the actual matched integrals. [Constant-mode powers](sqcd_power.md) locate the logarithms for the unitary, orthogonal and symplectic families. [Adjoint powers](adjoint_power.md) give the corresponding result for every compact simple Lie algebra.
* [Exact weak-coupling laws](sqcd_limits.md) give the signed leading constants and joint observable limits in all four cases, including the regular D-flat measure and both logarithmic endpoints. [Large boxes](sqcd_volume.md) give the limiting mass distribution and the first difference between the two vertices.
* [Squark spectra](sqcd_spectra.md) computes the cone volume, meson data and vector masses for the classical families. [Log-concave angular laws](squark_ratios.md) give an [independent sampler](squark_spectra.py) for the high and critical cases and estimates of their normalization.
* [Light vectors](light_vectors.md) computes the small-mass probabilities including the two finite-size transitions. The [calculator](light_vectors.py) prints all ordered powers and evaluates the first crossover.
* [Higgs fields](higgs_fields.md) constructs a four-space limit with variable vector masses from the matched actions. The gauge coupling itself tends to zero. [Massive multiplets](higgs_charges.md) gives the current, ghost equation, charge domains and vacuum multiplicity. [Selecting an orbit](higgs_selection.md) gives a unique-vacuum deformation and two windows for scalar counterterm errors. [Microscopic Ward rows](higgs_ward.md) retain the scalar link response, spin mixing and translation trace.
* [Gauge-invariant spectra](higgs_spectra.md) gives the two-particle densities of the gaugino bilinear and its chiral multiplet, including the scalar and spin terms in the charge identity. It derives the infrared powers and a contact-independent momentum test. See the [spectrum calculator](higgs_spectra.py).
* [Vector observations](higgs_center.md) reconstructs the mass orbit from bounded singlet measurements, identifies the exact center in the cyclic representations, and separates a size-four orthogonal ambiguity.
* [Coincident products](wick_products.md) constructs local counterterms on the weak Higgs sequence, including nested coincidences and unsuppressed elementary contacts. [Current contacts](wick_ward.md) gives the local Ward prescription for a designated current against coincident Wick labels.
* [A scalar boundary phase](boundary.md) gives a resonance test and the small-phase law. [Bulk alternatives](massless.md) analyze a bounded Yukawa and a stabilizing scalar potential. [Cubic vacua](cubic_vacua.md) gives sufficient confinement tests, examples with singlets and a baryon obstruction, as well as a mass construction.
* [Matrix integral](matrix.md) and [compact localization](localization.md) keep all flat backgrounds and their logarithmic cases. [Holonomy](holonomy.md) controls resonant matter on the four-space sequence. [Mass trajectory](mass_trajectory.md) separates a unique Fock vacuum from residual constant squark variables. [Ward limit](ward_limit.md) treats the individual microscopic Ward rows on that weak sequence.
* At a different scaling, $t$ of order $g/N^2$ for side $N$, matter stays coupled to the four constant matrices. See [coupled matrix estimate](coupled_matrix.md) and [coupled box limit](coupled_box.md). These are finite-box asymptotics.

### What the BV equations test

[Extended adjoint multiplets](extended_clifford.md) fixes the eight- and sixteen-component conventions and the change of antifield rank. [Classical master action](extended_classical.md) derives the commutator cubic and the gauge-ghost law. [The compact identity](extended_lattice.md) retains the full finite breaking. [Abelian limits](extended_abelian.md) constructs the extended charges and a finite-mode QME. See [the matrices](extended_abelian.py), [tensor tests](check_extended_abelian.py), [nonabelian square](check_extended_classical.py) and [stencil checks](check_extended_lattice.py).

[Ordinary auxiliary fields](extended_auxiliary.md) give strict classical closure for four, eight and nine charges and the original compact defect after Gaussian integration. [Ghost planes](extended_planes.md) classifies the maximal linear choices on the four-spinor theory in this ansatz. [Matrices](extended_auxiliary.py) and [tests](check_extended_auxiliary.py) use the physical component basis. [Constrained auxiliary source](extended_wick.md) keeps all sixteen ghosts, with a singular Wick functional and a linear constraint. [Joint incidences](extended_incidence.md) treats many colors sharing one ghost. [Tests](check_extended_wick.py) include the extra derivative contact and the rank obstructions.

[Almost commuting tuples](extended_tails.md) and [the unpinned extended theories](extended_mass.md) give the signed vacuum asymptotic at fixed lattice and nonzero coupling, including the three-adjoint commutator superpotential. The pole order is the rank with two scalars and three times the rank with six. The [dense component model](extended_model.py) and [replay](check_extended_mass.py) include the complementary determinant test on a four-dimensional AP box.

[Moving modulus](extended_moduli.md) carries the spin, gauge and translation sources through this unpinned reduction. The gauge-ghost row acquires a finite contact from differentiating the large background even for a rigid ghost. [Checks](check_extended_moduli.py) test the bracket, charge signs and the frame derivative.

[Determinant variation](complement_variation.md) and [the Cartan comparison](extended_cartan.md) control the residual links, including the fifteen resonant corners and central commutator flux. [The unpinned continuum](extended_continuum.md) gives free extended multiplets and their weak global master identity for both vertices when $g^2 n^4\to0$ after the soft step. [Determinant checks](check_complement_variation.py) and [continuum checks](check_extended_continuum.py) replay the resonant matrices, averages and flux estimates.

[Physical master equation](simple_bv.md) derives the global ghost law from the interacting enclosing currents for the simple groups, conditional on the same limit. It keeps numerical and higher contacts. [Finite source actions](finite_source_bv.md) encode arbitrarily specified orders in finite-dimensional quantum master equations, and give a separate trace prescription on the original sources. See the [polynomial implementation](source_jets.py) and [nonlinear test](check_source_jets.py).

[Centered BV](centered_bv.md) gives the nilpotent operator of order three, the shifted superpotential and Yukawa terms, the explicit action of the global ghosts and an [exact elimination test](check_centered_bv.py). [Several equations](equation_products.md) constructs simultaneous subtractions for independently marked equation insertions and the six fitted breaking remainders. It gives their conditional variation estimates at fixed observing levels with all the coincident terms in the prescription.

[Off-shell auxiliaries](off_shell.md) transfer the full master defect and eliminate auxiliary equation sources by a finite shift, including at Pfaffian zeros. [Strict source equation](off_shell_sources.md) keeps the white fields on the full Wick hierarchy of the weak sequences. [White-field transfer](white_transfer.md) gives the induced higher contacts and the open square on physical labels.

[Source contraction](sources.md) works at every skew rank and keeps separately tagged contacts. [Gauge resolution](gauge_resolution.md) identifies the sector obstruction for the weighted differential with a flat collar. [Physical states](physical.md) treats the rigid complex on the selected SU(2) reconstruction under the stated inputs. [Holomorphic twist](twist.md) computes a two-letter sector, including SQCD. [The physical dictionary](twist_physical.md) compares both pure arrows to the conditional SU(2) theory. The restricted twist is a diagnostic for the untwisted problem.

[One passive spinor](passive_spinor.md) separates the two charges in the raw auxiliary Ward responses. It gains a full inverse power up to an arbitrary loss in the current charge and gives a one-scalar relative fit for the other. [The inverse-coupling estimate](passive_rate.md) sharpens this relative fit. Both use the positive physical support margins and the common measured integration.

[Absolute decay](passive_decay.md) uses the newer relative wave estimate to handle smooth profiles and several separated raw incidences. The [measured comparison](passive_measured.md) keeps the full graph and complementary numerical terms. Under the stated schedule and upstream estimates, the auxiliary raw minus centered difference is $O_\epsilon(x_N^{-7/6+\epsilon})$ after the indicated operations. [Checks](check_passive_decay.py) exercise signs and exponents.

[Single and multiple raw shifts](raw_singletons.md) and [physical collisions](raw_collisions.md) give a source prescription for arbitrary coincidences among the two original equation rows and six breaking parts with the full auxiliary spinor output. It uses intermediate-level contacts. The $O_\epsilon(x_N^{-1/6+\epsilon})$ comparison keeps the original centered choices and omits extra elementary measurements. [Checks](check_raw_collisions.py) test the subtraction and exterior signs.

For the measured source problem, [rotations](rotations.md) and [shared paths](shared_paths.md) give compact color estimates and a conditional joint total-variation comparison for SU(2). [Three-hit contacts](contacts.md) and [the nearest obstruction](nearest.md) distinguish a bare contact that diverges from a subtracted one. The local-column result above addresses all sixteen columns in its stated stencil and measurement classes. Arbitrary separately marked microscopic terms on the full physical source family require their own bounds.

## Replaying the calculations

Run these commands **in this directory**. The tested environment uses Python 3.12.14, NumPy 2.3.5, SciPy 1.17.0 and SymPy 1.14.0. The replays need no network or GPU. They use two files in the parent research directory, with Git blob checks in [verify.py](verify.py).

```sh
python3 -I -B verify.py --source-only
python3 -I -B verify.py jets simple bv interactions
python3 -I -B verify.py --verbose
```

The last command discovers all `check_*.py` here and runs them with warnings as errors and single-threaded BLAS. They test finite identities, examples, rational bounds and numerical regressions. They cannot certify an analytic estimate uniform in the cutoff or the volume.

A small example for $SU(3)$ uses two flavors for the trace and three for the classical hypersurface.

```sh
python3 -I -B lie_data.py A2 --weight 1 0 --pairs 2
python3 -I -B jets.py A2 --through 6 --weight 1 0 --pairs 3 --holomorphic
```

The first prints $h^\vee=3$, matter index $4$, common scalar charge $-1/2$ and one-loop coefficient $7$. The second counts nine mesons, two baryons and $165$ neutral scalar polynomials at degree six. See [overlap.py](overlap.py) for dense finite matrices, [mesons.py](mesons.py) for the limiting scalar law, [coupled.py](coupled.py) for a coupled small box and [graded.py](graded.py) for the signed algebra used in the checks.

## Inputs and review boundary

Started on [main bfb7a921](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/bfb7a921d0057696512c8b93a2c8dcc48c003eb8). Later proofs identify the input revisions at their point of use, including [cdfde4bc](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/cdfde4bc5c0ececf3963013c70e77f269a17602c) for local columns and [b8782eb1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/b8782eb193ecc56ccdfa9abe3ed986b3ac96e782) for the simple-color transfer. The work branch is `work/305-compact-bv-sqcd-20261228`, in `n1/research/overlap_adjoint_20261205/compact_bv_sqcd_20261228`. The interacting estimates use their cited [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) inputs. The first missing estimate for matter was integrability with the actual Yukawa and noncompact flat directions. For the reference E07.2, E08.2, E10.2 and E12.2 it was uniform control of separately marked microscopic contacts after the common physical subtractions. The previous ledger is unchanged.
