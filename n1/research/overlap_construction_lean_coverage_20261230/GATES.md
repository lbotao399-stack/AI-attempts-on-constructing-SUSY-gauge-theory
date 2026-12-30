# Construction Lean Coverage Map

Each row records a remaining construction obligation. **Conditional** means at least
one named component was checked. **Unmapped** means this audit has no such entry.
Both leave the gate open in Lean. Read the [method](README.md) and the
[exact acceptance clauses](CLAUSES.tsv) before interpreting any row.

## A · Regulated measure and sources

| Gate | Clauses | Evidence in Lean | Remaining obligation |
| --- | ---: | --- | --- |
| A01 | 2 | [Conditional](PROOFS.md#a01) | Define one SU(2) adjoint Majorana regulator including its spin structure, orientation, bare data and zero-temperature boundary prescription. |
| A02 | 2 | [Conditional](PROOFS.md#a02) | Build the compact gauge measure and verify the full change of variables, action and source laws on its actual domain. |
| A03 | 2 | [Conditional](PROOFS.md#a03) | Orient the Majorana Pfaffian globally across the admissible gauge family, including singular configurations. |
| A04 | 3 | [Conditional](PROOFS.md#a04) | Construct every source coefficient as a finite integral and prove the zero-mode saturation formulas at the same cutoff. |
| A05 | 2 | Unmapped | Pin each counterterm and normalization in the finite functional and prove its symmetry and scaling constraints. |
| A06 | 2 | Unmapped | Remove each auxiliary cutoff at fixed physical gauge spacing with the interacting source coefficients still defined. |
| A07 | 2 | [Conditional](PROOFS.md#a07) | Prove the chosen physical denominator is nonzero for every admissible cutoff and has the required reality and sign. |
| A08 | 2 | Unmapped | Derive the finite Haar differentiation formula with the true density, singular strata and all source variation terms. |
| A09 | 3 | [Conditional](PROOFS.md#a09) | Identify the axial transformation of the actual measure and its response to each allowed center background. |

## B · Physical regulator and joint tuning

| Gate | Clauses | Evidence in Lean | Remaining obligation |
| --- | ---: | --- | --- |
| B01 | 2 | [Conditional](PROOFS.md#b01) | Prove regulator locality and exclude unwanted light species for the chosen adjoint lattice kernel. |
| B02 | 2 | Unmapped | Bound the physical reflected form with all odd signs and contact terms before taking the continuum limits. |
| B03 | 4 | Unmapped | Construct the prelimit temporal representation and prove the regularity estimates in its physical time variable. |
| B04 | 4 | Unmapped | Identify every fermionic derivative with the prescribed insertion, including repeated arguments and all contact terms. |
| B05 | 3 | Unmapped | Prove uniform finite-volume bounds for the whole local source family with its physical normalizations. |
| B06 | 3 | Unmapped | Construct the embeddings of physical sources between boxes and bound their tails uniformly in the volume. |
| B07 | 4 | Unmapped | Obtain the joint spacetime functional on the declared physical algebra at fixed spacing along the chosen limits. |
| B08.1 | 3 | Unmapped | Define the mass reading on the interacting finite measure and derive its complete parameter response. |
| B08.2.1 | 3 | Unmapped | Exhibit the required domains on one simultaneous family of admissible mass and coupling parameters. |
| B08.2.2.1 | 3 | Unmapped | Calibrate the mass reading in absolute physical units on the regulator family used for matching. |
| B08.2.2.2 | 3 | Unmapped | Prove quantitative conditioning on both tuning and trajectory domains, with the required uniform constants. |
| B08.3.1 | 4 | Unmapped | Realize the critical singularity and residual coordinates by the actual interacting response functions. |
| B08.3.2 | 4 | Unmapped | Prove strict electric and magnetic response inequalities for the complete physical currents. |
| B08.3.3 | 5 | Unmapped | Derive the negative-side sign of the actual tuning observable on the common family. |
| B08.3.4 | 4 | Unmapped | Derive the positive-side sign for that same observable and domain, with compatible errors. |
| B08.3.5 | 6 | Unmapped | Select an admissible root and verify every simultaneous physical existence quantifier at that choice. |
| B08.3.6 | 6 | Unmapped | Prove the uniform normalization and transport estimates for every component of the matched current. |
| B08.4 | 3 | Unmapped | Construct the interacting bare trajectory with the same additive tuning that enters the measured observables. |
| B08.5 | 3 | Unmapped | Prove locality at criticality and identify the soft-mass parameter in the source functional. |
| B09 | 3 | Unmapped | Choose one trajectory satisfying the positivity, chirality and source estimates at every required scale. |
| B10 | 3 | Unmapped | Prove compatibility of all regulator reductions on the entire physical source family, including singular sectors. |

## C · Blocking and uniform estimates

| Gate | Clauses | Evidence in Lean | Remaining obligation |
| --- | ---: | --- | --- |
| C01 | 3 | Unmapped | Bound the bottom of the full fine fluctuation form uniformly on the actual constrained fluctuation space. |
| C02 | 2 | Unmapped | Derive the scale-uniform decay and trace-ideal estimates for the physical fine propagators. |
| C03 | 3 | Unmapped | Place the renormalized fine determinant with the prescribed subtractions in the required local norm. |
| C04 | 3 | Unmapped | Bound the full fine-integration output with all source orders and the stated locality losses. |
| C05 | 3 | [Conditional](PROOFS.md#c05) | Construct one gauge and gluino blocking map and prove the exact physical integral identity for it. |
| C06 | 3 | Unmapped | Prove associativity across successive scales including contact coefficients, sources and the axial Jacobian. |
| C07 | 3 | Unmapped | Control the generated four-gluino vertex in the joint local norm at the physical parameters. |
| C08 | 3 | Unmapped | Remove the auxiliary gluino mass on every fixed physical test family with the required uniform estimates. |
| C09 | 3 | [Conditional](PROOFS.md#c09) | Match the coupling flow coefficient to the compact regulator, including the normalization of the remainder. |
| C10 | 3 | Unmapped | Prove closure of the specified norm for joint gauge, fermion and source operations. |
| C11 | 3 | Unmapped | Bound the small-field gauge integral with every required fermion coefficient and source weight. |
| C12 | 3 | Unmapped | Control the full complement of the small-field region in that same norm along the selected trajectory. |
| C13 | 3 | Unmapped | Extract all relevant and marginal fermion terms and prove the prescribed remainder bound. |
| C14.1 | 3 | Unmapped | Construct the physical averages with independent path and resolution choices and prove compatibility. |
| C14.2 | 4 | [Conditional](PROOFS.md#c142) | Verify integrability of the physical sources at the actual parameters, including normalization and charged channels. |
| C15 | 3 | Unmapped | Prove that one complete quantitative physical step sends the full admissible input class into its successor. |
| C16 | 3 | [Conditional](PROOFS.md#c16) | Construct the running trajectory inside those admissible domains with constants valid for all later steps. |
| C17 | 3 | Unmapped | Close the joint analytic induction through arbitrarily many scales with all losses summable. |
| C18 | 3 | Unmapped | Control the common vacuum normalization and all normalized source ratios throughout that induction. |

## D · Limits, reconstruction and sectors

| Gate | Clauses | Evidence in Lean | Remaining obligation |
| --- | ---: | --- | --- |
| D01.1 | 3 | [Conditional](PROOFS.md#d011) | Obtain the full tensor and path two-point variation bounds with constants uniform in the physical limits. |
| D01.2 | 4 | [Conditional](PROOFS.md#d012) | Join the positive-sea estimates to the common fitted positive residual-mass sequence and the full low and high spectral comparison. |
| D02.1 | 3 | Unmapped | Prove the joint estimates beyond balanced equations for every required unbalanced physical source. |
| D02.2 | 3 | Unmapped | Construct all joint coefficients with saturation and the physical sea weighting on that same family. |
| D03.1 | 3 | Unmapped | Produce jointly continuous spacetime distributions for all local gluino composites on the selected sequence. |
| D03.2.1 | 3 | Unmapped | Identify products of covariant differences as distributions, including their diagonal extensions. |
| D03.2.2 | 5 | Unmapped | Control every required derivative and gauge composite along the target trajectory. |
| D04.1 | 3 | Unmapped | Build a common hierarchy on all local tensor and ray tests with the prescribed joint analyticity. |
| D04.2 | 4 | Unmapped | Obtain a single renormalized extension on overlapping supports compatible with all source restrictions. |
| D05 | 4 | Unmapped | Construct a nonzero connected physical witness and rule out the specified Gaussian alternatives at separated points. |
| D06.1 | 3 | Unmapped | Prove continuous covariance of the six-plane spinors and path data after the common limits. |
| D06.2 | 4 | Unmapped | Transport complete physical covariance through the actual symmetry-breaking and mixing channels. |
| D07.1 | 3 | Unmapped | Construct positive-time representatives for the full reflected algebra with the original odd reflection conventions. |
| D07.2 | 3 | Unmapped | Prove positivity for every finite family after the actual cutoff and volume limits, retaining contacts and zero-mode terms. |
| D08 | 3 | [Conditional](PROOFS.md#d08) | Build the nonzero cyclic Hilbert space and continuous Poincare action from the same selected hierarchy, with the physical forward spectrum. |
| D09 | 3 | [Conditional](PROOFS.md#d09) | Construct the real-time field maps from the hierarchy and prove their adjoint, domain, energy, covariance and graded locality estimates. |
| D10.1 | 3 | Unmapped | Verify the three prescribed limits in order on the linear spinor family without changing its normalization. |
| D10.2 | 4 | Unmapped | Pass the fixed physical scale sources to four-space in every required channel and test topology. |
| D11 | 3 | Unmapped | Identify all those limits with the same target theory while preserving the witness, normalization, covariance and reflected coefficients. |
| D12 | 3 | [Conditional](PROOFS.md#d12) | Select an actual positive-energy extremal representation of that hierarchy and verify the infrared boundary conditions for the charges. |

## E · Currents, insertions and contacts

| Gate | Clauses | Evidence in Lean | Remaining obligation |
| --- | ---: | --- | --- |
| E01 | 3 | Unmapped | Prove that the physical regulator symmetries exhaust the breaking basis with the required mixing relations. |
| E02 | 3 | Unmapped | Derive the separated bare-current defect on the complete gauge and Majorana integral with all fluctuating terms. |
| E03 | 3 | Unmapped | Compute the current-spectator contact coefficient and the vacuum diagonal subtraction in the common normalization. |
| E04 | 3 | Unmapped | Prove differentiability of the actual two-source functional at zero modes and across the Haar collar. |
| E05 | 3 | Unmapped | Construct the high-energy local subtraction on that current pairing and control its support and bounds. |
| E06 | 3 | Unmapped | Derive the full finite-regulator Ward functional on arbitrary physical sources, including contact terms. |
| E07.1 | 2 | Unmapped | Prove the complete first variation on the regulated elementary words with all defect components. |
| E07.2 | 4 | [Conditional](PROOFS.md#e072) | Derive the physical bounds and cancellation data on the tuned trajectory and identify the limiting defect for arbitrary composites. |
| E08.1 | 3 | Unmapped | Prove a local expansion of all repeated breakings with ordered coincidences and the stated remainder. |
| E08.2 | 4 | Unmapped | Realize the expansion on the quantum functional and close all physical channels with common subtractions. |
| E09 | 3 | Unmapped | Construct the supercurrent distribution from the regulated source family and fix its physical normalization. |
| E10.1 | 2 | Unmapped | Derive the ordered coincidences of the bare action forces on the interacting regulator. |
| E10.2 | 3 | [Conditional](PROOFS.md#e102) | Recover both renormalized field equations and all composite contact terms from the joint source identities. |
| E11 | 3 | [Conditional](PROOFS.md#e11) | Transport the separated Ward relations to all required insertions in one selected continuum theory. |
| E12.1 | 3 | Unmapped | Realize the first transformation on weighted gluino products with the physical test functions and signs. |
| E12.2 | 4 | [Conditional](PROOFS.md#e122) | Identify each normalized transformation and its allowed operator mixing, including the two independent conjugation relations. |
| E13.1 | 3 | Unmapped | Extend the multiple-current products to the diagonals compatibly with the previous single-current identities. |
| E13.2 | 4 | Unmapped | Prove the complete current product formula including the stress term and control the surface terms. |
| E14.1 | 3 | Unmapped | Derive the local displacement contact in the stress Ward identity on the same source functional. |
| E14.2 | 4 | [Conditional](PROOFS.md#e142) | Fix stress normalization and improvements and identify the resulting charges with the translation generators. |
| E15.1 | 3 | [Conditional](PROOFS.md#e151) | Prove the local odd-bracket consistency relation with the physical displacement coefficient. |
| E15.2 | 4 | Unmapped | Exclude any forbidden residual quantum breaking and realize the allowed anomaly terms with full contact consistency. |
| E16.1 | 3 | Unmapped | Construct the ordered odd responses and the stress variation on a single common functional. |
| E16.2 | 4 | Unmapped | Verify all four normalized Ward identities for every physical insertion, including all prescribed contact extensions. |

## F · Charge operators and algebra

| Gate | Clauses | Evidence in Lean | Remaining obligation |
| --- | ---: | --- | --- |
| F01 | 2 | Unmapped | Build the localized supercharge approximants as operators on a dense domain of the selected representation. |
| F02 | 3 | [Conditional](PROOFS.md#f02) | Prove the required infrared convergence of those approximants on the same physical domain. |
| F03 | 2 | [Conditional](PROOFS.md#f03) | Establish time independence and rule out leakage for the chosen infrared boundary conditions. |
| F04 | 2 | [Conditional](PROOFS.md#f04) | Verify the formal charge adjoints and graph-core estimates for the actual limiting currents. |
| F05 | 3 | [Conditional](PROOFS.md#f05) | Produce a common invariant dense domain for the physical limits and every required ordered product. |
| F06 | 3 | [Conditional](PROOFS.md#f06) | Identify the action of these limiting charges on the entire physical algebra with the prescribed graded transformations. |
| F07 | 2 | [Conditional](PROOFS.md#f07) | Transport the spinor covariance and translation identities to the closed physical charges and their domains. |
| F08 | 3 | Unmapped | Identify the mixed bracket of the constructed charges with physical four-momentum in the fixed normalization. |
| F09 | 3 | [Conditional](PROOFS.md#f09) | Establish the same-chirality bracket with the exact boundary and topological terms allowed in the selected sector. |
| F10 | 3 | [Conditional](PROOFS.md#f10) | Realize the charge algebra and a normalized invariant vector in the constructed sector and verify annihilation by all four charges. |
