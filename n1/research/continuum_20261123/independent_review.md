# Final cross-review and scope record

**Reviewer:** Codex continuum-input agent. **Date:** 23 November 2026.

## Lift and exact separated chirality — passed

I independently checked Craig's fixed-box path estimates, the polar and frame bounds, determinant structure, and cocycle orientation. The constants are

$$
\begin{array}{c|cc}
&\text{fundamental}&\text{adjoint}\\\hline
\text{polar path error}&108\delta&216\delta\\
\text{cocycle defect}&954\delta&1908\delta\\
\text{transition error}&23850\delta&47700\delta
\end{array}
$$

and the comparison is $95832\delta\le11979/25000<1/2$. The frame constant 25 follows from resolvent error at most $4\kappa$, each normalized-frame error at most three times that, and one further cocycle error. These bounds use only finite path lengths and normalized weights, with no volume factor or small-global-holonomy assumption.

The fundamental block remains quaternionic; its transitions are in SU(2). The native block stays real and oriented. Craig's determinant corrections are therefore exactly trivial. The weighted comparison obeys the correct noncommutative overlap equation and its positive polar factors define an oriented bundle isomorphism. The native curvature/locality thresholds must remain in force in addition to $\delta\le1/200000$. On the flat four-torus, the index trace ratio and chirality-preserving zero-mode map then prove $\operatorname{ind}D\in4\mathbb Z$.

The separated-site Berezin proof is correct even when the Pfaffian vanishes. Its only identified prose error—the sign of the Berezin Jacobian—was corrected; the displayed Ward identity was already correct. Ordinary Z4 selection for distinct fermion sites does not assert an order-four action of the symmetric lattice generator on every bare mode. Coincident insertions retain contact terms.

## Local restoration classification — passed within its stated scope

The physical low-dimension operator list, two-current space, Bianchi reduction, and SU(2) cubic-spinor cancellation support the conditional theorem. I replayed `lift_certificate.py`, `chiral_selection.py`, and `symmetry_certificate.py` with exact arithmetic; all passed. Nonperturbative local mixing, uniform cutoff estimates, contact algebra, and reconstruction remain explicit hypotheses or further requirements.

## Native free covariance — coefficient calculation passed

I independently recomputed the first three regular coefficients from the stated native temporal-axis Hessian. The stabilizer elimination and exact negative upper bound

$$
-\frac{394853}{8257536}<0
$$

agree. This excludes the stated positive one-step-transfer Stieltjes representation of that free scalar covariance. The qualifications concerning the massless zero-spatial-momentum prescription, gauge-invariant observables, and the continuum limit are necessary and correctly retained. It is not an interacting gauge-invariant positivity theorem or a proof against continuum existence.

## Smooth plaquette weight — passed for pure gauge fields and boundary integration

The hard-cap negative character coefficient is correct. The autocorrelation construction has the claimed exact support and positive character coefficients. Multiplication by the Wilson plaquette factor preserves them. The smooth cap makes every coefficient of the finite Grassmann density extend smoothly by zero inside the original reconstruction domain; compact-group integration by parts then has no boundary flux. I replayed `verify_character_calculation.py` successfully.

These results prove pure-gauge reflection positivity for the repaired plaquette measure and remove that boundary flux. They do not prove interacting Majorana reflection positivity, universality, or the disappearance of the remaining bulk supersymmetry defect.

## Wilson support theorem — scope checked

I authored this theorem; the root agent independently checked its conditional-link geometry. It concerns ordinary Wilson **reference** measure, not an assumption that the native blocked action equals Wilson's. For $n\ge3$, the action normalization and condition $\beta_n\le c\log n+b$, $c\Delta<4$, are explicit. The result excludes global uniform Lp or entropy transfer for any density supported on the tiny admissible event. It does not exclude a direct construction or a transfer after suitable coarse integration. The public Lean theorem's unspecified coupling slope is not silently replaced by a perturbative value.

No reviewed result establishes four-dimensional supersymmetric continuum existence.

**Signed:** Codex continuum-input agent, 23 November 2026.


## Additional independent derivations

The positivity reviewer independently derived the native temporal reconstruction and covariance in [native_free_covariance_audit.md](native_free_covariance_audit.md). The symmetry-restoration reviewer independently audited its spectral scope and the all-size Wilson support estimate in [independent_route_review.md](independent_route_review.md). These are separate Codex agents, not external human referees.


## Joint Wilson Majorana theorem

The symmetry-restoration reviewer separately checked the complete one-Majorana crossing signs, positive-cone argument, even-slab orientation, gauge reduction, and strict partition-function estimate, then replayed its complete small reflection Gram certificate. See [the signed review](wilson_majorana_independent_review.md). This additional theorem uses Wilson fermions. It does not resolve the coupled positivity question for the native cell-blocked operator discussed above.

The positivity reviewer also recorded the lift/chirality, local-classification and Wilson-support checks in [cross_review.md](cross_review.md).
