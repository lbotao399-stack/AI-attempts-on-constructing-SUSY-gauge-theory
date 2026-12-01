# Independent source review of the exact one-loop coefficient

Task [#112][task], `october-pure-reproduction`. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `ym_proof_understanding`.
Reviewed author: ChatGPT, GPT-6 Astra Pro, root. Date: 25 November 2026.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.

**Result:** the complete determinant calculation, both factors of one half,
the real invariant-color argument, the angular moments, and the normalized
whole-domain error agree with the inspected source proofs. One finite-block
sign overstatement was corrected before acceptance. This is a bounded
mathematical and source review; it is not a Lean execution or a verification
of every transitive physical estimate.

## Accepted snapshot

| Artifact | SHA256 |
|---|---|
| `one_loop_coefficient_derivation.md` | `9b7e505c6aedde1a924d63d8b72b526044f4c5fce23fc77a957b7fbf5e102484` |
| `one_loop_coefficient_source_registry.json` | `fd42293522d465497c4dcbf5f4dc4141ddc9423c779902b649218e85e5c12a99` |
| `verify_source_registry.py` | `c9b35cb1cdec4600d3ab1d8c1c91d57646f38b440f4587fe4cb0dbd4d7dc5345` |
| `one_loop_coefficient_independent_registry_check.json` | `b80bcf5dc3674d2e97839639f34542a37d5bc1f85efd8c9820892b0adfe167b2` |

The primary text is the committee package at
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028/submission/`. Registered files were also compared
byte for byte with the original archive recorded at
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
The checker records these expected pins; it does not authenticate Git history.

## Proof bodies and mathematical checks

| Calculation | Primary proof bodies inspected independently | Finding |
|---|---|---|
| Complete real determinant variation | `Joint/OnShell.lean`: `identity_line`, `det_line`, `det_one_way`, `direction_inverse`, `trace_log_first`, `trace_log`; `Joint/Completion.lean`: `Memo` | Jacobi's formula is derived at the identity and transported by the invertible matrix. The inverse derivative keeps its multiplication order. The mixed second logarithmic derivative has the full arch term minus the full ordered two-vertex trace. The theorem requires a nonzero real determinant; positive-Hessian bounds are supplied separately by physical clients. |
| Vector, ghost and Taylor normalizations | `Loops/Fourier.lean`: `framePay`, `figure`; `OneLoop/Lattice.lean`: `coring`, `massif`, `amena`; `OneLoop/Weights.lean`: `flareY`; `OneLoop/Bubbles.lean`: `strolls`, `keelRay`, `Rally.coin` | The vector log determinant carries `1/2` and the ghost carries `-1`. The second external-momentum Taylor coefficient contributes another `1/2`. `flareY 2` is the raw second derivative. The actual regulator families remain in the integrand. |
| Invariant form on the entire real color space | `Gauge/Casimir.lean`: `Simple.ideals`, `Simple.nontrivial_color`, `ad_skew`, `invariant_scalar`, `minusKilling_symm`, `minusKilling_invariant`, `trace_adjoint` | The Riesz representative is self-adjoint and commutes with every adjoint action. A real eigenvalue exists because the finite color space is nontrivial. Its entire nonzero eigenspace is an ideal, hence is the entire space by real simplicity. This proves the scalar form for every pair of color vectors. The trace normalization then identifies that scalar with `G.casimir`, using `G.lieDim ≠ 0`. |
| Full color/vector bubble trace | `OneLoop/Bubbles.lean`: `taxPerl`, `tintTrace`, `flailTrace`, `shuntTrace`, `plaidSurge`, `waveOrb`, `waveVec` | The color trace is exactly `-G.casimir` on the stated unit color direction. The complete four-dimensional vector trace is `4*p^2 - 8*t^2`. The shifted denominator is nonzero on a neighborhood of zero when `flay k > 0`; the source asserts the required germ equality, not an identity across possible denominator zeros. |
| Raw bubble second derivative | `OneLoop/Bubbles.lean`: `axa`, `binomialV`, `divCatch`, `poleVec`, `haloRate` | Differentiating the shifted inverse squared norm gives the coefficients `8` and `-2`. Ghost minus half-vector has raw second derivative `2 * poleVec`. The outer Taylor factorial produces precisely `poleVec`. Tadpoles and the difference between lattice and continuum bubbles remain in the separate full error. |
| Rotation and fourth moments | `OneLoop/MomentumIntegral.lean`: `alpine`, `joy_rotate`, `joy_rate`, `joy_two`, `prismAx`, `joy_knot`, `joy_heights` | Orthogonal invariance is used with actual Euclidean measure on the shell. The second-moment trace gives `1/4`. The sum-and-difference fourth-power identity gives the ratio `3` between equal-axis and distinct-axis moments; the remaining trace gives `1/24`. No normalized-sphere convention is inserted. |
| Radial measure and Fourier normalization | `OneLoop/MomentumIntegral.lean`: `guildDraw`, `solidGaia`, `shell_turn`, `polar_m`, `poleSpin` | The ball volume is `π^2*r^4/2`, the radial factor is `2*π^2*r^3`, and the unit-period momentum torus gives `cartWeight = (2*π)^(-4)`. Their combination yields exactly `-11*G.casimir/(24*π^2)` multiplying `log μ⁻¹`. |
| Differentiation of the complete integral | `OneLoop/MomentumIntegral.lean`: `plunge_green`, `plunge_ride`, `plunge_dive`, `plunge_fare`, `stroll_size`, `keel_hold`, `polar_clock` | The proof differentiates twice in the external momentum at each fixed admissible family member. Compactness gives a constant integrable majorant for these derivatives. It makes no derivative claim in the regulator `μ`. The exact `alphaPay` identity follows from the actual integrated lattice symbol. |
| Every momentum region and its error | `OneLoop/Bubbles.lean`: `Waves1`, `Waves2`; `OneLoop/MomentumIntegral.lean`: `peel_p`, `poleBudget`, `costZone`, `absoluteGeode` | The inner ball costs `A*π^2/2`; the annulus costs at most `3*D*π^2`; the rest of the cube costs at most `A*volume.real boundsEarth`. The unit ball lies in the fundamental cube, and the three sets are disjoint as specified in the proof. The cube has volume `16*π^4`. |

The scalar calculations were also recomputed independently of the source's
`ring` and `field_simp` calls:

\[
\begin{aligned}
4\left(\frac14-\frac4{24}-1\right)
&=4\left(\frac{3-2-12}{12}\right)
=-\frac{11}{3},\\
\frac1{16\pi^4}
\left(-\frac{11}{3}\right)(2\pi^2)
&=-\frac{11}{24\pi^2},\\
\frac1{16\pi^4}
\left(\frac{A\pi^2}{2}+16A\pi^4+3D\pi^2\right)
&=A+\frac{A}{32\pi^2}+\frac{3D}{16\pi^2}.
\end{aligned}
\]

The last equality evaluates the exact source constant using the product
volume of its four half-open intervals and the measure-preserving
`exileE`. The source's `costZone` leaves that cube volume unevaluated.
This additional elementary evaluation introduces no estimate on the cube
and loses no momentum region.

## Quantifiers and the corrected sign

The three-region estimate assumes `0 < μ ≤ 1`, `A,D ≥ 0`, the stated
joint-strip regularity for every pair of field slots, and the full
`Waves1` and `Waves2` contracts on their stated real fundamental domain.
Uniformity as `μ` varies follows only when the same `A,D` work for
every member of the allowed family. The note states this requirement.

The finite-dimensional invariant-form proof proves its result after
symmetry and infinitesimal color invariance have been supplied. It does
not itself supply the momentum Ward identities or establish the complete
kinetic jet from the scalar bubble calculation.

The original sentence claiming that the whole kinetic correction is
negative along increasing block factor was narrowed to the negative
coefficient of `log L`. Indeed the exact inequality controls the complete
coefficient within a bounded remainder; it does not force a sign at every
finite `L ≥ 1`. The accepted version also explains the derivative notation
before its first displayed use and writes multiplication by the full
vector identity unambiguously.

The final SU(2) normalization is cross-referenced to the separate foundational
calculation. This review checked the arithmetic `11*8/24 = 11/3` and
`(11/3)/4 = 11/12`; it does not re-audit that companion's derivation of the
physical color metric or the full calibrated-history construction.

## Mechanical verification and remaining frontier

The independent checker passed **11 files, 167 exact declaration tokens,
11 original-archive byte matches, and 38 referential supplier edges**.
Its negative lexical controls passed. It performed no Lean elaboration,
kernel verification, namespace resolution, or semantic edge validation;
`lean_run` and `proof_verified` are `false`.

The physical construction of the uniform `Waves1` and `Waves2` bounds,
the complete Ward/symmetry identification, and the same-coefficient
finite-volume/history passage remain separate supplier calculations.
They are treated in `one_loop_supplier_provenance.md` and the subsequent
weighted-inverse derivation. The bounded acceptance here must not be
read as a claim that every upstream analytic input has been reproduced.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
