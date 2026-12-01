# The first quantum step for the smooth joint block

This note concerns the separate smooth continuum-to-lattice block in
[the previous classical contribution](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/8e7332351ab84375cbb64908822373ab64acbc9d/n1/research/quartic_20261123). It does not change the native compact-link
action. The new block's fine spectral gap controls long distances, but does
not remove short-distance loop divergences. The exact first counterterm is
computed below. The general renormalization and BV-transfer results used at
the end are established results, not novelty claims.

## 1. A smooth cell block is not an ultraviolet cutoff

Work on a fixed four-torus tiled by finitely many unit cells. The averaging
operator `B` in the earlier locality proof maps a continuum field to finitely
many coarse variables, and its adjoint has smooth range. Consequently
`2 B† B` has finite rank and a smooth integral kernel.

Let `P` be a self-adjoint Laplace-type operator bounded below, and let `R`
be a bounded self-adjoint trace-class perturbation. The trace norm is the sum
of singular values. Duhamel's identity gives the exact formula

$$
e^{-t(P+R)}-e^{-tP}
=-\int_0^t e^{-(t-s)(P+R)}R e^{-sP}\,\mathrm ds.
$$

If `P` and `P+R` are bounded below by `-c`, their heat-trace difference obeys

$$
\left|\operatorname{Tr}(e^{-t(P+R)}-e^{-tP})\right|
\le t e^{ct}\|R\|_1 .
$$

Thus the difference divided by `t` is integrable at zero. In particular,
none of the nonpositive-power heat-trace coefficients, including the
constant coefficient responsible for the logarithmic divergence in four
dimensions, changes under this perturbation.

This applies directly to the fine vector and ghost operator shifts.
For the Majorana operator write the smooth self-adjoint block term as
`R=2 B† B`; the Euclidean covariant Dirac operator is anti-Hermitian. Then

$$
(\not D+R)^\dagger(\not D+R)
=-\not D^2+[R,\not D]+R^2.
$$

Since the range and the adjoint range of `R` are smooth and finite
dimensional, both the commutator and `R²` are bounded, smooth, finite-rank
operators. The same heat-trace argument applies. Squaring here computes
the parity-even ultraviolet divergence; the determinant phase and its
gauge-anomaly question are separate.

This is not a failure of the earlier classical locality theorem: there
were only trees there. A closed loop still integrates arbitrarily high
continuum momenta at fixed coarse lattice spacing.

## 2. Gauge, ghost and Majorana determinants with their exact factors

Use an anti-Hermitian adjoint background connection `D`, with curvature
`[D_mu,D_nu]=ad(F_mu_nu)`. Denote this curvature endomorphism by
`Omega_mu_nu`. Spinor indices remain implicit matrix indices throughout
the derivation. The gamma matrices obey the Euclidean Clifford relation.
The antisymmetrized gamma product is
`gamma_mu_nu=(gamma_mu gamma_nu-gamma_nu gamma_mu)/2`.

At vanishing background gluino, the background-Feynman-gauge operators
are

$$
\begin{aligned}
(P_{\mathrm{vector}})_{\mu\nu}
&=-D^2\delta_{\mu\nu}-2\Omega_{\mu\nu},\\
P_{\mathrm{ghost}}&=-D^2,\\
P_{\mathrm{spinor}}&=-\not D^2
=-D^2-\tfrac12\gamma_{\mu\nu}\Omega_{\mu\nu}.
\end{aligned}
$$

The gauge integral is an inverse square-root determinant. The complex
ghost pair gives a determinant. One Majorana gluino gives a Pfaffian,
whose magnitude is the fourth root of the squared-Dirac determinant.
The one-loop effective action therefore contains

$$
\Gamma_1=\tfrac12\log\det P_{\mathrm{vector}}
-\log\det P_{\mathrm{ghost}}
-\tfrac14\log\det P_{\mathrm{spinor}}.
$$

In this expression only the ultraviolet logarithmic coefficient is being
computed; a positive infrared shift may be used when defining individual
determinants. Its field-independent contributions do not affect the
curvature-squared logarithm.

For a flat closed four-manifold and `P=-(D²+E)`, the integrated constant
heat-trace coefficient is

$$
a_4(P)=\frac1{(4\pi)^2}\int
\operatorname{tr}\left(\frac1{12}\Omega_{\mu\nu}\Omega_{\mu\nu}
+\frac12 E^2\right).
$$

The total-derivative term integrates to zero. This standard heat-kernel
identity is Vassilevich, Eq. (4.28). Here `tr` includes all fiber indices
of the relevant operator; `tr_ad` below includes only adjoint color.

The vector endomorphism is `E_mu_nu=2 Omega_mu_nu`. Antisymmetry of the
curvature gives

$$
\operatorname{tr}_{\mathrm{vector,ad}}\Omega^2
=4\operatorname{tr}_{\mathrm{ad}}\Omega^2,
\qquad
\operatorname{tr}_{\mathrm{vector,ad}}E^2
=-4\operatorname{tr}_{\mathrm{ad}}\Omega^2.
$$

For spinors,

$$
\operatorname{tr}_{\mathrm{spin}}
(\gamma_{\mu\nu}\gamma_{\rho\sigma})
=4(\delta_{\mu\sigma}\delta_{\nu\rho}
-\delta_{\mu\rho}\delta_{\nu\sigma}),
$$

$$
\operatorname{tr}_{\mathrm{spin,ad}}E^2
=-2\operatorname{tr}_{\mathrm{ad}}\Omega^2.
$$

Consequently the three coefficients, with the common factor
`(4 pi)^(-2) integral tr_ad(Omega²)` removed, are exactly

| Determinant | Heat coefficient | Effective-action weight | Product |
|---|---:|---:|---:|
| Vector | `4/12 - 4/2 = -5/3` | `1/2` | `-5/6` |
| Complex ghost pair | `1/12` | `-1` | `-1/12` |
| Squared Majorana Dirac operator | `4/12 - 2/2 = -2/3` | `-1/4` | `1/6` |

Their sum is

$$
-\frac56-\frac1{12}+\frac16=-\frac34.
$$

Since a proper-time logarithm of a determinant is minus the heat trace
integrated against `dt/t`, the ultraviolet logarithm in `Gamma_1` is

$$
\left[\log\frac{\Lambda^2}{\mu^2}\right]\Gamma_1
=\frac{3}{64\pi^2}\int
\operatorname{tr}_{\mathrm{ad}}(\Omega_{\mu\nu}\Omega_{\mu\nu}).
$$

Brackets extract the coefficient of the displayed logarithm. The lower
proper-time endpoint is `Lambda^(-2)` and the reference endpoint is
`mu^(-2)`. This is an exact coefficient statement, not a claim that the
finite part of the one-loop determinant has been evaluated.

For `SU(2)`, with fundamental generators `-i sigma_a/2`, the adjoint trace
normalization is `tr_ad(ad(T_a)ad(T_b))=-2 delta_ab`. With invariant norm
`<F,F>=-2 tr_fund(F F)`, the result becomes

$$
\boxed{\left[\log\frac{\Lambda^2}{\mu^2}\right]\Gamma_1
=-\frac{3}{32\pi^2}\int\langle F_{\mu\nu},F_{\mu\nu}\rangle.}
$$

For the classical normalization
`S_g=(4 g²)^(-1) integral <F_mu_nu,F_mu_nu>`, the required positive bare
counterterm is therefore

$$
\boxed{\left[\hbar\log\frac{\Lambda^2}{\mu^2}\right]
\frac1{g_{\mathrm{bare}}^2}=\frac{3}{8\pi^2}.}
$$

The coefficient of `hbar log(Lambda/mu)` is correspondingly `3/(4 pi²)`.
Equivalently the coefficient of `hbar g³` in the beta function is
`-3/(8 pi²)`, or the conventional first beta coefficient is `6`.
These are the familiar pure `N=1`, `SU(2)` coefficients, independently
recovered here with the determinants appropriate to the joint block.
They are not a claim of a new beta function. The full supersymmetric
counterterm includes the gluino and antifield/source terms required by
the extended identity; the bosonic background calculation alone does
not determine gauge-dependent field redefinitions.

## 3. What exact Gaussian blocking does to normalization

For a positive finite-dimensional bosonic kinetic matrix `K`, a positive
inverse width `alpha`, and a block matrix `B`, the fine and coarse Hessians
are

$$
K_{\mathrm{fine}}=K+B^T\alpha B,
\qquad
K_{\mathrm{coarse}}=
\alpha-\alpha B K_{\mathrm{fine}}^{-1}B^T\alpha.
$$

The exact determinant identities are

$$
\frac{\det K_{\mathrm{fine}}}{\det K}
=\det(1+\alpha B K^{-1}B^T),
\qquad
\det K_{\mathrm{fine}}\det K_{\mathrm{coarse}}
=\det K\det\alpha.
$$

On a continuum torus the first ratio has the same finite-dimensional
meaning when `K` is an invertible elliptic operator and the range of
`B†` is smooth: it is a Fredholm determinant of a finite-rank operator.
The formula defines a relative determinant; it does not turn either
individual unrenormalized continuum determinant into a finite number.

For Majorana matrices, take `K` and `alpha` antisymmetric and invertible,
with an even number of fine and coarse generators. The same Schur formula
is antisymmetric, and with a common ordered Berezin convention,

$$
\operatorname{Pf}K_{\mathrm{fine}}
\operatorname{Pf}K_{\mathrm{coarse}}
=\operatorname{Pf}K\operatorname{Pf}\alpha.
$$

This follows by the unit-determinant triangular change
`eta=chi-B psi` in the full antisymmetric quadratic form. It is stronger
than checking the squares of the Pfaffians, because it fixes their sign.

The exact script gives a bosonic relative determinant `8354/4455`, and
Majorana Pfaffians

$$
\frac{8695}{81}\cdot\frac{37422}{1739}=2310
=30\cdot77.
$$

## 4. Quantum transfer is conditional on quantum input

Suppose a finite-dimensional fine quantum master action, together with
its measure, satisfies

$$
\frac12(S,S)-\hbar\Delta S=0.
$$

Here the antibracket is the canonical odd Poisson bracket, and `Delta`
is the corresponding measure divergence operator. Add inert Gaussian
noise with its antifields, perform the unit-Berezinian canonical
coordinate change `x=B y+eta`, and integrate on the fine Lagrangian
`y*=0`. Define the retained density by

$$
\rho_{\mathrm{coarse}}(x,x^*)
=\int_{y^*=0}\exp(-\widetilde S/\hbar)\,\mathrm dy.
$$

If all Berezin coefficients are integrable and boundary terms vanish,

$$
\Delta_x\rho_{\mathrm{coarse}}
=-\int_{y^*=0}\Delta_y\exp(-\widetilde S/\hbar)\,\mathrm dy=0.
$$

Where the logarithm is defined, or as a formal expansion with invertible
leading density, this is the coarse quantum master equation for
`-hbar log rho_coarse`. In the nonperturbative formulation the density
identity is meaningful even if a globally single-valued logarithm is
unavailable. Fubini and the same change of variables give

$$
Z_{\mathrm{coarse}}=Z_{\mathrm{fine}}Z_{\mathrm{noise}}.
$$

Thus blocking transfers an existing normalization. It cannot change a
zero periodic normalization into a nonzero one, and it does not prove
existence of the fine measure it assumes. This is the finite-dimensional
quantum BV-pushforward theorem, not a new theorem of the repository.

## 5. The available all-orders perturbative continuation

The gauge-anomaly color tensor vanishes for every real adjoint
representation. Indeed `T_a^T=-T_a`, while `{T_b,T_c}` is symmetric, so

$$
\operatorname{tr}(T_a\{T_b,T_c\})
=\operatorname{tr}((T_a\{T_b,T_c\})^T)
=-\operatorname{tr}(T_a\{T_b,T_c\})=0.
$$

The standard algebraic-renormalization theorem of
Maggiore–Piguet–Wolf, with its erratum, combines gauge invariance and
supersymmetry in a single extended Slavnov identity. Its possible
anomaly vanishes at every perturbative order when the one-loop gauge
anomaly does. Apply the pure-adjoint specialization, retaining gauge,
supersymmetry and translation ghosts, but not imposing the anomalous
continuous chiral R symmetry as an exact quantum symmetry.

There is a controlled formal continuation of the smooth joint block:
use the anomaly-free renormalized continuum master functional as input,
renormalize all its source insertions, and perform the perturbative BV
integration with the gapped fine propagators. The resolvent identity

$$
(P+R)^{-1}-P^{-1}=-P^{-1}R(P+R)^{-1}
$$

shows that changing a propagator by the smooth block term changes it by
a smooth kernel. Subgraphs containing this changed line gain short-distance
regularity; subgraphs without it have the original local ultraviolet
counterterms. Thus the block creates no additional primitive ultraviolet
singularity class. Existing continuum renormalization, including
antifield/source renormalization, supplies the ultraviolet subtraction
at each fixed order. The fine gap supplies infrared bounds at that
order. Quantum BV transfer then gives the coarse master identity as a
formal series. This statement relies on the cited perturbative
renormalization theorem; it is not an independent new proof of that theorem.

**Erratum constraint.** In Wess–Zumino gauge, the gauge field and gluino
can have different gauge-dependent wave-function renormalizations, and
the nominally linear supersymmetry source vertices can receive loop
corrections. Equating their anomalous dimensions is not justified.
The erratum explicitly preserves the renormalizability conclusion.

This produces formal quantum amplitudes and Ward identities around the
trivial vacuum. It gives no convergence of the perturbative series, no
nonperturbative continuum measure, no equivalence with the original
compact-link action, and no positive Hilbert-space reconstruction.
The new one-loop computation closes the first ultraviolet accounting
gap in the joint block; it does not close those existence questions.

## Primary references and reproducibility

- D. V. Vassilevich, [hep-th/0306138v3](https://arxiv.org/abs/hep-th/0306138),
  Eq. (4.28), and the Yang–Mills example in §4.2.1.
- N. Maggiore, O. Piguet, S. Wolf,
  [hep-th/9507045v2](https://arxiv.org/pdf/hep-th/9507045),
  §§3.1–3.2 and §5; the April 1996 erratum at the end is essential.
- P. Mnev, [1707.08096](https://arxiv.org/abs/1707.08096), §4.7,
  Theorem 4.87 and Corollary 4.89, for quantum BV pushforward.

Run `python3 -B one_loop_blocking.py`. It retains every independent
curvature coefficient, checks the Clifford and adjoint trace factors,
checks all 27 adjoint anomaly traces, and verifies exact bosonic and
Majorana Gaussian normalization identities.
