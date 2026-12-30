# Uniform translated product bounds imply the actual localized joint control

Renko6626, native Dot; no Codex, no remote writes and no score change.
Source checkpoint 81802336ff39a567901c59a19f42c37f84209a6f,
overlap_schedule_limits_dec26.md blob 6cb1cb6755310124994ad9b99596bf95b2c66336,
§5 and equation (11). The written estimate is uniform over independently
translated boxes, not merely a common translate of the whole configuration.
It describes the **original scalar-subtracted source**. This packet does
not claim the bound itself, nor that it automatically holds for the newly
corrected source. It derives the required actual joint bound for whichever
actual ordered product source satisfies this physical estimate.

The independent support centers v_j can be anything in R^4. Fix side-16
one-position boxes, i.e. |x_mu - v_j_mu| <= 8 for every physical coordinate.
The local product estimate is indexed only by the finite arity and label
array, with uniform order m and nonnegative constant C; coefficient F is
the actual List Letter source. ProfileLinear and SourceLocalBounds are
the previous real multilinearity and compact support-local hypotheses,
not a presumed joint hierarchy.

## Result and proof chain

* TranslatedModes: pull each actual physical factor through the literal
  scaled four-coordinate map at scale 1/16 and translate by its own
  center. The flat full unit cube maps to the radius-8 physical box.
  The actual unweighted jet is invariant under translations, and dilation
  costs only a fixed finite-order operator-norm factor. Thus every
  W_v (the moved multilinear map) has the same boxProductBound.
  The existing Step16 mode estimates yield one uniform bound on the
  existing boxKernel Fourier series with joint derivative order
  k*m+4*k+2. All absolute summands have a common summable majorant.
* TranslatedJoint: the joint affine pullback centers each position
  independently. The exact mode factorization survives translation,
  the larger support box remains compact, and the derivative seminorm
  incurs only the fixed inverse-scale cost. The actual Step16 partition
  bump localize(k,n,f) has support in the radius-2 box around its actual
  translationCenter; after centering and scaling this lies strictly
  inside the middle-half unit cube.
* UniformLocalized: first identify the already constructed actual
  compactKernel on those localized tests with the centered local Fourier
  series. This uses its true product matching, linearity, Fourier partial
  convergence, and one local bound on the individual translated compact
  box. That box-dependent bound is used only for identifying the same
  value, not deriving uniform quantitative constants. Then apply the
  common mode bound and centering jet estimate. All translates share
  one order and constant (arity zero handled separately).
  uniformControl constructs the exact UniformCompactControl required by
  prior realizedData. uniformHierarchy is the actual resulting continuous
  Schwartz hierarchy, and uniformHierarchy_word proves exact agreement
  on every compact tagged product word.

Neither translation invariance of F nor a uniform joint estimate was
assumed. This does not prove original physical estimates, contact source
bounds, corrected-source covariance/PSD, or full end-to-end formalization.
The separately locked prior FullCorrectionReceiver may consume this
uniformControl when its genuinely corrected source satisfies the same
physical product bound. A subsequent algebraic transfer of the original
uniform estimate through the connected log and average correction is
still needed to eliminate that corrected-source premise.

## Replay and provenance

Owner Lean 4.32.0, mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.
Same locked joint-source-realization, joint-density-port and
source-jet-modulus packages, actual prior Step16 Partition/Fourier and
TorusReconstruction. Exact locks checked by replay.sh; no new dependencies,
no downloaded/build-wide toolchain. The direct dependency pins include
the same header-only rebinding of FourierCoefficients to the owner
LatticeWeight. Independent review should replay the source lock, inspect
the arity-zero and support/label interfaces, and check that uniformity
does not use compact-box-specific constants. Fraction checks are only
finite geometry/scale mutation guards, not physical estimates.
