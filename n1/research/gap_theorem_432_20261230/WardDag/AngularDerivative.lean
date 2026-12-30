import GoT.Core
import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N7.** The derivative of the coefficients along a great circle of directions is given by the derivatives of the
two fields, up to a power of `s`, uniformly.
Depends: N6; `ExpansionMotion`, `PointField`, `VacuumValue`, `StaticField`, `RotationCovariance` (proved). `ExpansionMotion` does not see
the constants: use the lemma `GoT.ExpansionMotion.forms` of its proof file, between vacuum vectors.
SYM: `expansion`, `dim_mono`, `der_dim`, `rot_poly`, `dim_finite`.
Source: MG Descent §2, text before (6). Row 13. -/
def Ward.AngularDerivative : Prop := ∀ T : Theory, Core T → ∀ (n m N M : ℕ) (S : T.ShortDistance N M),
  n + 2 ≤ N → m + 2 ≤ M → ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, ∀ P : T.Probe,
  ∃ C δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ s, 0 < s → s ≤ r → ∀ w η : E4, ‖w‖ = 1 → ‖η‖ = 1 → ⟪w, η⟫_ℝ = 0 →
    ∃ d : ℂ, HasDerivAt (fun t => P.on (S.cAt V W s (arc w η t)) (S.dAt V W s (arc w η t))) d 0 ∧
      ‖d - ∑ μ, ((s / 2 * η μ : ℝ) : ℂ) *
        (P.on (S.cAt (T.der μ V) W s w) (S.dAt (T.der μ V) W s w) -
          P.on (S.cAt V (T.der μ W) s w) (S.dAt V (T.der μ W) s w))‖ ≤ C * s ^ δ

end GoT
