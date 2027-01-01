import GoT.Core
import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N12, (A2).** `∂_η U_μ = ∂_μ V + Q_1 Z'_μ` along each great circle of directions, up to a power of `s`, uniformly.
Integration against polynomial tests on `S³` gives the relation of words; its exact form for test functions
follows by the compiled `ExactTests.motion`.
Depends: N5, N7, N10. SYM: through them.
Source: MG Descent (4), (6). Row 13 (`AngularMotion`). -/
def Ward.AngularDescent : Prop := ∀ T : Theory, Core T → ∀ (N M : ℕ) (S : T.ShortDistance N M), 10 ≤ N → 10 ≤ M →
  ∀ b, T.IsPrimitive b → ∀ (μ : Fin 4) (P : T.Probe),
  ∃ C δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ s, 0 < s → s ≤ r → ∀ w η : E4, ‖w‖ = 1 → ‖η‖ = 1 → ⟪w, η⟫_ℝ = 0 →
    ∃ d : ℂ, HasDerivAt (fun t => P.on (Theory.uC S μ s (arc w η t)) (Theory.uD S μ s (arc w η t))) d 0 ∧
      ‖d - P.ev (T.der μ (Theory.vD S s w η) + T.δ 0 (Theory.zD S b μ s w η))‖ ≤ C * s ^ δ

end GoT
