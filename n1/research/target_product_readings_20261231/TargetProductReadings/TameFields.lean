import TargetProductReadings.TameList
import Paper.Wilson

/-! Bounded measurable coefficients for every target field, mixing and ordered product. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {N : ℕ+} {c : SU2 → ℝ} {k : ℕ}

open scoped Matrix.Norms.L2Operator

theorem strength_continuous (x : Lattice N) (ρ σ : Fin 4) (a : Fin 3) :
    Continuous (fun U : GaugeField (N*2) => fieldStrength U x ρ σ a) := by
  unfold fieldStrength
  exact (Continuous.matrix_trace (continuous_const.mul
    (continuous_subtype_val.comp (plaquette_continuous (fineSite x) ρ σ)))).div_const _

theorem tame_field (x : Lattice N) (l : Paper.Field) :
    Tame (fun U : GaugeField (N*2) => latticeField x U l) := by
  cases l with
  | bilinear u =>
    simp only [latticeField]
    exact tame_const _
  | strength ρ σ α =>
    simp only [latticeField]
    refine Tame.sum _ (f := fun a U => fieldStrength U x ρ σ a • gluino (x,α,a)) fun a => ?_
    have h := strength_continuous x ρ σ a
    exact Tame.smul h.measurable (continuous_bounded h) (tame_const _)

theorem tame_marked (Z : Matrix Paper.Field Paper.Field ℂ) (l : Paper.Field)
    (x : Lattice N) : Tame (marked Z l x) :=
  Tame.sum _ (f := fun m U => Z l m • latticeField x U m) fun m =>
    tame_scale (tame_field x m) (Z l m)

theorem tame_word (Z : Matrix Paper.Field Paper.Field ℂ) (l : Fin k → Paper.Field)
    (x : Fin k → Lattice N) : Tame (rawWord Z l x) :=
  tame_product (fun i => marked Z (l i) (x i)) fun i => tame_marked Z (l i) (x i)

theorem tame_insertions (a : ℝ) (Z : Matrix Paper.Field Paper.Field ℂ)
    (l : Fin k → Paper.Field) (f : Fin k → Space → ℂ) :
    Tame (insertions (N := N) a Z l f) := by
  apply tame_product (fun i => smear (N := N) a Z (l i) (f i))
  intro i
  exact Tame.sum _ (f := fun x U => ((a:ℂ)^4 * f i (position a x)) • marked Z (l i) x U)
    (fun _ => tame_scale (tame_marked _ _ _) _)

end
end TargetReconstruction.UniformOrder
