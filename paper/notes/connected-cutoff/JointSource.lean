import OrbitRetained
import FieldAdjoint

/-! # One microscopic Grassmann insertion for the full ordered joint test -/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff
noncomputable section
variable {N : ℕ+} {k : ℕ} (a : ℝ) (Z : Matrix Field Field ℂ)
    (l : Fin k → Field) (f : (Fin k → Space) → ℂ)

def jointSource (U : GaugeField (N*2)) : Grassmann N :=
  ∑ x : Fin k → Lattice N, ((a:ℂ)^(4*k) * f (fun j => position a (x j))) •
    column x l Z U

theorem jointSource_tame : Tame (jointSource (N:=N) a Z l f) :=
  Tame.sum Finset.univ fun x => Tame.smul measurable_const ⟨_,fun _ => le_rfl⟩ (column_tame x l Z)

theorem jointSource_sharp (clip : YM.RG.Clip) (β : ℝ) {t : ℝ}
    (ht : 0 < t) (hs : t ≤ 1/2000) :
    expectation 0 (actionCutoff t β (flowAction clip)) (jointSource (N:=N) a Z l f) =
      latticeCorrelation (N:=N) a 0 (actionCutoff t β (flowAction clip)) Z l f := by
  let F (x : Fin k → Lattice N) (U : GaugeField (N*2)) :=
    ((a:ℂ)^(4*k) * f (fun j => position a (x j))) • column x l Z U
  have hF (x) : Tame (F x) := Tame.smul measurable_const ⟨_,fun _ => le_rfl⟩ (column_tame x l Z)
  let c := actionCutoff t β (flowAction clip)
  have eq : expectation 0 c (jointSource (N:=N) a Z l f) = ∑ x, expectation 0 c (F x) := by
    simp only [expectation,← Finset.sum_div]
    apply congrArg (· / _)
    change (∫ U, ConnectedCutoff.reading 0 c (fun V => ∑ x, F x V) U ∂gaugeMeasure (N*2)) =
      ∑ x, ∫ U, ConnectedCutoff.reading 0 c (F x) U ∂gaugeMeasure (N*2)
    rw [← integral_finsetSum _ (fun x _ =>
      (action_finite (b:=β) (flowAction_smooth clip) ht hs (hF x)).1)]
    simp only [ConnectedCutoff.reading,c,Finset.mul_sum,map_sum]
  refine eq.trans (Finset.sum_congr rfl fun x _ => ?_)
  exact Reflection.expectation_scalar 0 c _ (column x l Z)

end
end Paper.Occupied
