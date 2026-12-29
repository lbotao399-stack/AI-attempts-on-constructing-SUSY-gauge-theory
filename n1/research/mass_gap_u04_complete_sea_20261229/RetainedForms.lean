import XuGap.RetainedBorel
import XuGap.CrossedEvaluation
import XuGap.CompleteProduct

/-!
# Random exterior arguments tested by their fixed linear readings

Only scalar measurability is needed. No topology or measurable
instance on the exterior algebra enters this calculation.
-/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {Ω I : Type} [MeasurableSpace Ω]

def LimitedKet (W : Ω → Ket I) := ∀ a, Limited (fun w => W w a)

def Tame (a : Ω → Bra I) :=
  ∀ (W : Ω → Ket I), LimitedKet W → Limited (fun w => W w (a w))

theorem tame_fixed (a : Bra I) : Tame (fun _ : Ω => a) := fun _ h => h _

variable {a b : Ω → Bra I}

theorem Tame.plus (ha : Tame a) (hb : Tame b) : Tame (fun w => a w + b w) := by
  intro W hw
  simp only [map_add]
  exact (ha W hw).plus (hb W hw)

theorem Tame.scale (ha : Tame a) {f : Ω → ℂ} (hf : Limited f) :
    Tame (fun w => f w • a w) := by
  intro W hw
  simp only [map_smul,smul_eq_mul]
  exact hf.times (ha W hw)

theorem Tame.act (ha : Tame a) (L : Acting I) : Tame (fun w => L (a w)) :=
  fun W hw => ha (fun w => (W w).comp L) (fun y => hw (L y))

variable [Fintype I] [DecidableEq I] (A : Test I →ₗ[ℂ] Acting I)

theorem evaluated_sum (W : Ket I) (f : Test I) (v : Bra I) :
    W (A f v) = ∑ i, f i * W (A (unitRow i) v) := by
  calc
    _ = W (A (∑ i, f i • unitRow i) v) := by rw [unit_expand]
    _ = _ := by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

omit [DecidableEq I] in
theorem Tame.vary (ha : Tame a) {f : Ω → Test I}
    (hf : ∀ i, Limited (fun w => f w i)) :
    Tame (fun w => A (f w) (a w)) := by
  classical
  intro W hw
  conv => arg 1; ext w; rw [evaluated_sum]
  exact limited_sum _ _ (fun i => (hf i).times (ha.act (A (unitRow i)) W hw))

#print axioms XuGap.OriginalMeasure.Occupied.Mass.LimitedKet
#print axioms XuGap.OriginalMeasure.Occupied.Mass.Tame
#print axioms XuGap.OriginalMeasure.Occupied.Mass.tame_fixed
#print axioms XuGap.OriginalMeasure.Occupied.Mass.Tame.plus
#print axioms XuGap.OriginalMeasure.Occupied.Mass.Tame.scale
#print axioms XuGap.OriginalMeasure.Occupied.Mass.Tame.act
#print axioms XuGap.OriginalMeasure.Occupied.Mass.evaluated_sum
#print axioms XuGap.OriginalMeasure.Occupied.Mass.Tame.vary

end XuGap.OriginalMeasure.Occupied.Mass
