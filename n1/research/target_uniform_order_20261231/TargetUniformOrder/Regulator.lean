import TargetUniformOrder.Read
import TargetUniformOrder.Orders

/-! One finite regulator and the absolute coefficient sum of its unmodified lattice functional. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

structure Regulator where
  size : ℕ+
  mesh : ℝ
  beta : ℝ
  Z : Matrix Paper.Field Paper.Field ℂ
  positive : 0 < mesh
  blocks : ∀ i j, ¬ (i.fermionic ↔ j.fermionic) → Z i j = 0

variable {k : ℕ} (R : Regulator) (c : SU2 → ℝ) (l : Fin k → Paper.Field)

def Regulator.form : TestSpace (Sites k) →ₗ[ℂ] ℂ :=
  latticeForm c (fun _ _ => R.size) (fun _ _ => R.mesh) (fun _ _ => R.beta)
    (fun _ _ => R.Z) l 0 0

theorem Regulator.literal (f : TestSpace (Sites k)) :
    R.form c l f = latticeCorrelation (N := R.size) R.mesh R.beta c R.Z l f := rfl

def Regulator.variation : ℝ :=
  ∑ x, ‖amplitude R.size R.mesh R.beta c R.Z l x‖

theorem Regulator.nonneg : 0 ≤ R.variation c l :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem Regulator.domination (f : TestSpace (Sites k)) :
    ‖R.form c l f‖ ≤ R.variation c l * gauge {(0,0)} f := by
  let x : (Fin k → Lattice R.size) → Sites k := site R.size R.mesh
  let w := amplitude R.size R.mesh R.beta c R.Z l
  have he : R.form c l f = ∑ i, w i * f (x i) := by
    rw [Regulator.literal]
    unfold latticeCorrelation w x amplitude site
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,Regulator.variation,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((SchwartzMap.norm_le_seminorm ℂ f (x i)).trans
    (lower (Finset.mem_singleton_self _) f)) (norm_nonneg _)

def Regulator.capacity : ℕ := ⌈R.variation c l⌉₊

theorem Regulator.cap (f : TestSpace (Sites k)) :
    ‖R.form c l f‖ ≤ (R.capacity c l : ℝ) * gauge {(0,0)} f :=
  (R.domination c l f).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (apply_nonneg _ _))

theorem Regulator.cost_nonneg : 0 ≤ (R.capacity c l : ℝ) :=
  Nat.cast_nonneg _

end
end TargetReconstruction.UniformOrder
