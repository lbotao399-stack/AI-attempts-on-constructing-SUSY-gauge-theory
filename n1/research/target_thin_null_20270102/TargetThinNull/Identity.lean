import TargetThinNull.Right
import TargetThinNull.Residual

/-! The field equation may have an arbitrarily large scalar. At a fixed gauge field the same scalar is used before and after multiplication on the right. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open MeasureTheory
variable {k : ℕ+} {c : SU2 → ℝ} {β₀ : ℝ}

theorem remove (hc : IsCutoff c) (β₀ : ℝ) {A B : Observable k}
    (a : Tame A) (b : Tame B) :
    latticeIntegral β₀ c (A - B) = latticeIntegral β₀ c A - latticeIntegral β₀ c B := by
  rw [show A - B = A + (-1 : ℂ) • B by simp [sub_eq_add_neg],
    add hc β₀ a (constant_multiple _ b), scale_raw,neg_one_mul,sub_eq_add_neg]

theorem tame_difference {A B : Observable k} (a : Tame A) (b : Tame B) :
    Tame (A - B) := by
  rw [show A - B = A + (-1 : ℂ) • B by simp [sub_eq_add_neg]]
  exact a.add (constant_multiple (-1) b)

theorem literal (hc : IsCutoff c) (β₀ : ℝ) {A R G W : Observable k} {s : ℂ}
    (r : Tame R) (g : Tame G) (w : Tame W)
    (e : A = R - G - s • (1 : Observable k)) :
    latticeIntegral β₀ c (A * W) - (-s) * latticeIntegral β₀ c W =
      latticeIntegral β₀ c (R * W) - latticeIntegral β₀ c (G * W) := by
  have rw₁ : Tame (R * W) := r.mul w
  have gw₁ : Tame (G * W) := g.mul w
  rw [e,sub_mul,sub_mul,smul_mul_assoc,one_mul,
    remove hc β₀ (tame_difference rw₁ gw₁) (constant_multiple s w),
    remove hc β₀ rw₁ gw₁,scale_raw]
  ring

end
end TargetThinNull

#print axioms TargetThinNull.remove
#print axioms TargetThinNull.tame_difference
#print axioms TargetThinNull.literal
