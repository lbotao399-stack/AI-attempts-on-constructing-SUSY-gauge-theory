import Mathlib

/-! Original trajectory (2): gauge fit from the actual paired-line
density, subtracting its fixed loop and occupied scalar.
One constant u and same clipped classical action. -/
noncomputable section
namespace XuGap.ActualU03GaugeReading948
variable {A:Type*}

def logLine (u β:ℝ) (S loop occ residual:A→ℝ):A→ℝ :=
  fun U=>u-β*S U-loop U-occ U+residual U

theorem exact_gauge_read (G:(A→ℝ)→ₗ[ℝ]ℝ) (S loop occ residual:A→ℝ)
    (u β:ℝ) (hconst:∀ c,G (fun _=>c)=0) (hR:G residual=0)
    (hS:G S≠0) :
    G (-logLine u β S loop occ residual-loop-occ)/G S=β := by
  have e : -logLine u β S loop occ residual-loop-occ =
      -(fun _:A=>u)+β • S-residual := by
    funext x
    simp [logLine]
    ring
  rw [e,map_sub,map_add,map_neg,map_smul,hconst,hR,neg_zero,zero_add,sub_zero,smul_eq_mul]
  exact mul_div_cancel_right₀ β hS

theorem wave_read_cancel (body leg u:ℝ) (h:body≠0) :
    Real.exp u*leg/(Real.exp u*body)=leg/body := by
  field_simp [h,Real.exp_ne_zero]
  ring

end XuGap.ActualU03GaugeReading948
end
#print axioms XuGap.ActualU03GaugeReading948.exact_gauge_read
#print axioms XuGap.ActualU03GaugeReading948.wave_read_cancel
