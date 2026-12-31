import ChargeLimit.FastEstimate

/-! A counterterm may diverge. The relevant discretization error is
the error multiplied by its coefficient. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

variable {d j m : ℕ} {K R : ℝ} {f : 𝓢(Points k,ℂ)} {u : Points k}

def defect (k : ℕ) (N : ℕ+) (a : ℝ) (A : ℂ) : 𝓢(Points k,ℂ) →L[ℂ] ℂ :=
  A • (grid k N a - integrate k)

lemma defect_apply (N : ℕ+) (a : ℝ) (A : ℂ) (f : 𝓢(Points k,ℂ)) :
    defect k N a A f = A * (quadrature N a f - ∫ x, f x) := by
  rw [defect,_root_.smul_apply,_root_.sub_apply,grid_apply,integrate_apply,
    smul_eq_mul]

theorem error_le {T : ℝ} (A : ℂ) (ha : 0 < a) (ha' : a ≤ 1)
    (hK : Controls (degree k+j) m f K) (hT : 0 ≤ T)
    (ht : Tail N a j f (2*m) T) :
    ‖defect k N a A f‖ ≤ ‖A‖ * (a^m+T) * (factor k j m 0 * K * mass k) := by
  have he := high_order (N:=N) ha ha' (u:=(0:Points k)) (R:=0) norm_zero.le hK hT
    (by simpa only [zero_add] using ht)
  have hz : offset N a f 0 = quadrature N a f := by simp [offset]
  rw [hz] at he
  rw [defect_apply,norm_mul]
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg A)).trans_eq (by ring)

end ChargeLimit.Cubes
