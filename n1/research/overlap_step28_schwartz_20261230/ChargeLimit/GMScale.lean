import ChargeLimit.GMFields
import ChargeLimit.GMTaylor

/-! Rescale the true finite external difference and zero-momentum Taylor coefficient using the same radius. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.MeshLimit

open Annulus (axis index cell boxes)
open Screening (mesh mesh_pos)
open FiniteDet (momentum corner)
variable {i j : Fin 4} {r s t l h g μ L C D δ : ℝ} {x y u v w : Space}
  {p : Base} {N : ℕ+} {k : Lattice N}
open FiniteScreen (center period_pos real_top mesh_limit eventually_four)
variable {m R : ℝ}

def change (hr : 0 < r) (m h : ℝ) : Change :=
  ⟨h*r,m/r,h,m,r,hr.ne',rfl,by rw [← mul_pow,mul_div_cancel₀ _ hr.ne']⟩

lemma c_scale (hr : 0 < r) (i j : Fin 4) (m h : ℝ) (x : Space) :
    coefficient i j h m x =
      coefficient i j (h*r) (m/r) (r⁻¹ • x) / r^4 := by
  have ht := (change hr m h).coefficient i j (r⁻¹ • x)
  simp only [change,smul_inv_smul₀ hr.ne'] at ht
  exact ht

lemma v_scale (hr : 0 < r) (i j : Fin 4) (m h : ℝ) (x : Space) :
    value i j m h x =
      (r⁻¹)^2 * Screening.even (total i j (h*r) (m/r) (r⁻¹ • x)) (r⁻¹) := by
  have ht (s : ℝ) := (change hr m h).total_eq i j (r⁻¹ • x) s
  simp only [change,smul_inv_smul₀ hr.ne'] at ht
  have h₁ := ht r⁻¹
  have h₂ := ht (-r⁻¹)
  have h₃ := ht 0
  rw [mul_inv_cancel₀ hr.ne'] at h₁
  rw [mul_neg,mul_inv_cancel₀ hr.ne'] at h₂
  rw [mul_zero] at h₃
  rw [value,Screening.even,Screening.even,h₁,h₂,h₃]
  ring

lemma Control.scaled (hc : Control i j δ C) (hr : 0 < r) (ht : r⁻¹ ≤ δ)
    (hp : (h*r,m/r,r⁻¹ • x) ∈ strip) :
    |value i j m h x - coefficient i j h m x| ≤ C/r^5 := by
  have hh := mul_le_mul_of_nonneg_left (hc.taylor hp (inv_pos.mpr hr).le ht) (sq_nonneg r⁻¹)
  rw [v_scale hr,c_scale hr,show ∀ a b : ℝ,
    |(r⁻¹)^2*a - b/r^4| = (r⁻¹)^2*|a-b*(r⁻¹)^2| by
      intro a b
      rw [show (r⁻¹)^2*a - b/r^4 = (r⁻¹)^2*(a-b*(r⁻¹)^2) by field_simp,
        abs_mul,abs_of_nonneg (sq_nonneg _)]]
  exact hh.trans_eq (by field_simp)

end ChargeLimit.VectorLoop.MeshLimit
