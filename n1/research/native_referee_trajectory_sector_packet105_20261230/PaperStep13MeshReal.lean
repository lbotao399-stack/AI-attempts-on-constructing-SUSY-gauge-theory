import PaperStep13MeshCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
namespace Paper.Step13Mesh
noncomputable section
/-- At terminal side n=Q*m the actual spin wave q=π h/n
lies in one prescribed positive short reading interval. -/
theorem spin_frequency_bounds (Q m : ℕ) (hQ : 0<Q) (hm : 2≤m) :
    Real.pi/(2*(Q:ℝ)) ≤ Real.pi*(oddRead m:ℝ)/(Q*m:ℕ) ∧
    Real.pi*(oddRead m:ℝ)/(Q*m:ℕ) ≤ Real.pi/(Q:ℝ) := by
  obtain ⟨_,h1,h2⟩:=oddRead_bounds m hm
  have hQr : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hmr : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have h1r : (oddRead m:ℝ)≤(m:ℝ) := by exact_mod_cast h1
  have h2r : (m:ℝ)≤2*(oddRead m:ℝ) := by exact_mod_cast h2
  push_cast
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hQr.le)
      (sub_nonneg.mpr h2r)]
  · rw [div_le_div_iff₀ (by positivity) hQr]
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hQr.le)
      (sub_nonneg.mpr h1r)]

theorem frequency_same_all_scales (Q m L s : ℕ)
    (hQ : 0<Q) (hm : 2≤m) (hL : 0<L) :
    Real.pi*(oddRead m*L^s:ℕ)/((Q*m)*L^s:ℕ)=
      Real.pi*(oddRead m:ℝ)/(Q*m:ℕ) := by
  have hQ' : (Q:ℝ)≠0 := by exact_mod_cast hQ.ne'
  have hm' : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
  have hL' : (L:ℝ)≠0 := by exact_mod_cast hL.ne'
  push_cast
  field_simp [hQ',hm',hL']

end
end Paper.Step13Mesh
#print axioms Paper.Step13Mesh.spin_frequency_bounds
#print axioms Paper.Step13Mesh.frequency_same_all_scales
