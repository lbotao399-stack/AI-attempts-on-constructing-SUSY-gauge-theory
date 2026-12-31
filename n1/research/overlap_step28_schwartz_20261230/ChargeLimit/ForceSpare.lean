import ChargeLimit.ForceProduct

/-! The density with just one cutoff omitted retains every Wilson
exponential. A hit does not enlarge the physical support, term by term. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {p : Face N} {U : GaugeField (N*2)}

variable {c : SU2 → ℝ}

def spare (z : ℂ) (c : SU2 → ℝ) (U : GaugeField (N*2)) (p : Face N) :=
  (∏ q ∈ (faces N).erase p, atom z c (loop q U)) * exponential z (loop p U)

lemma restore (hp : p ∈ faces N) (z : ℂ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :
    spare z c U p * (c (loop p U):ℂ) = density z c U := by
  rw [spare,mul_assoc]
  exact (faces N).prod_erase_mul (fun q => atom z c (loop q U)) hp

lemma restore_norm (hc : IsCutoff c) (hp : p ∈ faces N) (z : ℂ) (U : GaugeField (N*2)) :
    ‖spare z c U p‖ * c (loop p U) = ‖density z c U‖ := by
  rw [← restore hp,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hc.nonneg _)]

lemma hit (r : Bool) (e : Edge (N*2)) (a : Fin 3) (z : ℂ) (c : SU2 → ℝ)
    (U : GaugeField (N*2)) (p : Face N) :
    replacement r e a z c U p = spare z c U p * bracket z c (path r e a U p) := by
  rw [replacement,strike,path_zero,spare,mul_assoc]

lemma convert_spare (c : SU2 → ℝ) (w z : ℂ) (U : GaugeField (N*2)) (p : Face N)
    (h : spare w c U p = 0) : spare z c U p = 0 := by
  have hn (b : ℂ) (q : Face N) : exponential b (loop q U) ≠ 0 := Complex.exp_ne_zero _
  have h0 := (mul_eq_zero.mp h).resolve_right (hn w p)
  obtain ⟨q,hq,k⟩ := Finset.prod_eq_zero_iff.mp h0
  have g := (mul_eq_zero.mp k).resolve_left (hn w q)
  rw [spare,Finset.prod_eq_zero hq (by rw [atom,g,mul_zero]),zero_mul]

theorem support (hc : IsCutoff c) (hp : p ∈ incident e) (r : Bool) (a : Fin 3)
    (w z : ℂ) (h : density w c U = 0) : replacement r e a z c U p = 0 := by
  rw [← restore (on_face hp)] at h
  rcases mul_eq_zero.mp h with h|h
  · rw [hit,convert_spare c w z U p h,zero_mul]
  have hz : c (path r e a U p 0) = 0 := by
    rw [path_zero]
    exact_mod_cast h
  rw [replacement,no_extension hc (moves hp r a U) hz,mul_zero]

end ChargeLimit.Force
