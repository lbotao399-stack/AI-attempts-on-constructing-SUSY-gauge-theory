import ChargeLimit.ForcePoint

/-! One sum over six incident plaquettes. The estimate keeps a full
copy of the unmodified density and retains all other cutoffs in the second copy. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {p : Face N} {U : GaugeField (N*2)}

variable {c : SU2 → ℝ}

def envelope (e : Edge (N*2)) (z : ℂ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :=
  ∑ p ∈ incident e, ‖spare z c U p‖

def costSq (K : Collar c) (z : ℂ) := 12 * ((‖z‖/1000)^2+12) * K.C

lemma costSq_pos (K : Collar c) (z : ℂ) : 0 < costSq K z := by
  have := K.pos
  unfold costSq
  positivity

lemma envelope_nonneg (e : Edge (N*2)) (z : ℂ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :
    0 ≤ envelope e z c U := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem full (K : Collar c) (r : Bool) (e : Edge (N*2)) (a : Fin 3)
    (z : ℂ) (U : GaugeField (N*2)) :
    ‖force r e a z c U‖ ^ 2 ≤
      ‖density z c U‖ * (costSq K z * envelope e z c U) := by
  let H := replacement r e a z c U
  have l : (∑ p ∈ incident e, ‖H p‖)^2 ≤
      ((incident e).card:ℝ) * ∑ p ∈ incident e, ‖H p‖^2 :=
    sq_sum_le_card_mul_sum_sq
  rw [six_faces,Nat.cast_ofNat] at l
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (incident e) H) 2).trans
  apply l.trans
  have h := Finset.sum_le_sum (s:=incident e) (fun p hp => capped_cost K hp r a z U)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 6)).trans ?_
  simp only [← Finset.mul_sum,costSq,envelope]
  ring_nf
  exact le_rfl

theorem localized (K : Collar c) (r : Bool) (e : Edge (N*2)) (a : Fin 3)
    (z : ℂ) (U : GaugeField (N*2)) {d : ℝ}
    (h : ∀ p ∈ incident e, chord (loop p U) ≤ d) :
    ‖force r e a z c U‖ ≤ (‖z‖+2)*K.C*d * envelope e z c U := by
  rw [force,envelope,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  refine (small_field K hp r a z U).trans ?_
  rw [mul_comm ‖spare z c U p‖]
  have hc := K.pos
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h p hp) (by positivity)) (norm_nonneg _)

end ChargeLimit.Force
