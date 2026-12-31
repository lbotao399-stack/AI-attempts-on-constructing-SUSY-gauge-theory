import ChargeLimit.ForceIncident

/-! Exact enumeration of the incident Wilson factors on the doubled torus. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {p : Face N} {U : GaugeField (N*2)}

lemma hit_iff : p ∈ incident e ↔ p.2.1 < p.2.2 ∧ visits p e := by simp [incident]

lemma square_hit (e : Edge (N*2)) (q : Index e) : square e q ∈ incident e := by
  obtain ⟨⟨j,hj⟩,b⟩ := q
  rcases lt_or_gt_of_ne hj with h|h
  · rw [hit_iff]
    cases b <;> simp [visits,square,min_eq_right h.le,max_eq_left h.le,h]
  rw [hit_iff]
  cases b <;> simp [visits,square,min_eq_left h.le,max_eq_right h.le,h]

theorem roster (e : Edge (N*2)) :
    incident e = Finset.univ.image (square e) := by
  ext ⟨x,i,j⟩
  rw [Finset.mem_image]
  constructor
  · rw [hit_iff]
    rintro ⟨(h : i < j),k⟩
    rcases k with k|k|k|k <;> subst e
    · exact ⟨⟨⟨j,h.ne'⟩,false⟩,Finset.mem_univ _,by simp [square,min_eq_left h.le,max_eq_right h.le]⟩
    · exact ⟨⟨⟨i,h.ne⟩,true⟩,Finset.mem_univ _,by simp [square,min_eq_right h.le,max_eq_left h.le]⟩
    · exact ⟨⟨⟨i,h.ne⟩,false⟩,Finset.mem_univ _,by simp [square,min_eq_right h.le,max_eq_left h.le]⟩
    exact ⟨⟨⟨j,h.ne'⟩,true⟩,Finset.mem_univ _,by simp [square,min_eq_left h.le,max_eq_right h.le]⟩
  rintro ⟨q,_,h⟩
  exact h ▸ square_hit e q

theorem six_faces (e : Edge (N*2)) : (incident e).card = 6 := by
  rw [roster,Finset.card_image_of_injective _ (injective e),Finset.card_univ,six]

end ChargeLimit.Force
