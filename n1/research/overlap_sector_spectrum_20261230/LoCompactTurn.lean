import LoPlane

/-!
# The turn of a positive compact support remains positive locally
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LorentzRaw
variable {T : Theory} {W : Type} {P : Words T W} {w : W}

theorem margin (h : IsCompact (P.foot w)) (i : Positive P w) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ P.foot w, a ≤ z.re := by
  by_cases k : (P.foot w).Nonempty
  · obtain ⟨z,hz,e⟩ := h.exists_isMinOn k Complex.continuous_re.continuousOn
    exact ⟨z.re,i _ hz,fun _ h' => e h'⟩
  · exact ⟨1,one_pos,fun z hz => (k ⟨z,hz⟩).elim⟩

theorem compact_turn (m : Motions P) (h : IsCompact (P.foot w)) (i : Positive P w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ → Positive P (P.turn s w) := by
  obtain ⟨a,p,u⟩ := margin h i
  obtain ⟨B,_,b⟩ := m.bounded w
  have c : ContinuousAt (fun s => ‖phase s - 1‖ * B) 0 := by unfold phase;fun_prop
  have j : ‖phase 0 - 1‖ * B < a := by simpa [phase_zero] using p
  obtain ⟨δ,q,e⟩ := Metric.eventually_nhds_iff.mp (c.eventually_lt continuousAt_const j)
  refine ⟨δ,q,?_⟩
  intro s hs x hx
  obtain ⟨z,hz,rfl⟩ := m.turn_foot _ _ hx
  have small : ‖(phase s - 1) * z‖ < a := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (b _ hz).le (norm_nonneg _)).trans_lt
      (e (by simpa [Real.dist_eq] using hs))
  have r := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt small)).1
  rw [sub_mul,one_mul,Complex.sub_re] at r
  linarith [u _ hz]

#print axioms LorentzRaw.margin
#print axioms LorentzRaw.compact_turn
end LorentzRaw
