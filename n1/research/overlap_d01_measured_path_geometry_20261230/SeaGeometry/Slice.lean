import SeaGeometry.Regroup

/-! Every interval of bond positions, including intervals crossing joins or read backwards, yields a literal middle transport. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {n : ℕ} [NeZero n]
variable {x y z u v : Site n}

theorem cut_at (p : Walk x y) (m : ℕ) (hm : m ≤ steps p) :
    ∃ u, ∃ a : Walk x u, ∃ b : Walk u y, steps a = m ∧ Same p (.join a b) := by
  induction p generalizing m with
  | idle w =>
    rw [steps] at hm
    exact ⟨w,.idle w,.idle w,(Nat.eq_zero_of_le_zero hm).symm,cut_left _⟩
  | edge w μ =>
    rw [steps] at hm
    rcases Nat.eq_zero_or_pos m with h|h
    · exact ⟨w,.idle w,.edge w μ,h.symm,cut_left _⟩
    · exact ⟨_,.edge w μ,.idle _,by rw [steps]; omega,cut_right _⟩
  | rev p ih =>
    rw [steps] at hm
    obtain ⟨w,a,b,ha,h⟩ := ih (steps p - m) (Nat.sub_le _ _)
    refine ⟨w,.rev b,.rev a,?_,cut_reverse h⟩
    have he := h.size
    simp only [steps] at he ⊢
    omega
  | join p q ih jh =>
    rw [steps] at hm
    by_cases h : m ≤ steps p
    · obtain ⟨w,a,b,ha,he⟩ := ih m h
      exact ⟨w,a,.join b q,ha,cut_before he q⟩
    · obtain ⟨w,a,b,ha,he⟩ := jh (m-steps p) (by omega)
      exact ⟨w,.join p a,b,by rw [steps]; omega,cut_after p he⟩

theorem interval (p : Walk x y) (d r : ℕ) (h : d+r ≤ steps p) :
    ∃ u v, ∃ a : Walk x u, ∃ b : Walk u v, ∃ c : Walk v y,
      steps b = d ∧ steps c = r ∧ Same p (.join a (.join b c)) := by
  obtain ⟨s,a,t,ha,h₁⟩ := cut_at p (steps p - (d+r)) (Nat.sub_le _ _)
  have h₁' := h₁.size
  rw [steps] at h₁'
  obtain ⟨w,b,c,hb,h₂⟩ := cut_at t d (by omega)
  have h₂' := h₂.size
  rw [steps] at h₂'
  exact ⟨s,w,a,b,c,hb,by omega,cut_concat h₁ h₂⟩

#print axioms XuGap.SeaGeometry.cut_at
#print axioms XuGap.SeaGeometry.interval

end XuGap.SeaGeometry
