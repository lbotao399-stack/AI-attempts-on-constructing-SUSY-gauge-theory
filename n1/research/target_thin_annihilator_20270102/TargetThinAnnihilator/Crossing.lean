import TargetThinAnnihilator.DoubleHit
import TargetThinAnnihilator.Ball
import TargetThinAnnihilator.BareKernel

/-! The spatial separation of the slots is a lower bound on the length of every deleted edge. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
variable {α : Type*} (t : α → ℕ) (x : α → Lattice N)
def balls (a : α) := ball (t a) (x a)

def clearance (r : ℕ) (a b : α) : Prop :=
  t a + t b + r ≤ distance (x a) (x b)

theorem across {r : ℕ} {a b : α} (h : clearance t x r a b)
    {i j : Component N} (hi : i ∈ balls t x a) (hj : j ∈ balls t x b) :
    r ≤ distance i.1 j.1 := by
  have h₁ := dist_chain (x a) i.1 (x b)
  have h₂ := dist_chain i.1 j.1 (x b)
  rw [dist_swap j.1 i.1] at h₂
  have ha := mem_ball.mp hi
  have hb := mem_ball.mp hj
  unfold clearance at h
  omega

theorem across_ne {r : ℕ} {a b : α} (hr : 0 < r) (h : clearance t x r a b)
    {i : Component N} (hi : i ∈ balls t x a) (hj : i ∈ balls t x b) : False := by
  have h₁ := across t x h hi hj
  rw [self_dist] at h₁
  exact hr.not_ge h₁

theorem rejected {r : ℕ} (hr : 0 < r) {w : List α} (hw : w.Pairwise (clearance t x r))
    {i j : Component N} (h : 1 < hits (balls t x) i j w) :
    r ≤ distance i.1 j.1 ∧ i ∈ region (balls t x) w ∧ j ∈ region (balls t x) w := by
  obtain ⟨a, ha, b, hb, hab, hi, hj⟩ := double_hit (balls t x) i j w hw h
  simp only [region, List.mem_flatMap]
  rcases hi with hai | haj <;> rcases hj with hbi | hbj
  · exact (across_ne t x hr hab hai hbi).elim
  · exact ⟨across t x hab hai hbj, ⟨a, ha, hai⟩, b, hb, hbj⟩
  · rw [dist_swap]
    exact ⟨across t x hab haj hbi, ⟨b, hb, hbi⟩, a, ha, haj⟩
  · exact (across_ne t x hr hab haj hbj).elim

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.balls
#print axioms TargetThinAnnihilator.clearance
#print axioms TargetThinAnnihilator.across
#print axioms TargetThinAnnihilator.across_ne
#print axioms TargetThinAnnihilator.rejected
