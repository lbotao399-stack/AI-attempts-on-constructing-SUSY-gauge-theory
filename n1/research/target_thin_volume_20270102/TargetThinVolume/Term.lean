import TargetThinVolume.Cover

/-! Weight a term only after extracting the exact coefficient. The bound ignores the sign of a contributing term. Zero terms impose no artificial partition condition. -/

namespace TargetThinVolume
noncomputable section
open Finset
open scoped BigOperators
variable {k : ℕ} {w M ρ : ℝ} {s t : Finset (Fin k)}
variable {C I : Type} [Fintype C] {m : ℕ} {r : ℝ} {d : Finset (Fin k) → ℝ}
  {G : I → C → Finset (Fin k)} {F : I → C → Finset (Fin m)}
  {A S : Finset I}
variable {α : I → ℝ} {z : Finset I → ℂ} {U b : ℝ}
theorem positive_cost (p : 0 ≤ ρ) (b : 0 ≤ r) (z : 1 ≤ M) (i : I) :
    0 ≤ cost d ρ r M G F i := by
  have x : 0 < M := zero_lt_one.trans_le z
  exact prod_nonneg fun c _ => by unfold weight; positivity

theorem term (h : ready d w) (p : 0 ≤ ρ) (b : 0 ≤ r) (e : 1 ≤ M)
    (a : ∀ i ∈ S, 0 ≤ α i) (u : 0 ≤ U)
    (l : z S ≠ 0 → exactCover S G ∧ exactCover S F ∧
      ‖z S‖ ≤ U * ∏ i ∈ S, α i) :
    ‖z S‖ * base k m w ρ r M ^ Fintype.card C ≤
      U * ∏ i ∈ S, (α i * cost d ρ r M G F i) := by
  rw [prod_mul_distrib,← mul_assoc]
  have pc := prod_nonneg (fun i (_ : i ∈ S) => positive_cost
    (d := d) (G := G) (F := F) p b e i)
  have pa := mul_nonneg u (prod_nonneg a)
  by_cases hz : z S = 0
  · simpa only [hz,norm_zero,zero_mul] using mul_nonneg pa pc
  obtain ⟨g,f,y⟩ := l hz
  exact (mul_le_mul_of_nonneg_left (cover_bound h p b e g f) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right y pc)

end
end TargetThinVolume

#print axioms TargetThinVolume.positive_cost
#print axioms TargetThinVolume.term
