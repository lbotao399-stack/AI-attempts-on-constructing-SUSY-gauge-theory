import TargetStressDecay.Weak
import TargetStressDecay.Split

/-! Only the annular inverse derivative estimates are required, each with its own scale. The point limit can be weak. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Op" => H →L[ℂ] H

theorem series_bound {Y : ℕ → Op} {T : Op} {C A : ℝ} (a : 0 ≤ A) (c : 0 ≤ C)
    (w : Weak atTop Y T) (h : ‖Y 0‖ ≤ A)
    (d : ∀ j, ‖Y (j+1) - Y j‖ ≤ C / 2^j) :
    ‖T‖ ≤ A + 2*C := by
  have p : 0 ≤ (1/2:ℝ) := by norm_num
  have q : (1/2:ℝ) < 1 := by norm_num
  have y : ∀ j, ‖Y (j+1)-Y j‖ ≤ C * (1/2:ℝ)^j := fun j =>
    (d j).trans_eq (by rw [div_pow, one_pow, mul_one_div])
  apply weak_bound (by positivity) w
  refine Eventually.of_forall fun n => (partial_bound h y
    ((summable_geometric_of_lt_one p q).mul_left C) n).trans_eq ?_
  rw [tsum_mul_left,tsum_geometric_of_lt_one p q]
  ring

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def Resolution (T : ι → ℝ → Op) (G : ℝ → ℝ) (a b e : ℝ) : Prop :=
  ∀ E, 0 < E → E ≤ e → ∀ t, 0 < t → t ≤ E → ∀ i, ∃ Y : ℕ → Op,
    Weak atTop Y (T i E) ∧
    ‖Y 0‖ ≤ a * (E^3 * Real.sqrt E * t * Real.sqrt t) ∧
    ∀ j, ‖Y (j+1) - Y j‖ ≤ b * G E / (2^j * t)

theorem resolve {T : ι → ℝ → Op} {G : ℝ → ℝ} {a b e : ℝ}
    (u : 0 ≤ a) (v : 0 ≤ b) (g : ∀ E, 0 < E → 0 ≤ G E)
    (h : Resolution T G a b e) : Split (height T) G (max a (2*b)) e := by
  apply split_of_bounds (F := fun E => 2*b*G E)
    (U := fun E t => a * (E^3 * Real.sqrt E * t * Real.sqrt t)) g
    (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
  intro E p q t r s
  apply height_le
  intro i
  obtain ⟨Y,z,h₀,d⟩ := h E p q t r s i
  have f := g E p
  rw [show 2*b*G E/t = 2 * (b*G E/t) by ring]
  exact series_bound (by positivity) (by positivity) z h₀
    (fun j => (d j).trans_eq (by field_simp))

end
end TargetStressDecay

#print axioms TargetStressDecay.series_bound
#print axioms TargetStressDecay.Resolution
#print axioms TargetStressDecay.resolve
