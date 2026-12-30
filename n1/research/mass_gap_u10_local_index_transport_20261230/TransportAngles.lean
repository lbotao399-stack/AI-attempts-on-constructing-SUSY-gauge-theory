import XuGap.TransportIntegers

/-! A number of phase samples that depends only on the coarse bound. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000


def tones (J : ℕ) := 8*(2*J+1)+1

def floorMass (J : ℕ) := 1 / (8*(2*(J:ℝ)+1))

def spacing (J : ℕ) := Real.pi / (2*(tones J:ℝ))

theorem tones_pos (J : ℕ) : 0 < tones J := Nat.succ_pos _

theorem floor_pos (J : ℕ) : 0 < floorMass J := by
  unfold floorMass
  positivity

theorem floor_small (J : ℕ) : floorMass J ≤ 1 := by
  unfold floorMass
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) J]

theorem spacing_pos (J : ℕ) : 0 < spacing J := by
  have := tones_pos J
  unfold spacing
  positivity

theorem arc_limit (J : ℕ) : 2*(tones J:ℝ)*spacing J ≤ Real.pi := by
  have := tones_pos J
  unfold spacing
  rw [mul_div_cancel₀ _ (by positivity)]

theorem atom_margin (J : ℕ) :
    ((segment J).card:ℝ) * (floorMass J + 1/(tones J:ℝ)) < 1/2 := by
  rw [segment_size]
  unfold floorMass tones
  push_cast
  have hp : 0 < 2*(J:ℝ)+1 := by positivity
  have hq : (1:ℝ)/(8*(2*(J:ℝ)+1)+1) ≤ 1/(8*(2*(J:ℝ)+1)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  calc
    _ ≤ (2*(J:ℝ)+1) * (1/(8*(2*(J:ℝ)+1)) + 1/(8*(2*(J:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hq) hp.le
    _ = 1/4 := by field_simp; ring
    _ < 1/2 := by norm_num

#print axioms XuGap.LocalIndex.tones
#print axioms XuGap.LocalIndex.floorMass
#print axioms XuGap.LocalIndex.spacing
#print axioms XuGap.LocalIndex.tones_pos
#print axioms XuGap.LocalIndex.floor_pos
#print axioms XuGap.LocalIndex.floor_small
#print axioms XuGap.LocalIndex.spacing_pos
#print axioms XuGap.LocalIndex.arc_limit
#print axioms XuGap.LocalIndex.atom_margin

end XuGap.LocalIndex
end
