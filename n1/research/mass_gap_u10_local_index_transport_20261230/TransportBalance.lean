import XuGap.TransportCommutator

/-! The exact localized six-row identity, including the nonlinear defect. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {ν : Type*} [Fintype ν]


def rowExcess (T : Matrix ι κ ℝ) (N : Matrix ν κ ℝ) (u : ι → ℝ)
    (v e : κ → ℝ) (w : ι → ℝ) (s : κ → ℝ) (t : ν → ℝ) :=
  -(u ⬝ᵥ taper w (T *ᵥ v)) + (T *ᵥ v) ⬝ᵥ taper w (T *ᵥ v) / 2 +
    taper s v ⬝ᵥ e - taper s v ⬝ᵥ v / 2 +
    taper s v ⬝ᵥ ((Tᵀ *ᵥ u) - e) +
    (N *ᵥ v) ⬝ᵥ taper t (N *ᵥ v) / 2 +
    taper s v ⬝ᵥ (v - Tᵀ *ᵥ (T *ᵥ v) - Nᵀ *ᵥ (N *ᵥ v)) / 2

theorem localized_identity (T : Matrix ι κ ℝ) (N : Matrix ν κ ℝ)
    (u : ι → ℝ) (v e : κ → ℝ) (w : ι → ℝ) (s : κ → ℝ) (t : ν → ℝ) :
    rowExcess T N u v e w s t =
      -(u ⬝ᵥ commute T w s v) + (T *ᵥ v) ⬝ᵥ commute T w s v / 2 +
      (N *ᵥ v) ⬝ᵥ commute N t s v / 2 := by
  simp only [rowExcess, commute, dotProduct_sub, ← pairing]
  rw [dotProduct_comm u (T *ᵥ taper s v),
      dotProduct_comm (T *ᵥ v) (T *ᵥ taper s v),
      dotProduct_comm (N *ᵥ v) (N *ᵥ taper s v)]
  ring

omit [Fintype ι] in
theorem commute_const (T : Matrix ι κ ℝ) (v : κ → ℝ) (c : ℝ) :
    commute T (fun _ => c) (fun _ => c) v = 0 := by
  ext i
  simp [commute_entry]

theorem constant_taper (T : Matrix ι κ ℝ) (N : Matrix ν κ ℝ) (u : ι → ℝ)
    (v e : κ → ℝ) (c : ℝ) :
    rowExcess T N u v e (fun _ => c) (fun _ => c) (fun _ => c) = 0 := by
  rw [localized_identity]
  simp [commute_const]

#print axioms XuGap.LocalIndex.rowExcess
#print axioms XuGap.LocalIndex.localized_identity
#print axioms XuGap.LocalIndex.commute_const
#print axioms XuGap.LocalIndex.constant_taper

end XuGap.LocalIndex
end
