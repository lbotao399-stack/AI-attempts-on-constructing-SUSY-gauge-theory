import ChargedWave.Capped
import ChargedWave.Realize

/-! A diagonal positive real form. Its ordered mixed entry vanishes, yet its transported sum has constant response. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

def exampleForm (m : ℕ) : Plane →ₗ[ℂ] Plane →ₗ[ℂ] ℂ :=
  ((weight sampleStep m Step.even : ℂ)^2)⁻¹ • form ⟨1,-1,0⟩

theorem example_mixed (m : ℕ) : exampleForm m l r = 0 ∧ exampleForm m r l = 0 := by
  simp [exampleForm,form,l,r]
  norm_num

theorem example_sum (m : ℕ) :
    let z := carried sampleStep l r m
    exampleForm m (z.1 + z.2) (z.1 + z.2) = 1 := by
  have h : form ⟨1,-1,0⟩ (l+r) (l+r) = 1 := by
    simpa [channels,evenMode] using congrArg Readings.plus (exact_rows ⟨1,-1,0⟩)
  have p : (weight sampleStep m Step.even : ℂ) ≠ 0 := by
    rw [(sample_weights m).1]
    exact_mod_cast (by positivity : ((m:ℝ)+4)/4 ≠ 0)
  dsimp only
  rw [plus_prod]
  simp only [exampleForm, evenMode, LinearMap.smul_apply, map_smul, smul_eq_mul,h,mul_one]
  field_simp
  rw [sq]

theorem no_relative_odd_floor (c : ℝ) (p : 0 < c) (M : ℕ) :
    ∃ m ≥ M, weight sampleStep m Step.odd < c * weight sampleStep m Step.even := by
  obtain ⟨k,h⟩ := exists_nat_gt (4/c)
  refine ⟨max M k,le_max_left _ _,?_⟩
  rw [(sample_weights _).1,(sample_weights _).2]
  have g := (div_lt_iff₀ p).mp h
  have q := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (le_max_right M k)) p.le
  linarith

end ChargedWave

#print axioms ChargedWave.example_mixed
#print axioms ChargedWave.example_sum
#print axioms ChargedWave.no_relative_odd_floor
