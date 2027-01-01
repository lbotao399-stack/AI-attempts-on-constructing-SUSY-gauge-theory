import TargetBareDifferences.Dilate

/-! Two substitutions on the actual link variables. The centre element is its own inverse. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

open Classical

def minus : SU2 := ⟨-1, by
  rw [mem_specialUnitaryGroup_iff]
  constructor
  · exact ⟨by simp, by simp⟩
  · simp [det_neg]⟩

theorem minus_sq : minus * minus = 1 := by
  apply Subtype.ext
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1) = 1
  simp

theorem minus_fixed : minus⁻¹ = minus := inv_eq_of_mul_eq_one_right minus_sq

def light (opt : Option Point) (e : Edge) : Prop :=
  ∃ t, opt = some t ∧ incident (hub t) e

def fill (opt : Option Point) (U : Links) : Links := fun e =>
  if h : e ∈ Set.range middle then U h.choose
  else if light opt e then minus else 1

def readMiddle (U : Links) : Links := fun e => U (middle e)

theorem fill_in (opt : Option Point) (U : Links) (e : Edge) :
    fill opt U (middle e) = U e := by
  have h : middle e ∈ Set.range middle := ⟨e, rfl⟩
  rw [fill, dif_pos h, middle_inj h.choose_spec]

theorem fill_out {e : Edge} (h : e ∉ Set.range middle) (opt : Option Point) (U : Links) :
    fill opt U e = if light opt e then minus else 1 := by
  rw [fill, dif_neg h]

theorem read_fill (opt : Option Point) (U : Links) : readMiddle (fill opt U) = U :=
  funext (fill_in opt U)

theorem light_flag (opt : Option Point) (z : Point) (a : Axis) :
    light opt (flag z a) ↔ opt = some z := by
  simp [light, flag_iff]

theorem flag_read (opt : Option Point) (U : Links) (t : Point) (a : Axis) :
    fill opt U (flag t a) = if opt = some t then minus else 1 := by
  rw [fill_out (flag_out _ _)]
  simp only [light_flag]

def Wires (f : Links → Links) : Prop :=
  ∀ e, (∃ d, ∀ U, f U e = U d) ∨ (∃ x, ∀ U, f U e = x)

theorem wires_middle : Wires readMiddle := fun e => .inl ⟨middle e, fun _ => rfl⟩

theorem wires_fill (opt : Option Point) : Wires (fill opt) := by
  intro e
  by_cases h : e ∈ Set.range middle
  · obtain ⟨d,rfl⟩ := h
    exact .inl ⟨d, fun U => fill_in opt U d⟩
  · exact .inr ⟨_, fun U => fill_out h opt U⟩

end
end TargetBareDifferences

#print axioms TargetBareDifferences.minus
#print axioms TargetBareDifferences.minus_sq
#print axioms TargetBareDifferences.minus_fixed
#print axioms TargetBareDifferences.light
#print axioms TargetBareDifferences.fill
#print axioms TargetBareDifferences.readMiddle
#print axioms TargetBareDifferences.fill_in
#print axioms TargetBareDifferences.fill_out
#print axioms TargetBareDifferences.read_fill
#print axioms TargetBareDifferences.light_flag
#print axioms TargetBareDifferences.flag_read
#print axioms TargetBareDifferences.Wires
#print axioms TargetBareDifferences.wires_middle
#print axioms TargetBareDifferences.wires_fill
