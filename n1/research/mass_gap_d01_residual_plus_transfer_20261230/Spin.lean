import MassLift.Signs

/-! The six ordered spin pairs and their classical images. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open scoped ContDiff
open Module

abbrev SpinPair := {p : Fin 4 × Fin 4 // p.1 < p.2}

theorem spin_count : Fintype.card SpinPair = 6 := by decide

def pairLabel (p : SpinPair) : Third :=
  ⟨singlet p.val.1 p.val.2, singlet_mem _ _⟩

def view : Third →ₗ[ℂ] LatticeGap.Classical :=
  labels.subtype ∘ₗ (Label.dim 6).subtype

theorem view_injective : Function.Injective view :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

def pairSpan : Submodule ℂ Third :=
  Submodule.span ℂ (Set.range pairLabel)

theorem spin_in {α β : Fin 4} (h : α < β) :
    classicalZero.mkQ (singletRaw α β) ∈ pairSpan.map view :=
  Submodule.mem_map.2 ⟨pairLabel ⟨(α,β),h⟩, Submodule.subset_span ⟨_,rfl⟩, rfl⟩

theorem class_swap (α β : Fin 4) :
    classicalZero.mkQ (singletRaw α β) = - classicalZero.mkQ (singletRaw β α) := by
  rw [← map_neg]
  apply (class_iff (singletRaw_mem _ _) (neg_mem (singletRaw_mem _ _))).2
  rw [map_neg, eq_neg_iff_add_eq_zero]
  exact singlet_swap _ _

theorem spin_mem (α β : Fin 4) :
    classicalZero.mkQ (singletRaw α β) ∈ pairSpan.map view := by
  rcases lt_trichotomy α β with h|rfl|h
  · exact spin_in h
  · have e : (2 : ℂ) • classicalZero.mkQ (singletRaw α α) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 (class_swap α α)
    rw [(smul_eq_zero.1 e).resolve_left (by norm_num)]
    exact zero_mem _
  · rw [class_swap]
    exact neg_mem (spin_in h)

#print axioms MassLift.SpinPair
#print axioms MassLift.spin_count
#print axioms MassLift.pairLabel
#print axioms MassLift.view
#print axioms MassLift.view_injective
#print axioms MassLift.pairSpan
#print axioms MassLift.spin_in
#print axioms MassLift.class_swap
#print axioms MassLift.spin_mem

end MassLift
end
