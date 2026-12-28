import XuGap.ExteriorReplacement

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The original ket obeys the exact equation on every bra
-/

open Function
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}

theorem field_odd {k : ℕ} (h : Odd k) (f : Fin k → Test (Slot n)) :
    fieldWord U m k f = 0 := by
  have hn := slot_even n
  rw [Nat.even_iff] at hn
  rw [Nat.odd_iff] at h
  letI := slot_nonzero n
  exact word_empty_degree _ _ (by omega)

theorem empty_remove (z : Test (Slot n)) :
    fieldKet U m (raw (z ᵥ* majoranaMatrix U m) 1) = fieldKet U m (remove z 1) := by
  rw [remove_empty,map_zero]
  let f : Fin 0 → Test (Slot n) := fun i => i.elim0
  rw [← blade_nil f,raw_apply,← blade_snoc,field_read]
  exact field_odd (by decide) _

theorem field_contract (ha : gaugeDensity β U ≠ 0) (z : Test (Slot n))
    (a : Bra (Slot n)) :
    fieldKet U m (raw (z ᵥ* majoranaMatrix U m) a) = fieldKet U m (remove z a) := by
  suffices (fieldKet U m).comp (raw (z ᵥ* majoranaMatrix U m)) =
      (fieldKet U m).comp (remove z) from DFunLike.congr_fun this a
  apply blade_ext
  intro k f
  simp only [LinearMap.comp_apply]
  cases k with
  | zero => rw [blade_nil,empty_remove]
  | succ k =>
    obtain ⟨g,u,rfl⟩ : ∃ (g : Fin k → Test (Slot n)) (u : Test (Slot n)), f = Fin.snoc g u :=
      ⟨Fin.init f, f (Fin.last k), (Fin.snoc_init_self f).symm⟩
    rw [exterior_contact,raw_apply,blade_snoc,← blade_append,map_sub,map_sum]
    simp only [map_smul,field_read,smul_eq_mul]
    exact field_contact β m U ha g u z

#print axioms XuGap.OriginalMeasure.Occupied.field_odd
#print axioms XuGap.OriginalMeasure.Occupied.empty_remove
#print axioms XuGap.OriginalMeasure.Occupied.field_contract

end XuGap.OriginalMeasure.Occupied
