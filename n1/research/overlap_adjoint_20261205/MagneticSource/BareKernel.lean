import BareWeights

/-!
# Excluding an opposite zero even in the correct occupation degree
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {b l r : List (Fields n)}
variable {f g : Site n → ℝ}
variable {a : Roster (physicalPlus n) m} {y : Roster P k}

theorem roster_full (y : Roster P k) {u : Fields n} (h : u ∈ P) :
    insertField u y.ket = 0 := by
  replace h : u ∈ span ℂ (Set.range y.v) := y.full.symm.le h
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact filled_duplicate _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  | zero =>
    simpa using insert_scale 0 (0:Fields n) y.ket
  | add v w _ _ hv hw => rw [insert_add,hv,hw,add_zero]
  | smul t v _ hv => rw [insert_scale,hv,smul_zero]

theorem roster_empty (a : Roster P m) {u : Fields n} (h : u ∈ Pᗮ) :
    eraseField u a.ket = 0 := by
  apply filled_erase
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  exact (mem_orthogonal' _ _).mp h _ (a.full.le (subset_span (Set.mem_range_self i)))

theorem filled_both {u : Fields n} (hu : u ≠ 0) {v w : State n}
    (p : eraseField u v = 0) (q : insertField u w = 0) :
    ⟪v,w⟫_ℂ = 0 := by
  have e := congrArg (fun z => ⟪v,z⟫_ℂ) (field_car u u w)
  simp only [q,map_zero,zero_add,←erase_adjoint,p,inner_zero_left,inner_smul_right] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (inner_self_ne_zero.mpr hu)

theorem pair_full (u : Fields n) (v : State n) (h : insertField u v = 0)
    (i : RootColor n) : insertField u (plusPair i v) = 0 := by
  unfold plusPair
  rw [eq_neg_of_add_eq_zero_left (insert_car u _ _),
    eq_neg_of_add_eq_zero_left (insert_car u _ _),h,map_zero,neg_zero,map_zero,neg_zero]

theorem opposite_zero (a : Roster (physicalPlus n) m) (y : Roster P k)
    (u : Fields n) (hu : u ≠ 0) (h : u ∈ P) (z : u ∈ (physicalPlus n)ᗮ)
    (f g : Site n → ℝ) (c : ℝ) :
    ⟪a.ket,y.ket⟫_ℂ = 0 ∧ barePair a.ket y.ket f g c = 0 := by
  have e := roster_empty a z
  have r := roster_full y h
  refine ⟨filled_both hu e r,?_⟩
  unfold barePair
  rw [sum_eq_zero,mul_zero]
  intro i _
  apply sum_eq_zero
  intro j _
  rw [double_mass,filled_both hu e (pair_full _ _ (pair_full _ _ r j) i),mul_zero]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.roster_full
#print axioms XuGap.MagneticGrid.roster_empty
#print axioms XuGap.MagneticGrid.filled_both
#print axioms XuGap.MagneticGrid.pair_full
#print axioms XuGap.MagneticGrid.opposite_zero
