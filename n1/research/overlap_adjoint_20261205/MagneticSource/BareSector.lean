import BareKernel

/-!
# Support on the pure four-column sector without an index assumption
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

theorem pair_sector (a : Roster (physicalPlus n) m) (y : Roster P k) {c : ℝ}
    (nz : barePair a.ket y.ket f g c ≠ 0) :
    finrank ℂ P + 4 = 6*n^4 ∧ Function.Injective (plusRead (physicalPlus n) P) ∧
    finrank ℂ ↥(Pᗮ ⊓ physicalPlus n) = 4 ∧
    (P ⊓ (physicalPlus n)ᗮ : Submodule ℂ (Fields n)) = ⊥ ∧ ⟪a.ket,y.ket⟫_ℂ = 0 := by
  have size : finrank ℂ P + 4 = 6*n^4 :=
    by_contra fun h => nz (sector_zero a y h f g c)
  have e : P ⊓ (physicalPlus n)ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro u ⟨h,h'⟩
    rw [mem_bot]
    by_contra hu
    exact nz (opposite_zero a y u hu h h' f g c).2
  have j : Function.Injective (plusRead (physicalPlus n) P) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    have q : (v:Fields n) ∈ (physicalPlus n)ᗮ :=
      orthogonalProjection_eq_zero_iff.mp (Subtype.ext hv)
    have d : (v:Fields n) ∈ P ⊓ (physicalPlus n)ᗮ := ⟨v.prop,q⟩
    rw [e,mem_bot] at d
    exact Subtype.ext d
  refine ⟨size,j,?_,e,?_⟩
  · have x := finrank_add_inf_finrank_orthogonal (read_into (physicalPlus n) P)
    rw [read_complement,physicalPlus_rank] at x
    have b := (plusRead (physicalPlus n) P).finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr j,finrank_bot] at b
    rw [add_zero] at b
    rw [b] at x
    exact Nat.add_left_cancel (x.trans size.symm)
  · apply degree_zero
    rw [List.length_ofFn,List.length_ofFn,←roster_size a,←roster_size y,physicalPlus_rank]
    omega

theorem bare_bound (a : Roster (physicalPlus n) m) (y : Roster P k)
    (p : unitTest f) (q : unitTest g) (c : ℝ) :
    ‖barePair a.ket y.ket f g c‖ ≤ c^2*(3*(n:ℝ)^4)^2 := by
  rw [barePair,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (sq_nonneg _)
  have e : (∑ _i : RootColor n, ∑ _j : RootColor n, (1:ℝ)) = (3*(n:ℝ)^4)^2 := by
    simp [RootColor,Site,Fintype.card_prod]
    ring
  rw [←e]
  apply sum_le_sum
  intro i _
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [double_mass,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs]
  exact mul_le_one₀ (mul_le_one₀ (p _) (abs_nonneg _) (q _)) (norm_nonneg _) (entry_bound a y i j)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.pair_sector
#print axioms XuGap.MagneticGrid.bare_bound
