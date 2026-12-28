import BareBasis

/-!
# Two chiral bilinears as ordered pairs of literal creation columns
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

theorem unit_pair (i : RootColor n) : gridJ physicalJ (fieldUnit i 0) = fieldUnit i 1 := by
  apply ext_inner_left ℂ
  intro u
  have h := field_anti (gridJ physicalJ u) (fieldUnit i 0)
  rw [field_square,inner_neg_left,unit_entry,gridJ_apply] at h
  rw [unit_entry]
  simp [physicalJ_apply] at h
  exact h

theorem unit_norm (i : RootColor n) (j : Fin 4) : ‖fieldUnit i j‖ = 1 := by
  have q := unit_entry i j (fieldUnit i j)
  rw [inner_self_eq_norm_sq_to_K] at q
  change (‖fieldUnit i j‖:ℂ)^2 =
    star ((Pi.single (i.1,j,i.2) (1:ℂ) : Slot n → ℂ) (i.1,j,i.2)) at q
  rw [Pi.single_eq_same,star_one] at q
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  exact_mod_cast q

def plusPair (i : RootColor n) (v : State n) :=
  insertField (fieldUnit i 0) (insertField (fieldUnit i 1) v)

theorem pair_front (z : Bare n k) (i : RootColor n) :
    plusPair i z.ket = (z.add (fieldUnit i 0)).ket := by
  rw [bare_front,unit_pair]
  rfl

theorem pair_norm (i : RootColor n) (v : State n) : ‖plusPair i v‖ ≤ ‖v‖ := by
  refine (insert_norm _ _).trans ?_
  rw [unit_norm,one_mul]
  simpa only [unit_norm,one_mul] using insert_norm (fieldUnit i 1) v

def bareEntry (r s : State n) (i j : RootColor n) :=
  ⟪r,plusPair i (plusPair j s)⟫_ℂ

theorem entry_sign (a : Roster (physicalPlus n) m) (y : Roster P k) (i j : RootColor n) :
    bareEntry a.ket y.ket i j = (‖bareEntry a.ket y.ket i j‖:ℂ) := by
  rw [bareEntry,pair_front,pair_front]
  exact bare_sign _ _ a.orth

theorem entry_bound (a : Roster (physicalPlus n) m) (y : Roster P k) (i j : RootColor n) :
    ‖bareEntry a.ket y.ket i j‖ ≤ 1 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [roster_norm,one_mul]
  exact (pair_norm _ _).trans ((pair_norm _ _).trans_eq (roster_norm _))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.unit_pair
#print axioms XuGap.MagneticGrid.unit_norm
#print axioms XuGap.MagneticGrid.pair_front
#print axioms XuGap.MagneticGrid.pair_norm
#print axioms XuGap.MagneticGrid.entry_sign
#print axioms XuGap.MagneticGrid.entry_bound
