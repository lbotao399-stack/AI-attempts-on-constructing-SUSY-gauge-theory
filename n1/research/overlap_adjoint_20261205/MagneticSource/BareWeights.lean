import BareMass

/-!
# The original real weights on the unrestricted occupation sector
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

def barePair (r s : State n) (f g : Site n → ℝ) (c : ℝ) :=
  (c:ℂ)^2 * ∑ i : RootColor n, ∑ j : RootColor n, (f i.1:ℂ)*(g j.1:ℂ) *
    ⟪r,singleMass i (singleMass j s)⟫_ℂ

theorem bare_positive (a : Roster (physicalPlus n) m) (y : Roster P k)
    (p : ∀ x, 0 ≤ f x) (q : ∀ x, 0 ≤ g x) (c : ℝ) :
    0 ≤ (barePair a.ket y.ket f g c).re ∧ (barePair a.ket y.ket f g c).im = 0 := by
  let t := c^2 * ∑ i : RootColor n, ∑ j : RootColor n,
    f i.1*g j.1*‖bareEntry a.ket y.ket i j‖
  have u : 0 ≤ t := mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (p _) (q _)) (norm_nonneg _))
  have e : barePair a.ket y.ket f g c = t := by
    simp only [barePair,t,double_mass,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sum]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [←entry_sign]
    rfl
  rw [e,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨u,rfl⟩

theorem sector_zero (a : Roster (physicalPlus n) m) (y : Roster P k)
    (h : finrank ℂ P + 4 ≠ 6*n^4) (f g : Site n → ℝ) (c : ℝ) :
    barePair a.ket y.ket f g c = 0 := by
  have v := roster_size a
  rw [physicalPlus_rank] at v
  rw [roster_size y] at h
  unfold barePair
  rw [sum_eq_zero,mul_zero]
  intro i _
  apply sum_eq_zero
  intro j _
  rw [double_mass,pair_front,pair_front,Bare.ket,Bare.ket,degree_zero,mul_zero]
  simp only [List.length_ofFn]
  omega

theorem vacuum_sign (a : Roster (physicalPlus n) m) (y : Roster P k) :
    0 ≤ (⟪a.ket,y.ket⟫_ℂ).re ∧ (⟪a.ket,y.ket⟫_ℂ).re ≤ 1 ∧ (⟪a.ket,y.ket⟫_ℂ).im = 0 := by
  rw [bare_sign _ _ a.orth,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨norm_nonneg _,(norm_inner_le_norm _ _).trans_eq (by rw [roster_norm,roster_norm,one_mul]),rfl⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.bare_positive
#print axioms XuGap.MagneticGrid.sector_zero
#print axioms XuGap.MagneticGrid.vacuum_sign
