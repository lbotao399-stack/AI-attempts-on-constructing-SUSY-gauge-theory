import Paper.WilsonComparison
import Paper.HoppingHeat
import Paper.SingularCount

/-! # Small-mode count with a diagonal potential

Count the twelve spin and color components at each matter site. -/

namespace Paper.LowModes
open Matrix YM.CF YM.CF.Lat MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

/-- Multiplication by one real number at each matter site on all
twelve of its components. -/
def potential (ρ : Lattice N → ℝ) : FieldOp N :=
  diagonal (fun i : Component N => (ρ i.1 : ℂ))

theorem potential_nonneg {ρ : Lattice N → ℝ} (p : ∀ x, 0 ≤ ρ x) :
    0 ≤ potential ρ := by
  rw [potential,Matrix.nonneg_iff_posSemidef,Matrix.posSemidef_diagonal_iff]
  intro i
  simpa using p i.1

theorem potential_small {ρ : Lattice N → ℝ} (p : ∀ x, 2 * ρ x ≤ 1) :
    2 * potential ρ ≤ 1 := by
  rw [← sub_nonneg,show (1:FieldOp N)-2 * potential ρ =
    potential (fun x => 1-2*ρ x) by
      ext i j
      by_cases h : i=j
      · subst j; simp [potential,two_mul]
      simp [potential,two_mul,h,Matrix.one_apply_ne h]]
  exact potential_nonneg (fun x => sub_nonneg.mpr (p x))

theorem site_sum (f : Lattice N → ℝ) :
    ∑ i : Component N, (f i.1)^2 = 12*ell f^2 := by
  rw [ell_sq,Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    simp [Fintype.card_prod]

theorem ell_const {a : ℝ} (ha : 0 ≤ a) (N : ℕ+) :
    ell (fun _ : Lattice N => a) = N.val^2 * a := by
  refine (pow_left_inj₀ (ell_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [ell_sq]
  simp [Lattice,ZMod.card]; ring

theorem lattice_count (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    (ρ : Lattice N → ℝ) (q : ∀ x, 0 ≤ ρ x) (b : ∀ x, 2*ρ x ≤ 1)
    (c : 1-potential ρ ≤ hermitianWilson cut U ^ 2)
    (Z : UNI (Component N)) (d : Component N → ℝ)
    (z : star (overlap cut U)*overlap cut U=spectral Z d) (s : ℝ) :
    (Fintype.card {i // d i ≤ s^2} : ℝ)/(12*N.val^4) ≤
      72*(15*s^2+1/(N.val:ℝ)^2+2*ell ρ/N.val^2)^2 := by
  have np : 0 < (N.val:ℝ) := by exact_mod_cast N.property
  have t := lattice_comparison cut U h (potential_nonneg q) (potential_small b) c
  obtain ⟨V,l,p,v,r⟩ := covariant_heat cut U
  have j := small_singular_values _ _ (fun i : Component N => ρ i.1)
    (show 0 < 1/(N.val:ℝ)^2 by positivity) (fun i => q _) t V l p v r Z d z s
  let a := 15*s^2+1/(N.val:ℝ)^2
  have ap : 0 ≤ a := by unfold a; positivity
  rw [div_le_iff₀ (by positivity)]
  refine j.trans ?_
  rw [site_sum (fun x => a+2*ρ x)]
  have g := ell_add (fun _ : Lattice N => a) (fun x => 2*ρ x)
  rw [ell_const ap,ell_mul _ (by norm_num)] at g
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ell_nonneg _) g 2) (by norm_num : (0:ℝ) ≤ 12)) (by norm_num :
      (0:ℝ) ≤ 72)).trans ?_
  exact le_of_eq (by dsimp [a]; field_simp)

end
end Paper.LowModes
