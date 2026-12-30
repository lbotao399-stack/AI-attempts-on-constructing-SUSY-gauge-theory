import SelectedSector.OneDerivative
import SelectedSector.ContactClass

/-! Single factors and pairs through twice-dimension nine. The scalar
is independent of the links and of the site, before smearing. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Ordered GoT
open ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n]

theorem contact_factor (U : Config n) (x : Site n) (p : Factor) :
    contacts n (factorAt U x p) = 0 := by
  obtain ⟨t,c⟩ := p
  cases t
  · rw [factorAt,Algebra.algebraMap_eq_smul_one,map_smul,contacts_one,smul_zero]
  · rw [factorAt,contacts_row]

theorem one_spin_diff (U : Config n) (x : Site n) (μ α : Fin 4) (j : Fin 3) :
    factorAt U x (Letter.gluino [μ] α,j) =
      LatticeGap.row (wilsonDiff U μ (x,α,j)) := by
  simp [factorAt,spinDiffs]

theorem contact_spin_pair (hn : 2 ≤ n) (α β : Fin 4) (j k : Fin 3)
    (l r : List (Fin 4)) (h : l.length + r.length ≤ 1) :
    ∃ c : ℂ, ∀ (U : Config n) (x : Site n),
      contacts n (factorAt U x (Letter.gluino l α,j) * factorAt U x (Letter.gluino r β,k)) =
        c • (1 : Obs n) := by
  match l,r,h with
  | [],[],_ =>
    refine ⟨if j = k then chargeSpin α β else 0,fun U x => ?_⟩
    rw [unshifted_gluino,unshifted_gluino,contacts_two]
    simp [charge,liftSpin]
  | μ::l,r,h =>
    simp only [List.length_cons] at h
    have hl := List.length_eq_zero_iff.mp (show l.length = 0 by omega)
    have hr := List.length_eq_zero_iff.mp (show r.length = 0 by omega)
    subst l r
    refine ⟨0,fun U x => ?_⟩
    rw [one_spin_diff,unshifted_gluino,contact_derivative_left hn U μ (x,α,j) (x,β,k) rfl,zero_smul]
  | [],μ::r,h =>
    simp only [List.length_nil,List.length_cons] at h
    have hr := List.length_eq_zero_iff.mp (show r.length = 0 by omega)
    subst r
    refine ⟨0,fun U x => ?_⟩
    rw [one_spin_diff,unshifted_gluino,contact_derivative_right hn U μ (x,α,j) (x,β,k) rfl,zero_smul]

theorem contact_factors (hn : 2 ≤ n) (p q : Factor) (hw : p.1.weight + q.1.weight ≤ 9) :
    ∃ c : ℂ, ∀ (U : Config n) (x : Site n),
      contacts n (factorAt U x p * factorAt U x q) = c • (1 : Obs n) := by
  obtain ⟨t,j⟩ := p
  cases t with
  | curv ds ρ σ =>
    refine ⟨0,fun U x => ?_⟩
    rw [factorAt,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      map_smul,contact_factor,smul_zero,zero_smul]
  | gluino ds α =>
    obtain ⟨t,k⟩ := q
    cases t with
    | curv es ρ σ =>
      refine ⟨0,fun U x => ?_⟩
      conv_lhs => enter [-1,2]; rw [factorAt]
      rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,
        map_smul,contact_factor,smul_zero,zero_smul]
    | gluino es β =>
      simp only [Letter.weight] at hw
      exact contact_spin_pair hn α β j k ds es (by omega)

#print axioms XuGap.SelectedSector.contact_factor
#print axioms XuGap.SelectedSector.one_spin_diff
#print axioms XuGap.SelectedSector.contact_spin_pair
#print axioms XuGap.SelectedSector.contact_factors
end XuGap.SelectedSector
