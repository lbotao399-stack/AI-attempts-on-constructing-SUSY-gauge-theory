import ChiralAlignment.Threshold

/-! Boundary checks for the sample test on arrays. Neither finite positivity without a floor nor a moving probe gives an ordered positive reading. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
open AxialCurrent
namespace ChiralAlignment

theorem no_signal {B : Table} (z : Tiny B) (A : Table) (ε : ℝ) : ¬ Sample A B ε :=
  obstruction (z := 0) (by simp) (by simpa using z)

def shrinking : Table := fun _ N => ((N:ℂ)+1)⁻¹

theorem shrinking_test :
    (∀ i N, shrinking i N ≠ 0) ∧ Tiny shrinking ∧
    ∀ ε : ℝ, 0 < ε → (∀ i N, ‖(0:ℂ)‖ ≤ ε * ‖shrinking i N‖) ∧ ¬ Sample 0 shrinking ε := by
  have z : Tiny shrinking := by
    intro ε e
    apply Eventually.of_forall
    intro i
    obtain ⟨k,hk⟩ := exists_nat_gt ε⁻¹
    filter_upwards [eventually_ge_atTop k] with N hn
    have hr : ε⁻¹ < (N:ℝ)+1 := by
      have : (k:ℝ) ≤ N := by exact_mod_cast hn
      linarith
    have t := one_div_lt_one_div_of_lt (inv_pos.mpr e) hr
    rw [shrinking,norm_inv,show (N:ℂ)+1 = (↑((N:ℝ)+1):ℂ) by simp,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (show (0:ℝ) < N+1 by positivity)]
    simpa only [one_div,inv_inv] using t
  refine ⟨fun i N => inv_ne_zero ?_,z,fun ε e => ⟨fun i N => ?_,no_signal z 0 ε⟩⟩
  · have p : (0:ℝ) < N+1 := by positivity
    exact_mod_cast p.ne'
  · rw [norm_zero]
    exact mul_nonneg e.le (norm_nonneg _)

def moving (k : ℕ) : Table := fun _ N => if N = k then 1 else 0

theorem moving_test :
    (∀ i N, moving N i N = 1) ∧ ∀ k ε, ¬ Sample 0 (moving k) ε := by
  refine ⟨fun _ _ => if_pos rfl, fun k ε => no_signal ?_ _ _⟩
  intro δ h
  apply Eventually.of_forall
  intro i
  filter_upwards [eventually_gt_atTop k] with N hn
  simpa [moving,hn.ne'] using h

end ChiralAlignment

#print axioms ChiralAlignment.no_signal
#print axioms ChiralAlignment.shrinking_test
#print axioms ChiralAlignment.moving_test
