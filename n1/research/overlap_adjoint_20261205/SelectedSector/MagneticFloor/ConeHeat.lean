import SelectedSector.ConeWords

/-! An exact positive series after shifting by a scalar identity,
then a small quadratic correction that goes to zero. No layer limit
is imposed on the half-amplitudes. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {s : Set B} [CompleteSpace B]

theorem cone_heat (one : (1:B) ∈ s) (mul : ∀ a ∈ s, ∀ b ∈ s, a*b ∈ s)
    {x : B} (h : x ∈ coneWords s) : NormedSpace.exp ℝ x ∈ closure (coneWords s) := by
  have hp (n : ℕ) : x^n ∈ coneWords s := by
    induction n with
    | zero => rw [pow_zero]; exact cone_atom one
    | succ n ih => rw [pow_succ]; exact cone_mul mul ih h
  refine isClosed_closure.mem_of_tendsto (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) x)
    (Eventually.of_forall fun w => subset_closure ?_)
  exact cone_sum w _ (fun n => cone_smul (by positivity) (hp n))

theorem cone_shift (one : (1:B) ∈ s) (mul : ∀ a ∈ s, ∀ b ∈ s, a*b ∈ s)
    {x : B} (r : ℝ) (h : r • (1:B) + x ∈ coneWords s) :
    NormedSpace.exp ℝ x ∈ closure (coneWords s) := by
  have he : NormedSpace.exp ℝ (r • (1:B)) = Real.exp r • (1:B) := by
    rw [← Algebra.algebraMap_eq_smul_one,← NormedSpace.map_exp ℝ (algebraMap ℝ B)
      (continuous_algebraMap _ _),← Real.exp_eq_exp_ℝ,Algebra.algebraMap_eq_smul_one]
  have hx := cone_heat one mul h
  rw [NormedSpace.exp_add_of_commute ((Commute.one_left x).smul_left r),
    he,smul_mul_assoc,one_mul] at hx
  have hs := map_mem_closure (t := coneWords s)
    (continuous_const.smul continuous_id : Continuous (fun a : B => Real.exp (-r) • a)) hx
    (fun _ ha => cone_smul (Real.exp_pos _).le ha)
  simpa only [smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul] using hs

theorem cone_corrected (one : (1:B) ∈ s) (mul : ∀ a ∈ s, ∀ b ∈ s, a*b ∈ s)
    {x q : B} (h : ∀ t > (0:ℝ), t⁻¹ • (1:B) + (x + t • q) ∈ coneWords s)
    {u : ℝ} (hu : 0 ≤ u) : NormedSpace.exp ℝ (u • x) ∈ closure (coneWords s) := by
  have ht : Tendsto (fun t : ℝ => u • (x + t • q)) (𝓝[>] 0) (𝓝 (u • x)) := by
    have hc : Continuous (fun t : ℝ => u • (x + t • q)) := by fun_prop
    simpa only [zero_smul,add_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  refine isClosed_closure.mem_of_tendsto (ht.exp (𝕂 := ℝ)) ?_
  filter_upwards [self_mem_nhdsWithin] with t hpos
  apply cone_shift one mul (u*t⁻¹)
  rw [← smul_smul,← smul_add]
  exact cone_smul hu (h _ hpos)

#print axioms XuGap.SelectedSector.cone_heat
#print axioms XuGap.SelectedSector.cone_shift
#print axioms XuGap.SelectedSector.cone_corrected
end XuGap.SelectedSector
