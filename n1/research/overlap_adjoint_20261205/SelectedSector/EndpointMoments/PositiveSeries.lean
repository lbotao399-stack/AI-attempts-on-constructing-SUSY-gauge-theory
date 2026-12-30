import SelectedSector.PlaquetteTilt
import SelectedSector.ExponentialTail

/-! Every Taylor coefficient is an integral on the real ensemble.
The same estimate holds after inserting any power of the action
deficit, in particular the one insertion in the energy. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open Finset
variable {n : ℕ} (p : PlaquetteLaw n)

def PlaquetteLaw.reading (j : ℕ) (t : ℝ) : ℝ :=
  ∫ U, Real.exp (t*p.X U) * (p.X U^j * p.w U) ∂linkMeasure n

def PlaquetteLaw.truncated (j K : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, t^k / k.factorial * p.moment (k+j)

theorem PlaquetteLaw.reading_zero (t : ℝ) : p.reading 0 t = p.realTilt t := by
  simp [reading,realTilt]

theorem PlaquetteLaw.insert_nonneg (j : ℕ) (U : Config n) : 0 ≤ p.X U^j * p.w U := by
  by_cases h : p.w U = 0
  · simp [h]
  · exact mul_nonneg (pow_nonneg (p.range U h).1 _) (p.positive U)

theorem PlaquetteLaw.read_integrable (j : ℕ) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun U => f (p.X U) * (p.X U^j * p.w U)) (linkMeasure n) := by
  simpa only [mul_assoc] using p.integral (fun x => f x * x^j) (by fun_prop)

theorem PlaquetteLaw.partial_eq (j K : ℕ) (t : ℝ) :
    p.truncated j K t = ∫ U, (∑ k ∈ Finset.range K, (t*p.X U)^k / k.factorial) *
      (p.X U^j * p.w U) ∂linkMeasure n := by
  simp only [truncated,Finset.sum_mul]
  rw [integral_finset_sum _ (fun k _ => p.read_integrable j (fun x => (t*x)^k/k.factorial)
    (by fun_prop))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [moment,←integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [pow_add,mul_pow]
  ring

theorem PlaquetteLaw.partial_interval (j K : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    p.truncated j K t ≤ p.reading j t ∧
    (2:ℝ)^K * (p.reading j t - p.truncated j K t) ≤
      Real.exp (t*((n:ℝ)^4/4800)) * p.reading j t := by
  have a := p.read_integrable j (fun x => Real.exp (t*x)) (by fun_prop)
  have b := p.read_integrable j
    (fun x => ∑ k ∈ Finset.range K, (t*x)^k / k.factorial) (by exact continuous_finset_sum _ fun k _ => by fun_prop)
  rw [p.partial_eq,reading]
  constructor
  · refine integral_mono b a fun U => ?_
    by_cases h : p.w U = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right
        (exponential_sum_le (mul_nonneg ht (p.range U h).1) K) (p.insert_nonneg j U)
  · rw [←integral_sub a b,←integral_const_mul,←integral_const_mul]
    refine integral_mono ((a.sub b).const_mul _) (a.const_mul _) fun U => ?_
    dsimp only [Pi.sub_apply]
    by_cases h : p.w U = 0
    · simp [h]
    · rw [←sub_mul,←mul_assoc,←mul_assoc (Real.exp _)]
      obtain ⟨ha,hb⟩ := p.range U h
      refine mul_le_mul_of_nonneg_right ((exponential_relative (mul_nonneg ht ha) K).trans ?_)
        (p.insert_nonneg j U)
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb ht)) (Real.exp_pos _).le

theorem PlaquetteLaw.partial_relative (j K : ℕ) {t T ε : ℝ}
    (ht : 0 ≤ t) (hT : t ≤ T) (cut : Real.exp (T*((n:ℝ)^4/4800)) ≤ (2:ℝ)^K * ε) :
    (1-ε) * p.reading j t ≤ p.truncated j K t := by
  have hn : 0 ≤ p.reading j t :=
    integral_nonneg fun U => mul_nonneg (Real.exp_pos _).le (p.insert_nonneg j U)
  have e := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hT
    (by positivity : (0:ℝ) ≤ (n:ℝ)^4/4800))).trans cut
  have h := (p.partial_interval j K ht).2.trans (mul_le_mul_of_nonneg_right e hn)
  rw [mul_assoc ((2:ℝ)^K) ε] at h
  have k := le_of_mul_le_mul_left h (by positivity)
  linarith only [k]

#print axioms XuGap.SelectedSector.PlaquetteLaw.reading
#print axioms XuGap.SelectedSector.PlaquetteLaw.truncated
#print axioms XuGap.SelectedSector.PlaquetteLaw.reading_zero
#print axioms XuGap.SelectedSector.PlaquetteLaw.insert_nonneg
#print axioms XuGap.SelectedSector.PlaquetteLaw.read_integrable
#print axioms XuGap.SelectedSector.PlaquetteLaw.partial_eq
#print axioms XuGap.SelectedSector.PlaquetteLaw.partial_interval
#print axioms XuGap.SelectedSector.PlaquetteLaw.partial_relative
end XuGap.SelectedSector
