import ChargeLimit.TimeTests
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Shrinking real time pulses strictly on the positive side. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {a b c e : ℝ} {P H : ℝ → ℝ}
variable {k l : ℝ → ℝ} {η : Fin n → ℝ → ℝ}

def bump (t : ℝ) (n : ℕ) : ContDiffBump t where
  rIn := 1/(n+1)/2
  rOut := 1/(n+1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

def pulse (t : ℝ) (n : ℕ) := (bump t n).normed volume

lemma pulse_set {U : Set ℝ} (hu : U ∈ 𝓝 t) :
    ∀ᶠ n in atTop, tsupport (pulse t n) ⊆ U := by
  obtain ⟨r,hr,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually
    (gt_mem_nhds hr)] with n hn
  rw [pulse,ContDiffBump.tsupport_normed_eq]
  exact (Metric.closedBall_subset_closedBall hn.le).trans hi

lemma pulse_test (ht : 0 < t) : ∀ᶠ n in atTop, TimeTest (pulse t n) :=
  (pulse_set (isOpen_Ioi.mem_nhds ht)).mono fun n hn =>
    ⟨(bump t n).contDiff_normed,(bump t n).hasCompactSupport_normed,hn⟩

lemma pulse_prod (s t : ℝ) (n : ℕ) :
    Integrable (times (pulse s n) (pulse t n)) (volume.prod volume) ∧
    (∫ p, times (pulse s n) (pulse t n) p ∂(volume.prod volume)) = 1 := by
  refine ⟨(bump s n).integrable_normed.mul_prod (bump t n).integrable_normed,?_⟩
  simp only [times,integral_prod_mul,pulse,ContDiffBump.integral_normed,one_mul]

lemma pulse_box {S : Set (ℝ × ℝ)} (hs : S ∈ 𝓝 (s,t)) :
    ∀ᶠ n in atTop, tsupport (pulse s n) ×ˢ tsupport (pulse t n) ⊆ S := by
  obtain ⟨U,hU,V,hV,hb⟩ := mem_nhds_prod_iff.mp hs
  filter_upwards [pulse_set hU,pulse_set hV] with n h₁ h₂
  exact (Set.prod_mono h₁ h₂).trans hb

end ChargeLimit.VacuumSign
