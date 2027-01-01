import ChargeLimit.Plaquettes.Fluctuation
import ChargeLimit.ContactCoincident

/-! The contact uses the squared sine rather than the Wilson action. Compare them on the literal support. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}
open Haar (Edge)
open Bulk (dir rank vertices pivots square changeAt hit miss pivot)
variable {e f : Edge (N*2)}
open Gibbs (kernel gaussian)
variable {w : SU2 → ℝ} {b : Bool}
variable {σ : Equiv.Perm (Fin 4)} {a : Paper.Lattice (N*2)}
variable {z : SU2} {R : ℝ}

lemma trig (g : SU2) :
    Contact.energy g = (1 - chord g ^ 2 / 4) * chord g ^ 2 := by
  rw [Contact.energy,← Force.energy_eq,energy,Force.tr,Matrix.trace_fin_two,(quaternion_su g).1]
  simp only [Complex.add_re,Complex.star_def,Complex.conj_re]
  ring

def fraction : ℝ := 1 - (1/1000)^2/4

lemma fraction_pos : 0 < fraction := by norm_num [fraction]

lemma compare_energy (g : SU2) (hg : chord g ≤ 1/1000) :
    fraction * chord g ^ 2 ≤ Contact.energy g := by
  rw [trig]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold fraction
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hg 2) (by norm_num)) _

theorem measured_sandwich (hc : IsCutoff c) (β : ℝ) (x : Paper.Lattice N) (h : i ≠ j) :
    fraction * mean β c (small (fineSite x) i j) ≤ Contact.measured β c x i j ∧
    Contact.measured β c x i j ≤ mean β c (small (fineSite x) i j) := by
  change _ ≤ mean β c (Contact.curvature x i j) ∧ mean β c (Contact.curvature x i j) ≤ _
  have hs := small_cont (N:=N) (fineSite x) i j
  have he := Contact.curvature_continuous x i j
  refine ⟨?_,mono _ hc he hs (fun U => Contact.energy_upper _)⟩
  rw [← const_mul]
  refine div_le_div_of_nonneg_right (integral_mono
    (integrable β hc (continuous_const.mul hs)) (integrable β hc he) ?_)
      (Minor.comparison N β hc).1.le
  intro U
  by_cases hw : wilsonWeight β c U = 0
  · simp [Contact.density,hw]
  exact mul_le_mul_of_nonneg_right (compare_energy _ (wilson_small hc hw _ _ _ h))
    (Contact.density_nonneg hc _)

end ChargeLimit.Plaquettes
