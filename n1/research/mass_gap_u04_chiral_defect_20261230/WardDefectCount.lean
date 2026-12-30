import XuGap.WardDefectProbes

/-!
# The exact closed low count is Borel without ordered eigenvectors
-/

noncomputable section
open Filter
open scoped Topology BigOperators
open XuGap.WardGram
namespace XuGap.WardDefect

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def low (h : ℝ) := Finset.univ.filter (fun i => singular A i ≤ h)

def population (h : ℝ) : ℝ := (low A h).card

theorem population_bounds (h : ℝ) : 0 ≤ population A h ∧ population A h ≤ Fintype.card I :=
  ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Finset.card_le_univ _)⟩

theorem level_gate {h : ℝ} (hh : 0 < h) (i : I) :
    levels A i / h^2 ≤ 1 ↔ singular A i ≤ h := by
  rw [div_le_one (pow_pos hh _),← singular_sq]
  have hs : 0 ≤ singular A i := Real.sqrt_nonneg _
  exact ⟨fun h' => by nlinarith,fun h' => by nlinarith⟩

theorem scanner_limit {h : ℝ} (hh : 0 < h) :
    Tendsto (scanner A h) atTop (𝓝 (population A h)) := by
  have he : population A h = ∑ i, if singular A i ≤ h then (1:ℝ) else 0 := by
    rw [Finset.sum_boole]
    rfl
  have hp : Tendsto (fun p : ℕ => p+1) atTop atTop :=
    tendsto_atTop_mono (fun p => Nat.le_succ p) tendsto_id
  rw [he]
  have hf : scanner A h = fun p => ∑ i, gate (levels A i/h^2) (p+1) :=
    funext (scanner_sum A hh)
  rw [hf]
  apply tendsto_finset_sum
  intro i _
  simp only [← level_gate A hh]
  exact (gate_limit (div_nonneg (levels_nonneg A i) (sq_nonneg h))).comp hp

theorem population_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {B : X → Matrix I I ℂ} (hB : Continuous B) {h : ℝ} (hh : 0 < h) :
    Measurable (fun x => population (B x) h) := by
  apply measurable_of_tendsto_metrizable
    (f := fun p x => scanner (B x) h p) (fun p => (scanner_continuous hB hh p).measurable)
  exact tendsto_pi_nhds.mpr (fun x => scanner_limit _ hh)

#print axioms XuGap.WardDefect.low
#print axioms XuGap.WardDefect.population
#print axioms XuGap.WardDefect.population_bounds
#print axioms XuGap.WardDefect.level_gate
#print axioms XuGap.WardDefect.scanner_limit
#print axioms XuGap.WardDefect.population_measurable

end XuGap.WardDefect
