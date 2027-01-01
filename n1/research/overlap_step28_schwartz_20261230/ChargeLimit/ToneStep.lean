import ChargeLimit.ToneBound

/-! The entire first correction for one rooted two-link blocking, in conventional MID units. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.HardStep

open Screening (probe shape wilsonCost)
open Fluctuation (shift signedShift gaugeForm signedForm)
open Saddle.Matching (wilsonAt signedAt)
variable {i j : Fin 4} {β : ℝ} {N : ℕ+} {c : SU2 → ℝ} {A : Tree.Links N}
open ComplexLink (length_sq length_nonneg)
variable {t : ℝ}
variable {α : Type} {l : Filter α} {n : α → ℕ+} {b τ : α → ℝ} {R : ℝ}

def gauge (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) :=
  paired i j N (fun A => gaugeForm c N A A / 2)

def signed (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) :=
  paired i j N (fun A => signedForm c N A A / 2)

lemma split (hc : IsCutoff c) (i j : Fin 4) (N : ℕ+) :
    signed c i j N = gauge c i j N + Screening.screening (opposite N) i j := by
  rw [← identity hc zero_lt_one,matter,signed,gauge,paired,paired,paired,form hc zero_lt_one,
    form hc zero_lt_one]
  ring

theorem bounded (hc : IsCutoff c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+}, 4 ≤ N.val → ∀ i j, |gauge c i j N| ≤ C := by
  obtain ⟨C,hC,h⟩ := GaugeWave.wilson hc
  refine ⟨C,hC,?_⟩
  intro N n i j
  have he : gauge c i j N = GaugeWave.evaluate c (opposite N) i j / (2 * wilsonCost N) := by
    simp only [gauge,paired,mode,shape,GaugeWave.evaluate,Bool.false_eq_true,if_true,if_false]
    ring
  rw [he]
  exact h n _ _ _

theorem signed_log (hc : IsCutoff c) (e : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+}, 4 ≤ N.val →
      |signed c i j N - 2/(3*Real.pi^2) * Real.log N.val| ≤ C := by
  obtain ⟨D,hD,h⟩ := bounded hc
  obtain ⟨K,hK,hk⟩ := Infrared.conventional e
  refine ⟨D+K,by positivity,?_⟩
  intro N n
  rw [split hc,add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add (h n _ _) (hk n _))

theorem signed_limit (hc : IsCutoff c) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop) :
    Tendsto (fun y => signed c i j (n y) / Real.log (n y).val)
      l (𝓝 (2/(3*Real.pi^2))) := by
  obtain ⟨C,_,h⟩ := signed_log hc e
  exact slope (C:=C) hn ((hn.eventually (eventually_ge_atTop 4)).mono fun _ hi => h hi)

end ChargeLimit.HardStep
