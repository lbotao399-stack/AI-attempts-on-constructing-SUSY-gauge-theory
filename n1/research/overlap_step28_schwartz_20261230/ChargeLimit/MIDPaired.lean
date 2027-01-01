import ChargeLimit.MIDResponse

/-! Measured signed-minus-gauge logarithm in conventional Wilson units. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.HardStep

open Screening (probe shape wilsonCost)
open Fluctuation (shift signedShift gaugeForm signedForm)
open Saddle.Matching (wilsonAt signedAt)
variable {i j : Fin 4} {β : ℝ} {N : ℕ+} {c : SU2 → ℝ} {A : Tree.Links N}

def paired (i j : Fin 4) (N : ℕ+) (f : Tree.Links N → ℝ) :=
  (f (mode i j false N) + f (mode i j true N)) / wilsonCost N

def matter (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) :=
  paired i j N (pulse β c)

theorem identity (hc : IsCutoff c) (hb : 0 < β) (i j : Fin 4) (N : ℕ+) :
    matter β c i j N = Screening.screening (opposite N) i j := by
  rw [matter,paired,exact hc hb,exact hc hb,Screening.screening,Screening.vacuum,neg_add]
  rfl

theorem integrated (hc : IsCutoff c) (hb : 0 < β) (i j : Fin 4) (N : ℕ+) :
    Tendsto (fun t => paired i j N (fun A => raw β c A t))
      (𝓝[≠] 0) (𝓝 (matter β c i j N)) :=
  ((measured hc hb (mode i j false N)).add
    (measured hc hb (mode i j true N))).div_const _

theorem logarithm (e : i ≠ j) : ∃ C : ℝ, 0 < C ∧
    ∀ {N : ℕ+}, 4 ≤ N.val → ∀ {c : SU2 → ℝ}, IsCutoff c → ∀ {β : ℝ}, 0 < β →
      |matter β c i j N - 2 / (3 * Real.pi^2) * Real.log N.val| ≤ C := by
  obtain ⟨C,hC,h⟩ := Infrared.conventional e
  refine ⟨C,hC,?_⟩
  intro N n c hc β hb
  rw [identity hc hb]
  exact h n _

theorem limit (e : i ≠ j) {α : Type} {l : Filter α} {n : α → ℕ+} {b : α → ℝ}
    {a : α → SU2 → ℝ} (hn : Tendsto (fun y => (n y).val) l atTop)
    (hc : ∀ᶠ y in l, IsCutoff (a y)) (hb : ∀ᶠ y in l, 0 < b y) :
    Tendsto (fun y => matter (b y) (a y) i j (n y) / Real.log (n y).val)
      l (𝓝 (2/(3 * Real.pi^2))) := by
  apply (Infrared.limit e hn (fun y => opposite (n y))).congr'
  filter_upwards [hc,hb] with y ha h
  rw [identity ha h]

end ChargeLimit.HardStep
