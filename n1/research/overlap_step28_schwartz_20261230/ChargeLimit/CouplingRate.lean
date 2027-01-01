import ChargeLimit.CouplingPair
import ChargeLimit.CouplingSize

/-! Joint approximation of both integrated costs on the unscaled real waves. -/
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
open Saddle.Matching (balance_pos)
open Gibbs (m m_pos)
variable {P δ K W B : ℝ}

def Good (β : ℝ) (c : SU2 → ℝ) (P : ℝ) (N : ℕ+) (t : ℝ) :=
  ∀ i j, |measuredGauge β c i j N t - gauge c i j N| ≤ P * budget N β t ∧
    |measuredSigned β c i j N t - signed c i j N| ≤ P * budget N β t

theorem quantitative (hc : IsCutoff c) :
    ∃ δ P : ℝ, 0 < δ ∧ 0 < P ∧ ∀ᶠ β in atTop, ∀ {N : ℕ+}, 4 ≤ N.val →
      Saddle.Matching.balance N β < δ → ∀ {t : ℝ}, |t| * (N.val:ℝ)^2 < δ → Good β c P N t := by
  obtain ⟨δ,P,hd,hp,h⟩ := Saddle.Matching.quantitative hc
  refine ⟨δ,P,hd,hp,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with β hu hb
  intro N n he t ht i j
  have pair (s : Bool) :
      let X := mode i j s N
      let k := P * (Saddle.Matching.balance N β + |t| * ComplexLink.length X) * Forest.mass X
      |wilsonAt β c X t - gaugeForm c N X X / 2| ≤ k ∧
      |signedAt β c X t - signedForm c N X X / 2| ≤ k := by
    obtain ⟨hw,hs,hq⟩ := hu he (mode i j s N)
    by_cases h0 : t = 0
    · simpa only [wilsonAt,signedAt,if_true,h0,abs_zero,zero_mul,add_zero] using And.intro hw hs
    have ha := ((mul_le_mul_of_nonneg_left (size i j s N) (abs_nonneg t))).trans_lt ht
    simpa only [wilsonAt,signedAt,if_neg h0] using (hq t h0 ha).2.2
  constructor
  · exact pairing n hb hp.le (fun s => (pair s).1)
  · exact pairing n hb hp.le (fun s => (pair s).2)

end ChargeLimit.HardStep
