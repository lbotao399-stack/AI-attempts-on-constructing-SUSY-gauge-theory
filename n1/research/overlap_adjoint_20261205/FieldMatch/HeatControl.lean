import HeatRates
import HeatField

/-!
# A weighted remainder from nested scalar replacements on the actual local net
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

open Compose
open Continuum (PointFamily Sector Motion Generators Charges hookTests)
variable {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {U V : ℝ → ℝ → H →L[ℂ] H}

def heatControl (S : JointSpectrum H) (R : ℝ → ℝ → H →L[ℂ] H) (δ : ℝ) (b : ℕ) :=
  (∀ᶠ t in atTop, (∀ K : ℝ, 1 ≤ K → ‖R t K‖ ≤ 2 * Real.exp (-δ*t) * K^b) ∧
    Tendsto (heatSequence S R b t) atTop (𝓝 (heatOperator S R b t)) ∧
    ‖heatOperator S R b t‖ ≤ (1+4*2^b) * (2*Real.exp (-δ*t)) ∧
    ∀ d : ℝ, 0 < d → S.cut d * heatOperator S R b t * S.cut d =
      heatDamp S (b+1) * R t d * heatDamp S (b+1)) ∧
  (∀ d : ℝ, 0 < d → Tendsto (fun t => R t d) atTop (𝓝 0))

def heatTests (S : JointSpectrum H) (Ω : H) (U V : ℝ → ℝ → H →L[ℂ] H) : Prop :=
  ∃ (B N C a ε p : ℝ) (n D L : ℕ), heatGrowth (U - V) B N n ∧ 0 ≤ C ∧ 0 < p ∧
    4*a+2*ε+4*p ≤ (D:ℝ)+1/2 ∧ 4*a+2*ε+4*p ≤ (L:ℝ)+1/2 ∧
    heatNested S Ω U V (heatPrice C a ε D L)

theorem heat_control (loc : P.Local g q.positive hookTests)
    (hg : S.cut 0 s.Ω = (s.Ω:H)) (cut : ∀ d, 0 < d → S.cut d = s.P d)
    (time : heatTime m S)
    (hm : heatMeasured S s.Ω (heatRegion (P.build g q.positive hookTests loc)) D3.measurementCost)
    (h : ∀ t, 0 ≤ t → heatField P q true ((1/2) * Real.exp (-t)) ((U - V) t))
    (test : heatTests S s.Ω U V) :
    ∃ p : ℝ, 0 < p ∧ ∀ δ : ℝ, 0 < δ → δ < p → ∃ b : ℕ, heatControl S (U - V) δ b := by
  obtain ⟨B,N,C,a,ε,p,n,D,L,hx,hC,hp,hd,hl,hn⟩ := test
  have hc := heat_field_compatible cut h
  have hb := heat_nested_rate hg hc hn hC hd hl
  have hs := heat_short_physical loc hg cut time h
  refine ⟨p,hp,fun δ hδ hδp => ?_⟩
  obtain ⟨b,eb⟩ := exists_nat_gt (4*(N+δ))
  exact ⟨n+b,heat_ope hc hm hs (by norm_num) hb hδp hδ hx eb⟩

#print axioms XuGap.EnergyUnits.heat_control

end EnergyUnits
end XuGap
