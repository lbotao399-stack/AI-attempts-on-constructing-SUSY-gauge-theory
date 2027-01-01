import ChargeLimit.SignedGaussian

/-! Nonvanishing of the actual conditional massless vacuum with its Berezin orientation. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Signed
open Equation (Mark)
open Model (Smooth averageC)
open Tree (Tangent)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

open scoped ComplexOrder

def vacuum (V : GaugeField N) := berezinOn (Push.G (opposite N) V)

theorem oriented (h : Regular V) :
    vacuum V = gluinoIntegral (opposite N) V 0 0 * massIntegral N := by
  have he := gluino_berezin (opposite N) V h 0
  rw [massless] at he
  exact he

theorem cold (N : ℕ+) : vacuum (1:GaugeField N) ≠ 0 := by
  change vacuum (trivialField N) ≠ 0
  rw [oriented trivial_regular]
  exact mul_ne_zero (gluino_free (opposite N)).ne' mass_ne

lemma vac_cont (hc : IsCutoff c) (k : Tangent P A) :
    ContinuousAt (fun t => vacuum (P t)) 0 :=
  gaussian hc k berezinOn

lemma vac_ne (hc : IsCutoff c) (k : Tangent P A) :
    ∀ᶠ t in 𝓝 (0:ℝ), vacuum (P t) ≠ 0 :=
  (vac_cont hc k).eventually_ne (by rw [k.cold]; exact cold N)

lemma regular (hc : IsCutoff c) (k : Tangent P A) :
    ∀ᶠ t in 𝓝 (0:ℝ), Regular (P t) := by
  simpa only [Model.path,TreeHaar.product] using (Model.velocity k).regular hc

theorem positive (hc : IsCutoff c) (k : Tangent P A) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < gluinoIntegral (opposite N) (P t) 0 0 := by
  filter_upwards [regular hc k,vac_ne hc k] with t hr hn
  refine (gluino_nonneg _ _ hr).lt_of_ne (fun he => hn ?_)
  rw [oriented hr,← he,zero_mul]

end Signed

end ChargeLimit.Thermal
