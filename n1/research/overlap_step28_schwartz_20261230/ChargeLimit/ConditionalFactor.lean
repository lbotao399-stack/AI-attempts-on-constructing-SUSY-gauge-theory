import ChargeLimit.ConditionalLinear

/-! Pull coarse coefficients through the conditional integral and combine finite rows. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

namespace Reads
variable {f g : Observable N} {r s : ℂ}

lemma sum {ι : Type} [Fintype ι] {f : ι → Observable N} {r : ι → ℂ}
    (h : ∀ i, Reads c P (f i) (r i)) :
    Reads c P (fun β U => ∑ i, f i β U) (∑ i, r i) := by
  have he (β : ℝ) (V : GaugeField N) : product β c (fun U => ∑ i, f i β U) V =
      fun F => ∑ i, product β c (f i β) V F := by
    funext F
    rw [product,Finset.mul_sum]
    rfl
  constructor
  · intro β hb V
    rw [he]
    exact continuous_finsetSum _ fun i _ => (h i).cont β hb V
  apply (CResponds.sum (fun i => (h i).response)).congr
  intro β hb t
  simp only [averageC,he,integral_finsetSum _ (fun i _ => (h i).integrable hb (P t)),Finset.sum_div]

lemma coarse (hf : Reads c P f r) (a : GaugeField N → ℂ)
    (ha : ContinuousAt (fun t => a (P t)) 0) :
    Reads c P (fun β U => f β U * a (fermionLinks U)) (r * a (P 0)) := by
  have he (β : ℝ) (V : GaugeField N) :
      product β c (fun U => f β U * a (fermionLinks U)) V =
        fun F => product β c (f β) V F * a V := by
    funext F
    rw [product,TreeHaar.product,← mul_assoc]
    rfl
  constructor
  · intro β hb V
    rw [he]
    exact (hf.cont β hb V).mul continuous_const
  apply (hf.response.mul ha).congr
  intro β hb t
  rw [averageC,averageC,he,integral_mul_const,div_mul_eq_mul_div]

lemma mul_const (hf : Reads c P f r) (s : ℂ) :
    Reads c P (fun β U => f β U * s) (r*s) :=
  hf.coarse (fun _ => s) continuousAt_const

lemma const_mul (hf : Reads c P f r) (s : ℂ) :
    Reads c P (fun β U => s * f β U) (s*r) := by
  simpa only [mul_comm s] using hf.mul_const s

lemma congr (hf : Reads c P f r)
    (he : ∀ β > 0, ∀ U, wilsonWeight β c U ≠ 0 → f β U = g β U) : Reads c P g r := by
  have h (β : ℝ) (hb : 0 < β) (V : GaugeField N) :
      product β c (f β) V = product β c (g β) V := by
    funext F
    by_cases hn : wilsonWeight β c (fill V F) = 0
    · simp [product,hn]
    rw [product,product,he β hb _ hn]
  constructor
  · intro β hb V
    rw [← h β hb]
    exact hf.cont β hb V
  apply hf.response.congr
  intro β hb t
  rw [averageC,averageC,h β hb]

end Reads

end Model

end ChargeLimit.Thermal
