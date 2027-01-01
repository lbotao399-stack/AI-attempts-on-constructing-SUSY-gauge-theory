import ChargeLimit.ConditionalComplex
import ChargeLimit.ConditionalMean

/-! Exact complex gauge averages. Continuity is required only of the undivided marked density along each fiber. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace CResponds
variable {f g : ℝ → ℝ → ℂ} {r s : ℂ}

lemma congr (hf : CResponds f r) (h : ∀ β > 0, ∀ t, f β t = g β t) : CResponds g r where
  zero := fun β hb => (h β hb 0).symm.trans (hf.zero β hb)
  smooth := fun β hb => (funext (h β hb) : f β = g β) ▸ hf.smooth β hb
  joint := hf.joint.congr' ((pos.filter_mono puncture).mono fun p hp => by rw [h _ hp])

lemma sum {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ → ℂ} {r : ι → ℂ}
    (h : ∀ i, CResponds (f i) (r i)) :
    CResponds (fun β t => ∑ i, f i β t) (∑ i, r i) where
  zero := fun β hb => by simp only [fun i => (h i).zero β hb,Finset.sum_const_zero]
  smooth := fun β hb => (HasDerivAt.fun_sum fun i _ => ((h i).smooth β hb).hasDerivAt).differentiableAt
  joint := by
    simp only [Finset.sum_div]
    exact tendsto_finsetSum _ fun i _ => (h i).joint

end CResponds

namespace Model

abbrev Observable (N : ℕ+) := ℝ → GaugeField (N*2) → ℂ

def product (β : ℝ) (c : SU2 → ℝ) (f : GaugeField (N*2) → ℂ) (V : GaugeField N)
    (F : Space N) := (wilsonWeight β c (fill V F):ℂ) * f (fill V F)

def averageC (β : ℝ) (c : SU2 → ℝ) (f : GaugeField (N*2) → ℂ) (V : GaugeField N) :=
  (∫ F, product β c f V F ∂law (Free N)) / (TreeHaar.density β c V:ℂ)

structure Reads (c : SU2 → ℝ) (P : ℝ → GaugeField N) (f : Observable N) (r : ℂ) : Prop where
  cont : ∀ β > 0, ∀ V, Continuous (product β c (f β) V)
  response : CResponds (fun β t => averageC β c (f β) (P t)) r

namespace Reads
variable {P : ℝ → GaugeField N} {f g : Observable N} {r s : ℂ}

lemma integrable (h : Reads c P f r) (hb : 0 < β) (V : GaugeField N) :
    Integrable (product β c (f β) V) (law (Free N)) :=
  (h.cont β hb V).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma add (hf : Reads c P f r) (hg : Reads c P g s) :
    Reads c P (fun β U => f β U + g β U) (r+s) := by
  have he (β : ℝ) (V : GaugeField N) : product β c (fun U => f β U + g β U) V =
      fun F => product β c (f β) V F + product β c (g β) V F := by
    funext F
    rw [product,mul_add]
    rfl
  constructor
  · intro β hb V
    rw [he]
    exact (hf.cont β hb V).add (hg.cont β hb V)
  apply (hf.response.add hg.response).congr
  intro β hb t
  rw [averageC,averageC,averageC,he,integral_add (hf.integrable hb _) (hg.integrable hb _),add_div]

end Reads
end Model

end ChargeLimit.Thermal
