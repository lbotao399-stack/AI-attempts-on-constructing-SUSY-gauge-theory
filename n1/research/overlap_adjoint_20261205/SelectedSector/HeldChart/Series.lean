import HeldChart.Lift

/-! The actual signed sum uses exactly the same measured branch choices at every parameter. No differentiability assumption is imposed on the moving integration domain. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set

variable {J ι E : Type} [Fintype J] [Fintype ι] [DecidableEq J] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coord : J × Fin 3 ≃ ι) (s : Finset J) (u : E) (U : E → J → SU2)
    (a : E → J → Fin 3 → ℝ) {g : ℝ} {S : Set (ι → ℝ)}
    {K : ℕ} {t D B C R : ℝ}

variable (hg : 0 < g) (hc : ∀ i, ContinuousAt (fun w => U w i) u)

open MagneticGrid GroupedPaths
variable (A : E → Matrix ι ι ℝ) (β : ℂ)
    (hp : (A u).PosDef) (re : 0 < β.re)

variable (bound : domain coord s u a g S) (hS : MeasurableSet S)

variable {I : Type} {P : I → Type} (L : ∀ i, Finset (P i)) (c : I → ℂ)
    (f : ∀ i, P i → S → E → (ι → ℝ) → ℂ)
    (F : ∀ i, P i → S → E → ℂ)
    (eq : ∀ i p, fixedLaw coord s u U a A β g (f i p) = F i p)

def value (g : ℝ) (w : E) (i : I) :=
  c i * ∑ p ∈ L i, physical coord s u U a A β g (f i p) w

def jets {n : ℕ} (v : Fin n → E) (w : E) (i : I) :=
  c i * ∑ p ∈ L i, ∫ z, KernelJets.reading (A u)⁻¹ β (F i p) w v z

include hg hp re hc bound hS eq in
theorem series_eq (v : Fin 0 → E) :
    value coord s u U a A β L c f g =ᶠ[𝓝 u] jets u A β L c F v := by
  filter_upwards [live_data coord s u U a hg hc A β hp re bound hS] with w hw
  funext i
  unfold value jets
  apply congrArg (c i * ·)
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← eq i p]
  exact (hw (f i p) v).2

include hg hp re hc bound hS eq in
theorem series (v : Fin 1 → E)
    (h : Summable (jets u A β L c F (Fin.tail v) u) ∧ Summable (jets u A β L c F v u) ∧
      HasDerivAt (fun x : ℝ => ∑' i, jets u A β L c F (Fin.tail v) (u + x • v 0) i)
        (∑' i, jets u A β L c F v u i) 0) :
    Summable (value coord s u U a A β L c f g u) ∧ Summable (jets u A β L c F v u) ∧
      HasDerivAt (fun x : ℝ => ∑' i, value coord s u U a A β L c f g (u + x • v 0) i)
        (∑' i, jets u A β L c F v u i) 0 := by
  have he := series_eq coord s u U a hg hc A β hp re bound hS L c f F eq (Fin.tail v)
  refine ⟨he.eq_of_nhds.symm ▸ h.1,h.2.1,h.2.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [line u (v 0) he] with x hx
  rw [hx]

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.value
#print axioms XuGap.HeldChart.jets
#print axioms XuGap.HeldChart.series_eq
#print axioms XuGap.HeldChart.series
