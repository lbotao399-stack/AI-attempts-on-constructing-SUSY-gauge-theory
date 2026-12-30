import EnergyMarginal

/-!
# Reading one Borel energy window
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

open Ward XuGap
open scoped Classical
variable {T : Theory}

def window (s : Set ℝ) (p : FourMomentum) : ℂ := if p.1 ∈ s then 1 else 0

theorem window_bounded {s : Set ℝ} (hs : MeasurableSet s) : BoundedSymbol (window s) := by
  refine ⟨Measurable.ite (measurable_fst hs) measurable_const measurable_const, 1, fun p => ?_⟩
  unfold window
  split <;> simp

def proj (b : Base T) (s : Set ℝ) : T.H →L[ℂ] T.H := b.J.read (window s)

theorem window_mul {s t : Set ℝ} (b : Base T) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    proj b s * proj b t = proj b (s ∩ t) := by
  unfold proj
  rw [← b.J.mul (window_bounded hs) (window_bounded ht)]
  congr 1
  ext p
  simp only [window, mem_inter_iff]
  split_ifs <;> simp_all

theorem window_norm (b : Base T) (s : Set ℝ) (hs : MeasurableSet s) (x : T.H) :
    ‖proj b s x‖^2 = (Energy.marginal b x s).toReal := by
  rw [proj,b.J.square (window_bounded hs),Energy.marginal,Measure.map_apply measurable_fst hs]
  have e : (fun p => ‖window s p‖^2) = (Prod.fst ⁻¹' s).indicator (fun _ : FourMomentum => (1:ℝ)) := by
    funext p
    by_cases a : p.1 ∈ s <;> simp [a,window,indicator]
  rw [e,integral_indicator (measurable_fst hs)]
  simp [measureReal_def]

#print axioms GoT.Realization.window
#print axioms GoT.Realization.window_bounded
#print axioms GoT.Realization.proj
#print axioms GoT.Realization.window_mul
#print axioms GoT.Realization.window_norm
end GoT.Realization
