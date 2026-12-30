import RealWindow

/-!
# Projection restrictions and orthogonality of disjoint windows
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

open Ward XuGap Energy
variable {T : Theory}

theorem restrict_law (b : Base T) {s : Set ℝ} (m : MeasurableSet s) (x : T.H) :
    marginal b (proj b s x) = (marginal b x).restrict s := by
  haveI := b.J.finite x
  haveI := b.J.finite (proj b s x)
  unfold marginal
  ext1 t mt
  rw [Measure.restrict_apply mt]
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  change (marginal b _ t).toReal = (marginal b x (t ∩ s)).toReal
  rw [← window_norm b _ mt,← window_norm b _ (mt.inter m),← window_mul b mt m]
  rfl

theorem norm_mass (b : Base T) (x : T.H) :
    ‖x‖^2 = (marginal b x univ).toReal := by
  rw [← window_norm b _ MeasurableSet.univ, proj, show window univ = fun _ => 1 by
    ext p; simp [window], b.J.one]
  rfl

theorem window_ortho (b : Base T) {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (d : Disjoint s t) (x y : T.H) : ⟪proj b s x,proj b t y⟫_ℂ = 0 := by
  have r : (fun p => star (window s p)) = window s := by
    funext p
    unfold window
    split <;> simp
  change ⟪b.J.read (window s) x,b.J.read (window t) y⟫_ℂ = 0
  rw [b.J.starLaw (window_bounded hs),r]
  change ⟪x, (proj b s * proj b t) y⟫_ℂ = 0
  rw [window_mul b hs ht,disjoint_iff_inter_eq_empty.mp d,proj,
    show window ∅ = fun _ => 0 by ext p; simp [window], b.J.zero]
  simp

#print axioms GoT.Realization.restrict_law
#print axioms GoT.Realization.norm_mass
#print axioms GoT.Realization.window_ortho
end GoT.Realization
