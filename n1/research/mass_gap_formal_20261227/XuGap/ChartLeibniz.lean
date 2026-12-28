import XuGap.ChartPair

/-!
# The graded Leibniz rule on the multiplet's actual ordered pairs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {p q : Bool} {u v u' v' : V} {Q : ℝ → H →L[ℂ] H}
  (h : BandFamily J Q)
  (hu : ∀ d : ℝ, 0 < d → C.full u' d = bandAct (Q d) p (C.full u d))
  (hv : ∀ d : ℝ, 0 < d → C.full v' d = bandAct (Q d) q (C.full v d))

include h hu in
theorem MultipletChart.site_action (x : Spatial) {b : ℝ} (hb : 0 < b) :
    C.site e x u' b = chargedSlice e Q p (C.site e x u) b := by
  have hd := mul_pos hb e.property.1
  simp only [C.site_eq,JointSpectrum.atSite,chargedSlice,JointSpectrum.transport_apply,
    MultipletChart.scaledPoint,hu _ hd]
  exact (bandAct_sides (h.motion hd _).eq (h.motion hd _).symm.eq p _).symm

include h hu hv in
theorem MultipletChart.leibniz (s : x ≠ y) {b : ℝ} (hb : 0 < b) :
    bandAct (Q (b*e)) (p ^^ q) (C.pair e s u v b) =
      C.pair e s u' v b +
        (if p then -C.pair e s u v' b else C.pair e s u v' b) := by
  have hl := (C.pair_sum e s u' v).congr
    (fun _ hc => C.site_action e h hu x hc) (fun _ _ => rfl)
  have hr := (C.pair_sum e s u v').congr (fun _ _ => rfl)
    (fun _ hc => C.site_action e h hv y hc)
  have ha := h.product (C.pair_sum e s u v).series hl.1.series hr.1.series hb
  rw [← hl.2,← hr.2] at ha
  exact ha

#print axioms XuGap.MultipletChart.site_action
#print axioms XuGap.MultipletChart.leibniz

end XuGap
