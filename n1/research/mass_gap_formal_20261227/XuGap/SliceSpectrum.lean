import XuGap.ClockMotion

/-!
# The same joint measure in units of E
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

theorem rescaled_measurable (e : GapScale) : Measurable (rescaledMomentum e) := by
  have h : Continuous (rescaledMomentum e) := by unfold rescaledMomentum; fun_prop
  exact h.measurable

theorem BoundedSymbol.rescale {f : FourMomentum → ℂ} (hf : BoundedSymbol f) (e : GapScale) :
    BoundedSymbol (fun p => f (rescaledMomentum e p)) := by
  obtain ⟨B,hB⟩ := hf.2
  exact ⟨hf.1.comp (rescaled_measurable e),B,fun _ => hB _⟩

def JointSpectrum.rescale (e : GapScale) : JointSpectrum H where
  μ x := Measure.map (rescaledMomentum e) (S.μ x)
  finite x := by letI := S.finite x; infer_instance
  future x := by
    rw [Measure.map_apply (rescaled_measurable _) (measurableSet_lt measurable_fst measurable_snd.norm)]
    apply measure_mono_null _ (S.future x)
    intro p hp
    exact lt_of_not_ge (fun h => not_lt_of_ge (rescaled_future e p h) hp)
  read f := S.read (fun p => f (rescaledMomentum e p))
  one := S.one
  zero := S.zero
  scale z _ h := S.scale z (h.rescale e)
  sub h g := S.sub (h.rescale e) (g.rescale e)
  mul h g := S.mul (h.rescale e) (g.rescale e)
  starLaw h := S.starLaw (h.rescale e)
  cost h B hB := S.cost (h.rescale e) B (fun _ => hB _)
  measure h x := by
    rw [S.measure (h.rescale e),integral_map (rescaled_measurable _).aemeasurable
      h.1.aestronglyMeasurable]
  square h x := by
    rw [S.square (h.rescale e),integral_map (rescaled_measurable _).aemeasurable
      (h.1.norm.pow_const 2).aestronglyMeasurable]

theorem JointSpectrum.rescale_cut (e : GapScale) (r : ℝ) :
    (S.rescale e).cut r = S.cut ((e:ℝ)*r) := by
  apply congrArg S.read
  funext p
  simp [energySymbol,rescaledMomentum,div_le_iff₀ e.property.1,mul_comm r]

theorem JointSpectrum.rescale_band (e : GapScale) (j : ℕ) :
    (S.rescale e).resolution.band j = S.sliceWave e j 0 0 := by
  apply congrArg S.read
  funext p
  simp [scaledSymbol,translationWave,timePhase]

theorem JointSpectrum.rescale_origin (e : GapScale) :
    (S.rescale e).resolution.band 0 = S.cut e := by
  rw [S.rescale_band,S.wave_origin]

#print axioms XuGap.rescaled_measurable
#print axioms XuGap.BoundedSymbol.rescale
#print axioms XuGap.JointSpectrum.rescale_cut
#print axioms XuGap.JointSpectrum.rescale_band
#print axioms XuGap.JointSpectrum.rescale_origin

end XuGap
