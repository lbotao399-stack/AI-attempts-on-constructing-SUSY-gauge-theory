import XuGap.LocalOddFrame
import XuGap.ScaledInterior

/-!
# The timelike vacuum columns of a spatially extended word

A rotation need not preserve the sites. Both rotations are taken
before applying spacelike locality on the original vacuum vector.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H L ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {X : ContinuumSector S L ι} {e : GapScale} {m : ℕ} {C : ℝ}
    {Y : ℕ → H →L[ℂ] H} {f : ContDiffBump (0:ℝ)}

variable {w : LiftGrowth (S.cut e) Y m C} (a : LocalColumns X w f)

theorem ContinuumSector.column_vacuum (X : ContinuumSector S L ι)
    (w : LiftGrowth (S.cut e) Y m C) (f : ContDiffBump (0:ℝ)) :
    ((S.rescale e).spatialAt 1).P {p | p.1 ≤ 1} (X.vacColumn w f) =
      timeAverage f (S.oddCuts X.ground e).forward.U (Y 0 X.fields.vacuum) := by
  have h := X.column_average w f 0
  rw [ContinuumSector.columnAt,oddPlace,map_zero,smul_zero,S.transport_zero,S.transport_zero] at h
  rw [(S.rescale e).spatial_energy,S.rescale_cut,mul_one,ContinuumSector.vacColumn,
    ← ContinuousLinearMap.mul_apply,h,ContinuousLinearMap.integral_apply
      (timeAverage_integrable f (clockMotion_cont _ _ _ _)),
    timeAverage_apply f (S.oddCuts X.ground e).forward.cont]
  apply integral_congr_ae
  filter_upwards with t
  rw [ContinuousLinearMap.smul_apply,clockMotion,ContinuousLinearMap.mul_apply,
    S.clock_vacuum X.ground,ContinuousLinearMap.mul_apply]
  rfl

variable [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L]
    (hc : ∀ p, Continuous fun g => X.action.momentum g p)

include a hc in
theorem LocalColumns.orbit :
    Nonempty (VacuumOrbit ((S.rescale e).spatialAt 1) 24
      (X.vacColumn w f) (X.vacColumn (w.starred (S.cut_star _)) f)) := by
  obtain ⟨r,hu,ht,hr⟩ := X.action.rotation_chart hc
  refine ⟨{
    V := fun x y => (X.action.motion (r (x,y))).W
    unit := fun z => ?_
    strong := fun z => (X.action.continuous z).continuousAt.comp ht
    cov := ?_
    far := ?_
  }⟩
  · change (X.action.motion (r 0)).W z = z
    rw [hu,X.action.one]
  · intro x y _ s hs
    rw [(S.rescale e).spatial_one,(S.rescale e).spatial_one,measureReal_def,measureReal_def]
    have hp := ((X.action.rescale e).motion (r (x,y))).push hs (X.vacColumn w f)
    change (S.rescale e).μ ((X.action.motion (r (x,y))).W (X.vacColumn w f)) s =
      (S.rescale e).μ (X.vacColumn w f) (X.action.momentum (r (x,y)) ⁻¹' s) at hp
    rw [hp,hr]
    rfl
  intro x y _ x' y' _ u v h
  simp only [S.scaled_spatial]
  exact (a.rotated _ _ (hr (x,y)) u).exchange (columnRegion_apart h e)
    (a.rotated _ _ (hr (x',y')) v)

def LocalColumns.interior (a : LocalColumns X w f)
    (hc : ∀ p, Continuous fun g => X.action.momentum g p) (hf : 4*1*f.rOut ≤ 1) :
    InteriorFrame H where
  T := (S.rescale e).spatialAt 1
  R := 24
  b := Y 0 X.fields.vacuum
  v := X.vacColumn w f
  w := X.vacColumn (w.starred (S.cut_star _)) f
  orbit := (a.orbit hc).some
  flow := (S.oddCuts X.ground e).forward
  f := f
  short := hf
  smear := X.column_vacuum w f
  subset := (S.rescale e).spatial_subset_apply
  comm s hs t x := by
    rw [(S.rescale e).spatial_event,← ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.mul_apply]
    exact congrArg (fun D : H →L[ℂ] H => D x)
      (S.borel_commute ((spectralEvent_bounded hs).rescale e)
        ((scaledClock e 0).phase_bounded t)).eq

include a hc in
theorem LocalColumns.strict (hf : 4*1*f.rOut ≤ 1) :
    Tendsto (fun E => ‖((S.rescale e).spatialAt 1).P (boostedInterior E)
      (Y 0 X.fields.vacuum)‖ / E) (𝓝[>] 0) (𝓝 0) :=
  (a.interior hc hf).strict

#print axioms XuGap.ContinuumSector.column_vacuum
#print axioms XuGap.LocalColumns.orbit
#print axioms XuGap.LocalColumns.strict

end XuGap
