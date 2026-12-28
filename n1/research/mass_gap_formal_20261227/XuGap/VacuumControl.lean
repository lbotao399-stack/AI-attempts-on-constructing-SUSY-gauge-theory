import XuGap.VacuumMeasure

/-!
# Absolute continuity tested at all bounded energy cutoffs
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

variable (μ : Measure Momentum)

/-- Fields annihilated on every spectral event of zero control measure. -/
def MultipletLabels.controlled : Submodule ℂ V where
  carrier := {v | ∀ E : ℝ, 0 ≤ E → ∀ s : Set Momentum, MeasurableSet s → μ s = 0 →
    S.select s (a.vector E v) = 0}
  zero_mem' := by intro E he s hs hz; rw [map_zero,map_zero]
  add_mem' := by
    intro v w h g E he s hs hz
    rw [map_add,map_add,h E he s hs hz,g E he s hs hz,add_zero]
  smul_mem' := by
    intro c v h E he s hs hz
    rw [map_smul,map_smul,h E he s hs hz,smul_zero]

theorem MultipletLabels.control_iff (v : V) :
    v ∈ a.controlled μ ↔ a.spectral v ≪ μ := by
  constructor
  · intro h
    refine Measure.AbsolutelyContinuous.mk (fun s hs hz => ?_)
    rw [MultipletLabels.spectral,Measure.sum_apply _ hs]
    refine ENNReal.tsum_eq_zero.mpr fun n => ?_
    have h' := hs.inter (energySlice_measurable n)
    rw [Measure.restrict_apply hs,S.four_event h',
      h n (Nat.cast_nonneg _) _ h' (measure_mono_null inter_subset_left hz)]
    simp
  intro h E he s hs hz
  have g := h (measure_mono_null (inter_subset_left (t := belowEnergy E)) hz)
  rw [← Measure.restrict_apply hs,a.spectral_cut he,S.four_event hs,ENNReal.ofReal_eq_zero] at g
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm g (sq_nonneg _)))

def MultipletLabels.axialMeasure :=
  Measure.sum (fun i : Fin 2 × Fin 2 => a.spectral (F.J i.1 i.2))

instance MultipletLabels.axial_finite : IsLocallyFiniteMeasure a.axialMeasure := by
  refine ⟨fun k => ⟨closedBall k 1,closedBall_mem_nhds k zero_lt_one,?_⟩⟩
  rw [MultipletLabels.axialMeasure,Measure.sum_apply _ measurableSet_closedBall,tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ => (isCompact_closedBall k 1).measure_lt_top

theorem MultipletLabels.axial_control (i j : Fin 2) :
    F.J i j ∈ a.controlled a.axialMeasure :=
  (a.control_iff _ _).mpr (Measure.absolutelyContinuous_of_le
    (Measure.le_sum (fun t : Fin 2 × Fin 2 => a.spectral (F.J t.1 t.2)) (i,j)))

#print axioms XuGap.MultipletLabels.control_iff
#print axioms XuGap.MultipletLabels.axial_control

end XuGap
