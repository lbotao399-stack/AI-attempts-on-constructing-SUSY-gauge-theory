import XuGap.MultipletCurrents

/-!
# Both hook orbits from the smeared multiplet and its original supercharges
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

theorem MultipletLabels.right_orbit :
    HookOrbit F.rightHook (S.shellMotion X.ground) a.read a.rightCurrent
      (X.fields.susy.bandQ X.energy) (-1/(2*F.cX)) := by
  refine ⟨by simp [a.anomaly],F.rightHook.polarCurrent_eq _ _,
    fun _ he _ v u x => a.ray_motion he.le u x v,?_⟩
  intro E he _ i z x
  change S.fullShift E x (a.read (F.Q i (F.rightHook.currentCurl z)) E) = _
  change _ = bandAct _ true (S.fullShift E x (a.read _ E))
  rw [a.translate he.le,a.translate he.le,a.Q_odd (F.right_odd z) he.le]
  exact (JointSpectrum.move_action (fun y => (X.move_charges he.le i y).1) x _).2

theorem MultipletLabels.left_orbit :
    HookOrbit F.leftHook (S.shellMotion X.ground).reflect a.read a.leftCurrent
      (X.fields.susy.bandBar X.energy) (-1/(2*conj F.cX)) := by
  refine a.right_orbit.other a.anomaly (F.leftHook.polarCurrent_eq _ _) ?_
  intro E he _ i z x
  change S.fullShift E x (a.read (F.bar i (F.leftHook.currentCurl z)) E) = _
  change _ = bandAct _ true (S.fullShift E x (a.read _ E))
  rw [a.translate he.le,a.translate he.le,a.bar_odd (F.left_odd z) he.le]
  exact (JointSpectrum.move_action (fun y => (X.move_charges he.le i y).2) x _).2

theorem MultipletLabels.full_bands (A : CompressedSpinor H) (u : WeylPair) :
    (S.shellMotion X.ground).Carries ((S.shellMotion X.ground).orbit A u) ∧
    (S.shellMotion X.ground).reflect.Carries ((S.shellMotion X.ground).reflect.orbit A u) := by
  have h := S.carries X.ground (onRay A u)
  exact ⟨h,ShellTranslations.reflect_carries h⟩

variable {O W : Type} [Ring O] [Algebra ℂ O] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {v : ℂ} {R : ℝ}

/-- The only remaining motion data are the two families of two-site displacement
and boost calculations. Neither family includes the action of the tensor on a band. -/
def MultipletLabels.motion (hv : v ≠ 0)
    (hr : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      CircleData O W (S.shellMotion X.ground) R a.rightCurrent v w)
    (hl : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      CircleData O W (S.shellMotion X.ground).reflect R a.leftCurrent (conj v) w) :
    TensorMotion O W F X.energy X.fields.vacuum (S.shellMotion X.ground)
      a.read a.rightCurrent a.leftCurrent R v where
  joint := X.interior
  vacuum := by
    apply norm_eq_zero.mp
    exact le_antisymm ((X.energy.low 0 le_rfl _ X.ground).trans (by simp)) (norm_nonneg _)
  nonzero := hv
  first := a.right_orbit
  other := a.left_orbit
  rightBand u _ := (MultipletLabels.full_bands (X := X) a.rightCurrent u).1
  leftBand u _ := (MultipletLabels.full_bands (X := X) a.leftCurrent u).2
  rightData := hr
  leftData := hl

#print axioms XuGap.MultipletLabels.right_orbit
#print axioms XuGap.MultipletLabels.left_orbit
#print axioms XuGap.MultipletLabels.full_bands

end XuGap
