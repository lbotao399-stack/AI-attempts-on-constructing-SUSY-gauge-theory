import XuGap.AxisMotion

/-!
# Moving core endomorphisms

On smooth vectors translations commute with the time generator,
the real spin charges and grading. An endomorphism of energy order
one varies strongly after evaluation on any fixed smooth vector.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable (y : Momentum)

omit [CompleteSpace H] in
theorem JointSpectrum.translate_norm (S : JointSpectrum H) (v : S.resolution.smooth) :
    ‖S.translate y v‖ = ‖v‖ := S.unitary _ _

def JointSpectrum.moveCore (S : JointSpectrum H) :
    Module.End ℂ S.resolution.smooth where
  toFun := S.translate y
  map_add' _ _ := Subtype.ext (map_add (S.move y) _ _)
  map_smul' z _ := Subtype.ext (map_smul (S.move y) z _)

def JointSpectrum.shiftCore (S : JointSpectrum H) (A : Module.End ℂ S.resolution.smooth) :
    Module.End ℂ S.resolution.smooth := S.moveCore y * A * S.moveCore (-y)

theorem ContinuumSector.shift_energy (v : S.resolution.smooth) :
    X.fields.susy.shiftEnergy (S.translate y v) = S.translate y (X.fields.susy.shiftEnergy v) := by
  rw [Superalgebra.shiftEnergy,LinearMap.add_apply,Module.End.one_apply,
    LinearMap.add_apply,Module.End.one_apply,X.momentum_shift]
  exact (map_add (S.moveCore y) _ _).symm

theorem ContinuumSector.shift_spin (z : ℂ) (v : S.resolution.smooth) :
    X.fields.susy.spin z (S.translate y v) = S.translate y (X.fields.susy.spin z v) := by
  simp only [Superalgebra.spin,Superalgebra.spinQ,Superalgebra.spinBar,
    LinearMap.add_apply,LinearMap.smul_apply,X.charge,X.chargeAdj]
  apply Subtype.ext
  simp only [JointSpectrum.translate, Submodule.coe_add,Submodule.coe_smul_of_tower,
    map_add,map_smul]

variable {Q A : Module.End ℂ S.resolution.smooth}

omit [CompleteSpace H] in
theorem JointSpectrum.shift_diff
    (hq : ∀ x u, Q (S.translate x u) = S.translate x (Q u)) (v : S.resolution.smooth) :
    oddDiff Q (S.shiftCore y A) v = S.translate y (oddDiff Q A (S.translate (-y) v)) := by
  rw [oddDiff_apply,oddDiff_apply]
  change Q (S.translate y (A (S.translate (-y) v))) -
    S.translate y (A (S.translate (-y) (Q v))) = _
  rw [hq,hq]
  exact (map_sub (S.moveCore y) _ _).symm

def ContinuumSector.shift_bounded
    (h : BoundedTime X.fields.susy.shiftEnergy A) :
    BoundedTime X.fields.susy.shiftEnergy (S.shiftCore y A) where
  tower k := S.shiftCore y (h.tower k)
  base := by rw [h.base]
  next k v := by
    change X.fields.susy.shiftEnergy (S.translate y (h.tower k (S.translate (-y) v))) =
      S.translate y (h.tower k (S.translate (-y) (X.fields.susy.shiftEnergy v))) +
      S.translate y (h.tower (k+1) (S.translate (-y) v))
    rw [X.shift_energy,h.next,X.shift_energy]
    exact map_add (S.moveCore y) _ _
  estimate k := by
    obtain ⟨C,hc,he⟩ := h.estimate k
    refine ⟨C,hc,fun v => ?_⟩
    change ‖S.translate y (h.tower k (S.translate (-y) v))‖ ≤ _
    rw [S.translate_norm]
    simpa only [S.translate_norm] using he (S.translate (-y) v)

theorem ContinuumSector.order_cont (h : OrderOne X.fields.susy.shiftEnergy Q)
    (v : S.resolution.smooth) :
    Continuous (fun y => (Q (S.translate y v) : H)) := by
  obtain ⟨C,_,hc⟩ := h
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp
    ((S.move_strong (X.fields.susy.shiftEnergy v)).tendsto x)).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) ht
  have he := hc (S.translate y v - S.translate x v)
  rw [map_sub,map_sub,X.shift_energy,X.shift_energy] at he
  exact he

#print axioms XuGap.JointSpectrum.translate_norm
#print axioms XuGap.ContinuumSector.shift_energy
#print axioms XuGap.ContinuumSector.shift_spin
#print axioms XuGap.JointSpectrum.shift_diff
#print axioms XuGap.ContinuumSector.order_cont

end XuGap
