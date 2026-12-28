import XuGap.SourceWeights

/-!
# Weights of the physical first descendant before collision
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

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)
variable {P : PointParity R} {W : PointRotation (F.rightHook.q (spinUnit 1))}
  (h : R.Weights) {D : LeftCasimir P W}
variable (A : DottedContent D)

structure LeftCurrent (W : PointRotation (F.rightHook.q (spinUnit 1))) : Prop where
  first : W.act (F.J 0 0) = (1/2:ℂ) • F.J 0 0
  commute : ∀ d s, W.act (F.rightHook.q d s) = F.rightHook.q d (W.act s)

omit [MeasurableSpace Λ] in
theorem LeftCurrent.ray (a : LeftCurrent W) :
    W.act (F.rayCurrent (spinUnit 0)) = (1/2:ℂ) • F.rayCurrent (spinUnit 0) := by
  have b : F.axialState (spinUnit 0,conj (spinUnit 0)) = F.J 0 0 := by
    have e : conj (spinUnit 0) = spinUnit 0 := by ext i; simp [spinUnit,Pi.single_apply]
    rw [e,PointMultiplet.axialState,PointMultiplet.axialForm,spinColumn_unit,spinColumn_unit]
    rfl
  rw [F.ray_polar,b,map_smul,a.commute,a.first,map_smul,smul_comm]

theorem PointParity.current (P : PointParity R) (u : WeylPair) :
    P.sign (F.rayCurrent u) = -F.rayCurrent u := by
  apply F.detects
  intro f q
  have a : F.smear f false (F.rayCurrent u) = 0 := F.current_odd u f
  cases q <;> simp [P.test,a]

theorem boost_logarithm (t j : ℝ) :
    boostFactor (Real.exp (-t)) j = (Real.exp (t*j):ℂ) := by
  rw [boostFactor,one_div,← Real.exp_neg,neg_neg,Real.log_exp]

variable (R)

theorem RestAxes.current :
    R.act r.rot (F.rayCurrent u) = F.rayCurrent (spinUnit 0) := by
  rw [F.ray_polar,F.ray_polar,map_smul,R.right,R.axial,dottedMap_conj,r.first]

theorem PointLorentz.pull_current (t : ℝ) :
    R.pull t (F.rayCurrent (spinUnit 0)) =
      (Real.exp (t*(3/2)):ℂ) • F.rayCurrent (spinUnit 0) := by
  have a : boostFactor (Real.exp (-t)) (1/2) • B.matrix (B.forward t) (spinUnit 0) =
      spinUnit 0 := by
    rw [B.forward_symbol,(longSpin_standard _).1,boost_logarithm,show t*(1/2) = t/2 by ring,
      smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
  apply R.injective (B.forward t)
  rw [PointLorentz.pull,R.undo,map_smul,← boost_logarithm]
  exact R.ray a

#print axioms XuGap.LeftCurrent.ray
#print axioms XuGap.PointParity.current
#print axioms XuGap.boost_logarithm
#print axioms XuGap.RestAxes.current
#print axioms XuGap.PointLorentz.pull_current

end XuGap
