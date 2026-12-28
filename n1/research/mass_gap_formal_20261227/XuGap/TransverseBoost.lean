import XuGap.ReturningBoost

/-!
# Every transverse point is fixed at every real rapidity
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


theorem RestAxes.return_momentum (t : ℝ) (k : Momentum) :
    r.isom (Z.action.onMomenta (r.returnBoost t) k) =
      jointVector (forwardBoost (Real.exp t) (r.isom k)) := by
  change Z.action.onMomenta r.rot (Z.action.onMomenta (r.returnBoost t) k) = _
  rw [← Z.action.onMomenta_mul,returnBoost,mul_inv_cancel_left,Z.action.onMomenta_mul]
  exact congrArg jointVector
    (SpinKinematics.longitudinal_action (Real.exp_pos t) (B.backward t) (r.isom k))

theorem RestAxes.return_fixed (ht : w 0 = 0) (hp : ⟪w,spinRay u⟫_ℝ = 0) (t : ℝ) :
    Z.action.position (r.returnBoost t) w = w := by
  apply ext_inner_left ℝ
  intro y
  obtain ⟨k,rfl⟩ := (Z.action.onMomenta (r.returnBoost t)).surjective y
  rw [spinPair_all B,← r.isom.inner_map_map (Z.action.onMomenta (r.returnBoost t) k) w,
    r.return_momentum,transverse_pair (r.transverse ht hp).1 (r.transverse ht hp).2,
    r.isom.inner_map_map]

def LorentzAction.positionEntry (X : LorentzAction J Λ) (g : Λ) (j k : Fin 4) : ℂ :=
  X.position g (euclidAxis k) j

theorem euclidAxis_read (j k : Fin 4) : euclidAxis j k = if j = k then 1 else 0 := by
  simp [euclidAxis,EuclideanSpace.single_apply,eq_comm]

theorem euclidAxis_eq (j : Fin 4) : euclidAxis j = axis j := by
  ext k
  rw [euclidAxis_read,axis_read]

omit [MeasurableSpace Λ] [CompleteSpace H] in
theorem LorentzAction.position_read (X : LorentzAction J Λ) (g : Λ) (j : Fin 4) (w : Momentum) :
    (∑ k, X.positionEntry g j k * (w k:ℂ)) = (X.position g w j:ℂ) := by
  have h := congrArg (X.position g) (sum_axes w)
  simp only [map_sum,map_smul] at h
  have a := congrArg (EuclideanSpace.proj j : Momentum →L[ℝ] ℝ) h
  rw [map_sum] at a
  change ∑ k, w k * X.position g (axis k) j = X.position g w j at a
  rw [← a,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [positionEntry,euclidAxis_eq,Complex.ofReal_mul,mul_comm]

#print axioms XuGap.RestAxes.return_momentum
#print axioms XuGap.RestAxes.return_fixed
#print axioms XuGap.euclidAxis_read
#print axioms XuGap.euclidAxis_eq
#print axioms XuGap.LorentzAction.position_read

end XuGap
