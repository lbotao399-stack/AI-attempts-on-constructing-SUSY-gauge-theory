import XuGap.ReferenceAxes

/-!
# One point grading consistent with all homogeneous smeared fields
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

structure PointParity (R : PointLorentz C B) where
  sign : Module.End ℂ V
  test : ∀ i p v, F.smear i p (sign v) = if p then -F.smear i p v else F.smear i p v
  label : ∀ p v, Z.fields.parity (C.label p v) = p
  rotate : ∀ g v, R.act g (sign v) = sign (R.act g v)

variable (P : PointParity R)

theorem PointParity.invol (s : V) : P.sign (P.sign s) = s := by
  apply F.detects
  intro i p
  cases p <;> simp [P.test]

theorem PointParity.odd (j : Fin 2) (s : V) :
    P.sign (F.bar j s) = - F.bar j (P.sign s) := by
  apply F.detects
  intro i p
  cases p <;> simp [P.test,F.hbar]

theorem PointParity.polar (d : WeylPair) (s : V) :
    P.sign (F.rightHook.q d s) = - F.rightHook.q d (P.sign s) := by
  simp only [HookFrame.q,spinEval,PointMultiplet.rightHook,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,P.odd,smul_neg,neg_add]

theorem PointParity.translate (i j : Fin 2) (s : V) :
    P.sign (F.deriv i j s) = F.deriv i j (P.sign s) := by
  apply F.detects
  intro i p
  cases p <;> simp [P.test,F.hd]

theorem PointParity.vector (u : WeylPair) (s : V) :
    P.sign (F.nullD u s) = F.nullD u (P.sign s) := by
  simp only [PointMultiplet.nullD,LinearMap.sum_apply,HookFrame.p,PointMultiplet.rightHook,
    spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_sum,map_add,map_smul,P.translate]

theorem PointParity.even (e : P.sign s = s) : C.HasParity false s := by
  apply MultipletChart.parity_iff.mpr
  refine ⟨fun i => ?_,Or.inl (P.label _ _)⟩
  have h := P.test i true s
  rw [e,if_pos rfl] at h
  exact (smul_eq_zero.mp (show (2:ℂ) • F.smear i true s = 0 by
    rw [two_smul,← sub_neg_eq_add,← h,sub_self])).resolve_left two_ne_zero

include P in
theorem PointParity.axial (i j : Fin 2) : C.HasParity false (F.J i j) :=
  MultipletChart.parity_iff.mpr ⟨fun t => by simp [F.hJ],Or.inl (P.label _ _)⟩

#print axioms XuGap.PointParity.invol
#print axioms XuGap.PointParity.odd
#print axioms XuGap.PointParity.polar
#print axioms XuGap.PointParity.translate
#print axioms XuGap.PointParity.vector
#print axioms XuGap.PointParity.even
#print axioms XuGap.PointParity.axial

end XuGap
