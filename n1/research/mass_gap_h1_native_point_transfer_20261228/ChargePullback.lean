import D4Bridge.ChargeWords

/-! The compact Lorentz test map is onto, including its Haar factor. Hence the physical spinor action also determines the measured charge column. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

theorem compact_shape_onto (L : Momentum ≃ₗ[ℝ] Momentum) (f : SpaceTest)
    (hf : HasCompactSupport ⇑f) :
    ∃ h : SpaceTest, HasCompactSupport ⇑h ∧ actualShapePush L h = f := by
  let c := ((actualShapeJacobian L : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    have h := actualShapeJacobian_pos L
    unfold c
    exact_mod_cast h.ne'
  let h : SpaceTest := c⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.toContinuousLinearEquiv f
  have he (x : Momentum) : h x = c⁻¹ * f (L x) := rfl
  refine ⟨h,?_,?_⟩
  · have hh : (⇑h : Momentum → ℂ) = fun x => c⁻¹ * f (L x) := funext he
    rw [hh]
    exact (hf.comp_homeomorph L.toContinuousLinearEquiv.toHomeomorph).mul_left
  ext x
  rw [actualShapePush_apply,he,LinearEquiv.apply_symm_apply]
  exact mul_inv_cancel_left₀ hc (f x)

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ (Bool × W))
    (K : ActualOperators8Labels Z.fields) (A : ActualFreeFZAnchors Z.fields)
    (R : OriginalRealCompactTest → Bool → W →ₗ[ℂ] Module.End ℂ J.resolution.smooth)
    (read : ∀ f p w, R f p w = (Z.fields.smear (p,w) f.val).act)
    (tag : ∀ i, Z.fields.parity i = i.1)

local notation "LC" => ActualFreeLabelClosure.fromTagged Z.fields tag R read
local notation "CT" => actualFaithfulChart Z K A (LC)
local notation "FT" => actualFaithfulPointMultiplet Z.fields K A
local notation "VT" => ActualFaithfulFieldSpace Z.fields K A

variable (q : Fin 2 → Module.End ℂ W)
    (hq : ∀ i p w, K.qLabel i (p,w) = (!p,q i w))

variable (ρ : Λ →* Module.End ℂ W)
    (hCov : ∀ g i (f : SpaceTest), HasCompactSupport ⇑f → ∀ v : J.resolution.smooth,
      Z.action.transform g ((Z.fields.smear i f).act v) =
        (Z.fields.smear (i.1,ρ g i.2) (actualShapePush (Z.action.position g) f)).act
          (Z.action.transform g v))
    [MeasurableSpace Λ] (B : SpinKinematics Z.action)
    (columns : ∀ g i w, ρ g (q i w) = spinEval (B.matrix g (spinUnit i)) q (ρ g w))

include A read tag hq hCov in
theorem compact_column_read (hl : B.chargeLaw (Z := Z)) (g : Λ) (i : Fin 2)
    (p : Bool) (w : W) (f : SpaceTest) (hf : HasCompactSupport ⇑f) :
    (Z.fields.smear (!p,ρ g (q i w)) f).act =
      (Z.fields.smear (!p,spinEval (B.matrix g (spinUnit i)) q (ρ g w)) f).act := by
  obtain ⟨r,hr,rfl⟩ := compact_shape_onto (Z.action.position g) f hf
  let T := moveCore Z.action g
  let u := B.matrix g (spinUnit i)
  let r' := actualShapePush (Z.action.position g) r
  have cov (b : Bool) (x : W) (y : J.resolution.smooth) :
      T ((Z.fields.smear (b,x) r).act y) = (Z.fields.smear (b,ρ g x) r').act (T y) :=
    hCov g (b,x) r hr y
  have deriv : gradedDiff (Z.fields.susy.Q i) (Z.fields.smear (p,w) r).act p =
      (Z.fields.smear (!p,q i w) r).act := by
    simpa only [tag,hq] using K.qIdentity i (p,w) r hr
  have leg (y : J.resolution.smooth) : T (Z.fields.susy.Q i y) = Z.coreQ u (T y) :=
    (hl g i y).symm
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ : ∃ y, T y = x := ⟨_,Z.action.transform_inv g x⟩
  rw [← tagged_charge_read Z K A R read tag q hq p (ρ g w) r' hf u,← cov,← deriv]
  cases p <;> simp only [gradedDiff,oddDiff,Bool.false_eq_true,if_false,if_true,
    LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,map_add,map_sub,cov,leg]

#print axioms XuGap.NativeSchwartz.compact_shape_onto
#print axioms XuGap.NativeSchwartz.compact_column_read
end XuGap.NativeSchwartz
