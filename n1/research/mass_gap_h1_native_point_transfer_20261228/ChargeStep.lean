import D4Bridge.ChargeDensity

/-! One compact letter of either parity propagates the charge identity. The field transformation also acts on the variation of that same letter. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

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

include A read tag hq hCov columns in
theorem compact_charge_step (g : Λ) (i : Fin 2) (p : Bool) (w : W) (f : SpaceTest)
    (hf : HasCompactSupport ⇑f) (v : J.resolution.smooth)
    (h : Z.coreQ (B.matrix g (spinUnit i)) (Z.action.transform g v) =
      Z.action.transform g (Z.fields.susy.Q i v)) :
    Z.coreQ (B.matrix g (spinUnit i)) (Z.action.transform g ((Z.fields.smear (p,w) f).act v)) =
      Z.action.transform g (Z.fields.susy.Q i ((Z.fields.smear (p,w) f).act v)) := by
  let T := moveCore Z.action g
  let u := B.matrix g (spinUnit i)
  let f' := actualShapePush (Z.action.position g) f
  have hf' : HasCompactSupport ⇑f' := actualPresectorShapePush_compact Z.action g f hf
  have cov (b : Bool) (x : W) (y : J.resolution.smooth) :
      T ((Z.fields.smear (b,x) f).act y) = (Z.fields.smear (b,ρ g x) f').act (T y) :=
    hCov g (b,x) f hf y
  have deriv : gradedDiff (Z.fields.susy.Q i) (Z.fields.smear (p,w) f).act p =
      (Z.fields.smear (!p,q i w) f).act := by
    simpa only [tag,hq] using K.qIdentity i (p,w) f hf
  have eq : T (gradedDiff (Z.fields.susy.Q i) (Z.fields.smear (p,w) f).act p v) =
      gradedDiff (Z.coreQ u) (Z.fields.smear (p,ρ g w) f').act p (T v) := by
    rw [deriv,tagged_charge_read Z K A R read tag q hq p (ρ g w) f' hf' u,cov,columns]
  change Z.coreQ u (T v) = T (Z.fields.susy.Q i v) at h
  change Z.coreQ u (T ((Z.fields.smear (p,w) f).act v)) =
    T (Z.fields.susy.Q i ((Z.fields.smear (p,w) f).act v))
  rw [cov]
  cases p <;> simp only [gradedDiff,oddDiff,Bool.false_eq_true,if_false,if_true,
    LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,map_add,map_sub,h,cov] at eq
  · exact (sub_left_inj.mp eq).symm
  · exact (add_right_cancel eq).symm

#print axioms XuGap.NativeSchwartz.compact_charge_step
end XuGap.NativeSchwartz
