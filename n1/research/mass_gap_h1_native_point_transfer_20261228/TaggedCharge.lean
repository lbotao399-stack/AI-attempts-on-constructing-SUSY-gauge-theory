import D4Bridge.LabelMatrix

/-! Linear extension of the individual charge identities to arbitrary spinors at a complex compact test. -/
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

def taggedTest (p : Bool) (f : SpaceTest) : W →ₗ[ℂ] Module.End ℂ J.resolution.smooth :=
  ((CT).readTest p f).comp (taggedLinear Z K A R read tag p)

theorem tagged_test_read (p : Bool) (f : SpaceTest) (hf : HasCompactSupport ⇑f) (w : W) :
    taggedTest Z K A R read tag p f w = (Z.fields.smear (p,w) f).act := by
  have h := actualFaithfulLabel_compact Z K A (LC) (p,w) f hf
  rw [tag] at h
  exact h

include hq read tag A in
theorem tagged_charge_read (p : Bool) (w : W) (f : SpaceTest) (hf : HasCompactSupport ⇑f)
    (u : WeylPair) :
    gradedDiff (Z.coreQ u) (Z.fields.smear (p,w) f).act p =
      (Z.fields.smear (!p,spinEval u q w) f).act := by
  have h (i : Fin 2) :
      gradedDiff (Z.fields.susy.Q i) (Z.fields.smear (p,w) f).act p =
      taggedTest Z K A R read tag (!p) f (q i w) := by
    rw [tagged_test_read Z K A R read tag (!p) f hf,← hq]
    simpa only [tag] using K.qIdentity i (p,w) f hf
  rw [← tagged_test_read Z K A R read tag (!p) f hf]
  simp only [ContinuumSector.coreQ,spinEval,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,← h]
  cases p <;> simp only [gradedDiff,oddDiff,Bool.false_eq_true,if_false,if_true,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub,smul_add] <;> abel

#print axioms XuGap.NativeSchwartz.taggedTest
#print axioms XuGap.NativeSchwartz.tagged_test_read
#print axioms XuGap.NativeSchwartz.tagged_charge_read
end XuGap.NativeSchwartz
