import D4Bridge.TaggedThreshold
import XuGap.ActualTaggedOriginalSectorFromSources

/-! Linearity of a point matrix element in the original tagged field follows from the compact readings on both parity components. -/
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

def taggedLinear (p : Bool) : W →ₗ[ℂ] (VT) where
  toFun w := actualFaithfulLabel Z K A (p,w)
  map_add' u v := by
    apply (FT).detects
    intro f b
    rw [map_add]
    simp only [actualFaithfulLabel_real,tag,← read,map_add]
    split <;> simp
  map_smul' c w := by
    apply (FT).detects
    intro f b
    rw [map_smul]
    simp only [actualFaithfulLabel_real,tag,← read,map_smul,RingHom.id_apply]
    split <;> simp

def taggedMatrix (p : Bool) (x y : J.resolution.smooth) : W →ₗ[ℂ] ℂ :=
  ((CT).formAt x y).comp (taggedLinear Z K A R read tag p)

theorem tagged_matrix_read (p : Bool) (x y : J.resolution.smooth) (w : W) :
    taggedMatrix Z K A R read tag p x y w = (Z.fields.form (p,w)).read 0 x y :=
  faithful_sample Z K A (LC) (p,w) x y

#print axioms XuGap.NativeSchwartz.taggedLinear
#print axioms XuGap.NativeSchwartz.taggedMatrix
#print axioms XuGap.NativeSchwartz.tagged_matrix_read
end XuGap.NativeSchwartz
