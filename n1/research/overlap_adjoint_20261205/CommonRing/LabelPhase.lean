import XuGap.ActualFaithfulLabelPoint
import XuGap.NativeOriginalB7CompactDottedFields947

/-! The original odd label maps into the faithful quotient. The phase follows from the raw charge on one label. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ (Bool × W))
    (K : ActualOperators8Labels Z.fields) (A : ActualFreeFZAnchors Z.fields)
    (R : OriginalRealCompactTest → Bool → W →ₗ[ℂ] Module.End ℂ J.resolution.smooth)
    (read : ∀ f p w, R f p w = (Z.fields.smear (p,w) f.val).act)
    (tag : ∀ i, Z.fields.parity i = i.1)
local notation "FT" => actualFaithfulPointMultiplet Z.fields K A
local notation "VT" => ActualFaithfulFieldSpace Z.fields K A

include read tag in
theorem tagged_slot_read (f : OriginalRealCompactTest) (p t : Bool) (w : W) :
    (FT).smear f t (actualFaithfulLabel Z K A (p,w)) =
      if p = t then R f p w else 0 := by
  rw [actualFaithfulLabel_real,tag,read]

include read tag in
def taggedSlot (p : Bool) : W →ₗ[ℂ] (VT) where
  toFun w := actualFaithfulLabel Z K A (p,w)
  map_add' x y := by
    apply (FT).detects
    intro f t
    simp only [map_add,tagged_slot_read Z K A R read tag]
    split <;> simp
  map_smul' z x := by
    apply (FT).detects
    intro f t
    simp only [map_smul,RingHom.id_apply,tagged_slot_read Z K A R read tag]
    split <;> simp

include read tag in
theorem taggedSlot_eq (p : Bool) (u v : W) (h : ∀ f, R f p u = R f p v) :
    taggedSlot Z K A R read tag p u = taggedSlot Z K A R read tag p v := by
  apply (FT).detects
  intro f t
  change (FT).smear f t (actualFaithfulLabel Z K A (p,u)) =
    (FT).smear f t (actualFaithfulLabel Z K A (p,v))
  rw [tagged_slot_read Z K A R read tag,tagged_slot_read Z K A R read tag,h]

local notation "Raw" => actualFreeRawPointMultiplet Z.fields K A

omit [AddCommGroup W] [Module ℂ W] in
theorem label_dotted (i : Fin 2) (x : Bool × W) :
    (FT).bar i (actualFaithfulLabel Z K A x) =
      descentPhase • actualFaithfulLabel Z K A (K.barLabel i x) := by
  change (Raw).null.mkQ (actualFreePointBar Z.fields K i (Finsupp.single x 1)) =
    descentPhase • (Raw).null.mkQ (Finsupp.single (K.barLabel i x) 1)
  rw [actualFreePointBar,Finsupp.linearCombination_single,one_smul,← map_smul,
    Finsupp.smul_single,smul_eq_mul,mul_one]

include read tag in
theorem measured_charge (bar : Fin 2 → Module.End ℂ W)
    (hb : ∀ i p w, K.barLabel i (p,w) = (!p,bar i w))
    (u v : W) (h : ∀ f, R f false (bar 1 u) = R f false v) :
    (FT).rightHook.q (spinUnit 1) (taggedSlot Z K A R read tag true u) =
      descentPhase • taggedSlot Z K A R read tag false v := by
  rw [show (FT).rightHook.q (spinUnit 1) = (FT).bar 1 from spinColumn_unit (FT).bar 1]
  change (FT).bar 1 (actualFaithfulLabel Z K A (true,u)) = _
  rw [label_dotted,hb]
  exact congrArg (fun x : (VT) => descentPhase • x)
    (taggedSlot_eq Z K A R read tag false _ v h)

#print axioms XuGap.NativeSchwartz.tagged_slot_read
#print axioms XuGap.NativeSchwartz.taggedSlot
#print axioms XuGap.NativeSchwartz.taggedSlot_eq
#print axioms XuGap.NativeSchwartz.label_dotted
#print axioms XuGap.NativeSchwartz.measured_charge
end XuGap.NativeSchwartz
