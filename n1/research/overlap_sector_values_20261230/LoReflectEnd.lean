import LoTestSpan
import LoTurnDerivative
import LoFirstEnd

/-!
# Local reflection of Euclidean words gives the Lorentz conclusion
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzReflect

theorem pairings : PairingsClaim := by
  intro T G δ h
  refine ⟨_,h,fun v k => ?_⟩
  exact turn_derivative (test_span v k)

theorem extension : ReflectExtension := by
  intro T K F h
  apply LorentzFirst.weak_extension
  refine ⟨h.1,fun a => ?_⟩
  obtain ⟨δ,p,G,e,c,r,u⟩ := h.2 a
  exact ⟨δ,p,G,e,c,pairings r,u⟩

theorem group : ReflectGroup := by
  intro T K ι v F h d r
  exact LorentzGerm.group (v := v) (F := F) h ⟨d,fun i => ⟨(r i).1,extension (r i).2⟩⟩

#print axioms LorentzReflect.pairings
#print axioms LorentzReflect.extension
#print axioms LorentzReflect.group
end LorentzReflect
