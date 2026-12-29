import Mathlib
namespace XuGap.NativeStationaryInverseJets947
noncomputable section
variable {R:Type*} [Ring R]

/-- Exact marked derivative of the actual finite inverse from
differentiated AB=I. No matrix commutation. -/
theorem inverse_first_jet (A B A₁ B₁:R) (hBA:B*A=1)
    (hJet:A*B₁+A₁*B=0):B₁= -(B*A₁*B):=by
  have h:=congrArg (fun X:R=>B*X) hJet
  change B*(A*B₁+A₁*B)=B*0 at h
  rw [mul_add,←mul_assoc B A B₁,hBA,one_mul,mul_zero] at h
  have h':B₁+B*A₁*B=0:=by simpa [mul_assoc] using h
  exact eq_neg_of_add_eq_zero_left h'

/-- Exact two independent marked derivatives. The both ordered
products are present even if the source indices later coincide. -/
theorem inverse_second_jet (A B A₁ A₂ A₁₂ B₁ B₂ B₁₂:R) (hBA:B*A=1)
    (hJet₁:A*B₁+A₁*B=0) (hJet₂:A*B₂+A₂*B=0)
    (hJet₁₂:A*B₁₂+A₁*B₂+A₂*B₁+A₁₂*B=0):
    B₁₂=B*A₁*B*A₂*B+B*A₂*B*A₁*B-B*A₁₂*B:=by
  have h1:=inverse_first_jet A B A₁ B₁ hBA hJet₁
  have h2:=inverse_first_jet A B A₂ B₂ hBA hJet₂
  have h:=congrArg (fun X:R=>B*X) hJet₁₂
  change B*(A*B₁₂+A₁*B₂+A₂*B₁+A₁₂*B)=B*0 at h
  simp only [mul_add,←mul_assoc B A B₁₂,hBA,one_mul,mul_zero] at h
  rw [h1,h2] at h
  calc
    B₁₂=B₁₂-0:=by rw [sub_zero]
    _=B₁₂-(B₁₂+B*(A₁*(-(B*A₂*B)))+B*(A₂*(-(B*A₁*B)))+B*(A₁₂*B)):=by rw [h]
    _=_:=by noncomm_ring

/-- The actual repeated same-link derivative retains the factor 2.
This is a coefficient identity only, not a claim that its physical
field-order contribution vanishes. -/
theorem inverse_same_mark_jet (A B A₁ A₁₁ B₁ B₁₁:R) (hBA:B*A=1)
    (hJet₁:A*B₁+A₁*B=0)
    (hJet₁₁:A*B₁₁+A₁*B₁+A₁*B₁+A₁₁*B=0):
    B₁₁=2*(B*A₁*B*A₁*B)-B*A₁₁*B:=by
  rw [inverse_second_jet A B A₁ A₁ A₁₁ B₁ B₁ B₁₁ hBA hJet₁ hJet₁ hJet₁₁]
  noncomm_ring

end
end XuGap.NativeStationaryInverseJets947
#print axioms XuGap.NativeStationaryInverseJets947.inverse_first_jet
#print axioms XuGap.NativeStationaryInverseJets947.inverse_second_jet
#print axioms XuGap.NativeStationaryInverseJets947.inverse_same_mark_jet
