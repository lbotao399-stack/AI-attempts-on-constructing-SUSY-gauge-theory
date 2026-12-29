import XuGap.ActualStationaryRectangularRows948

/-! Literal original rectangular (5)–(7) graph, internal
projection and particle/hole end identities from the same
compressed inverse rows. The finite physical inverse itself
is never evaluated on a singular fine operator. -/
noncomputable section
namespace XuGap.ActualStationaryRectangularEnds948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualStationaryRectangularCompression948 XuGap.ActualStationaryRectangularRows948
variable {F G J:Type*} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J]

def internal (AF:Matrix J F ℂ) (B:Matrix F F ℂ) (K:Matrix F J ℂ):Matrix F F ℂ:=B*K*AF
def holeEnd (B:Matrix F F ℂ) (K:Matrix F J ℂ) (AG:Matrix J G ℂ) (H:Matrix G G ℂ):Matrix F G ℂ:=B*K*AG*H
def particleEnd (T:Matrix G J ℂ) (AF:Matrix J F ℂ):Matrix G F ℂ:=T*AF
def outputGraph (T:Matrix G J ℂ) (AG:Matrix J G ℂ) (H:Matrix G G ℂ):Matrix G G ℂ:= -(T*AG*H)

omit [DecidableEq F] [DecidableEq J] in
theorem internal_idem (AF:Matrix J F ℂ) (B:Matrix F F ℂ) (K:Matrix F J ℂ)
    (P:Matrix F F ℂ) (hK:P*K=K) (hA:K*(AF*B*P)=P):
    internal AF B K*internal AF B K=internal AF B K:=by
  have h1:K*(AF*B)*K=K:=by
    calc
      _=K*(AF*B)*(P*K):=by rw [hK]
      _=(K*(AF*B)*P)*K:=by simp only [Matrix.mul_assoc]
      _=K:=by rw [show K*(AF*B)*P=P by simpa only [Matrix.mul_assoc] using hA,hK]
  unfold internal
  calc
    _=B*(K*(AF*B)*K)*AF:=by simp only [Matrix.mul_assoc]
    _=_:=by rw [h1]

omit [DecidableEq J] in
theorem output_graph_exact (T:Matrix G J ℂ) (AG:Matrix J G ℂ) (H:Matrix G G ℂ)
    (hH:H*H=H) (hT:(1-H)*T=T) (hAG:T*(AG*(1-H))=1-H):
    (1-H)*outputGraph T AG H=outputGraph T AG H ∧
    outputGraph T AG H*H=outputGraph T AG H ∧
    T*AG=1-H-outputGraph T AG H:=by
  unfold outputGraph
  refine ⟨?_,?_,?_⟩
  · rw [Matrix.mul_neg,←Matrix.mul_assoc,←Matrix.mul_assoc,hT]
  · rw [Matrix.neg_mul,Matrix.mul_assoc (T*AG) H H,hH]
  · have h1:T*AG*(1-H)=1-H:=by simpa only [Matrix.mul_assoc] using hAG
    rw [Matrix.mul_sub,Matrix.mul_one] at h1
    rw [sub_neg_eq_add,←h1]
    abel

omit [DecidableEq G] in
theorem transfer_creation (AF:Matrix J F ℂ) (B:Matrix F F ℂ) (AG:Matrix J G ℂ)
    (K:Matrix F J ℂ) (T:Matrix G J ℂ)
    (hR:AF*B*K+AG*T=1):
    AF*(1-internal AF B K)=AG*particleEnd T AF:=by
  have h:=congrArg (fun A:Matrix J J ℂ=>A*AF) hR
  change (AF*B*K+AG*T)*AF=1*AF at h
  rw [Matrix.add_mul,Matrix.one_mul] at h
  unfold internal particleEnd
  rw [Matrix.mul_sub,Matrix.mul_one]
  have hh: AF-(AF*B*K)*AF=(AG*T)*AF:= sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using h.symm)
  simpa only [Matrix.mul_assoc] using hh

omit [DecidableEq F] [DecidableEq J] in
theorem removal_hole (B:Matrix F F ℂ) (K:Matrix F J ℂ) (AG:Matrix J G ℂ)
    (H:Matrix G G ℂ) (hK:K*(AG*(1-H))=0):
    B*K*AG=holeEnd B K AG H:=by
  have h:K*AG*(1-H)=0:=by simpa only [Matrix.mul_assoc] using hK
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at h
  unfold holeEnd
  calc
    _=B*(K*AG):=by rw [Matrix.mul_assoc]
    _=B*(K*AG*H):=congrArg (fun D=>B*D) h
    _=_:=by simp only [Matrix.mul_assoc]

omit [DecidableEq F] [Fintype G] [DecidableEq G] [DecidableEq J] in
theorem transferred_occupied (AF:Matrix J F ℂ) (B:Matrix F F ℂ) (K:Matrix F J ℂ)
    (T:Matrix G J ℂ) (P:Matrix F F ℂ) (hK:K*(AF*B*P)=P) (hT:T*(AF*B*P)=0):
    internal AF B K*(B*P)=B*P ∧ particleEnd T AF*(B*P)=0:=by
  unfold internal particleEnd
  constructor
  · calc
      _=B*(K*(AF*B*P)):=by simp only [Matrix.mul_assoc]
      _=_:=by rw [hK]
  · simpa only [Matrix.mul_assoc] using hT

end XuGap.ActualStationaryRectangularEnds948
end
#print axioms XuGap.ActualStationaryRectangularEnds948.internal_idem
#print axioms XuGap.ActualStationaryRectangularEnds948.output_graph_exact
#print axioms XuGap.ActualStationaryRectangularEnds948.transfer_creation
#print axioms XuGap.ActualStationaryRectangularEnds948.removal_hole
#print axioms XuGap.ActualStationaryRectangularEnds948.transferred_occupied
