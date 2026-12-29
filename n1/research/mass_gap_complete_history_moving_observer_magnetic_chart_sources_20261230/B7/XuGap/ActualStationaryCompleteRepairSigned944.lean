import XuGap.ActualStationaryCompleteRepairRead944

/-! Signed finite coefficient linearity on the literal complete
repair sample, then the same complete native raw tag/tree/link law.
Keep colour, mark, frame and priority variables inside every signed
coordinate. Integrability is the given actual complete observer
condition, not a fresh normalized interacting measure. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteRepairSigned944
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2)
open XuGap.ActualSU2HaarU01 (haar)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRepairRead944
open XuGap.ActualRepairInstructionJoint948

variable {C Aux G X:Type*}[Fintype C][DecidableEq C][Fintype Aux][DecidableEq Aux][Fintype G][Fintype X]
variable {n m:ℕ} {A B T:Type}[Fintype A][Fintype B][Fintype T]
variable {K:Type*}[Fintype K] {S O:Type*} {y:ℝ}

abbrev AuxObserver (len:C→ℕ) := Colours len→(Aux→G)→(X→SU2)→(X→ℝ)→ℂ

def AuxIntegrable (len:C→ℕ) (F:AuxObserver (Aux:=Aux) (G:=G) (X:=X) len):Prop:=
  (∀ c m g,Integrable (F c m g) (Measure.pi fun _ :X=>priorities)) ∧
  (∀ c m,Integrable (fun g:X→SU2=>∫ p:X→ℝ,F c m g p
    ∂(Measure.pi fun _ :X=>priorities)) (Measure.pi fun _ :X=>haar))

theorem repair_aux_const_mul (len:C→ℕ)
    (F:AuxObserver (Aux:=Aux) (G:=G) (X:=X) len) (a:ℂ):
    repairAuxRead len (fun c m g p=>a*F c m g p)=a*repairAuxRead len F:=by
  unfold repairAuxRead
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [integral_const_mul,mul_assoc]

theorem repair_aux_add (len:C→ℕ)
    (F G':AuxObserver (Aux:=Aux) (G:=G) (X:=X) len)
    (hF:AuxIntegrable len F)(hG:AuxIntegrable len G'):
    repairAuxRead len (fun c m g p=>F c m g p+G' c m g p)=
      repairAuxRead len F+repairAuxRead len G':=by
  unfold repairAuxRead
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have hI:∀ g:X→SU2,(∫ p:X→ℝ,F c m g p+G' c m g p
      ∂(Measure.pi fun _ :X=>priorities))=
      (∫ p:X→ℝ,F c m g p ∂(Measure.pi fun _ :X=>priorities))+
      (∫ p:X→ℝ,G' c m g p ∂(Measure.pi fun _ :X=>priorities)):=by
    intro g
    exact integral_add (hF.1 c m g) (hG.1 c m g)
  simp_rw [hI]
  rw [integral_add (hF.2 c m) (hG.2 c m)]
  ring

theorem repair_aux_finite_sum (len:C→ℕ) {L:Type*}[Fintype L]
    (F:L→AuxObserver (Aux:=Aux) (G:=G) (X:=X) len)
    (hF:∀ l,AuxIntegrable len (F l)):
    repairAuxRead len (fun c m g p=>∑ l,F l c m g p)=
      ∑ l,repairAuxRead len (F l):=by
  unfold repairAuxRead
  have hI:∀ c m g,(∫ p:X→ℝ,∑ l,F l c m g p
      ∂(Measure.pi fun _ :X=>priorities))=
        ∑ l,∫ p:X→ℝ,F l c m g p ∂(Measure.pi fun _ :X=>priorities):=by
    intro c m g
    exact integral_finset_sum Finset.univ (fun l _=>(hF l).1 c m g)
  have hJ:∀ c m,(∫ g:X→SU2,∑ l,∫ p:X→ℝ,F l c m g p
      ∂(Measure.pi fun _ :X=>priorities) ∂(Measure.pi fun _ :X=>haar))=
        ∑ l,∫ g:X→SU2,∫ p:X→ℝ,F l c m g p
          ∂(Measure.pi fun _ :X=>priorities) ∂(Measure.pi fun _ :X=>haar):=by
    intro c m
    exact integral_finset_sum Finset.univ (fun l _=>(hF l).2 c m)
  simp_rw [hI,hJ,Finset.sum_mul]
  let H (c:Colours len) (m:Aux→G) (l:L):ℂ:=
    (∫ g:X→SU2,∫ p:X→ℝ,F l c m g p
      ∂(Measure.pi fun _ :X=>priorities) ∂(Measure.pi fun _ :X=>haar))*
      (colourWeight len c:ℂ)*(markWeight m:ℂ)
  change (∑ c,∑ m,∑ l,H c m l)=∑ l,∑ c,∑ m,H c m l
  calc
    _=(∑ c,∑ l,∑ m,H c m l):=by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _=_:=Finset.sum_comm

theorem complete_repair_signed_const_mul
    (D:CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y)
    (len:C→ℕ) (F:O→AuxObserver (Aux:=Aux) (G:=G) (X:=X) len)
    (a:ℂ)(x:S):
    completeRepairRead D len (fun o c m g p=>a*F o c m g p) x=
      a*completeRepairRead D len F x:=by
  unfold completeRepairRead
  simp_rw [repair_aux_const_mul]
  exact complete_raw_const_mul D (fun o=>repairAuxRead len (F o)) a x

theorem complete_repair_signed_add
    (D:CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y)
    (len:C→ℕ) (F G':O→AuxObserver (Aux:=Aux) (G:=G) (X:=X) len)
    (hF:∀ o,AuxIntegrable len (F o))(hG:∀ o,AuxIntegrable len (G' o))
    (hFD:D.Adm (fun o=>repairAuxRead len (F o)))
    (hGD:D.Adm (fun o=>repairAuxRead len (G' o)))(x:S):
    completeRepairRead D len (fun o c m g p=>F o c m g p+G' o c m g p) x=
      completeRepairRead D len F x+completeRepairRead D len G' x:=by
  unfold completeRepairRead
  have h:∀ o,repairAuxRead len (fun c m g p=>F o c m g p+G' o c m g p)=
      repairAuxRead len (F o)+repairAuxRead len (G' o):=
    fun o=>repair_aux_add len (F o) (G' o) (hF o) (hG o)
  simp_rw [h]
  exact complete_raw_add D _ _ hFD hGD x

theorem complete_repair_signed_finite_sum
    (D:CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y)
    (len:C→ℕ) {L:Type*}[Fintype L]
    (F:L→O→AuxObserver (Aux:=Aux) (G:=G) (X:=X) len)
    (hF:∀ l o,AuxIntegrable len (F l o))
    (hFD:∀ l,D.Adm (fun o=>repairAuxRead len (F l o)))(x:S):
    completeRepairRead D len (fun o c m g p=>∑ l,F l o c m g p) x=
      ∑ l,completeRepairRead D len (F l) x:=by
  unfold completeRepairRead
  have h:∀ o,repairAuxRead len (fun c m g p=>∑ l,F l o c m g p)=
      ∑ l,repairAuxRead len (F l o):=
    fun o=>repair_aux_finite_sum len (fun l=>F l o) (fun l=>hF l o)
  simp_rw [h]
  exact complete_raw_finite_sum D _ hFD x

end XuGap.ActualStationaryCompleteRepairSigned944
end
#print axioms XuGap.ActualStationaryCompleteRepairSigned944.repair_aux_const_mul
#print axioms XuGap.ActualStationaryCompleteRepairSigned944.repair_aux_add
#print axioms XuGap.ActualStationaryCompleteRepairSigned944.repair_aux_finite_sum
#print axioms XuGap.ActualStationaryCompleteRepairSigned944.complete_repair_signed_const_mul
#print axioms XuGap.ActualStationaryCompleteRepairSigned944.complete_repair_signed_add
#print axioms XuGap.ActualStationaryCompleteRepairSigned944.complete_repair_signed_finite_sum
