import ActualOldNativeColorPathProductPrice432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
variable {I J K Read:Type}
structure ActualOldNativePathEnvelope432(A:ActualCountableColorPath I J Read) where
  value:∀i j,A.Path i j→Fin 3→Fin 3→ℝ
  nonneg:∀i j p c d,0≤value i j p c d
namespace ActualOldNativePathEnvelope432
def bank {A:ActualCountableColorPath I J Read}(E:ActualOldNativePathEnvelope432 A):ActualCountableColorPath I J Read where
  Path:=A.Path
  coeff i j p c d:=(E.value i j p c d:ℂ)
  lift:=A.lift
  reads:=A.reads
  weight:=A.weight
  weight_nonneg:=A.weight_nonneg

def mul {A:ActualCountableColorPath I J Read}{B:ActualCountableColorPath J K Read}
    (E:ActualOldNativePathEnvelope432 A)(F:ActualOldNativePathEnvelope432 B):ActualOldNativePathEnvelope432 (A.mul B) where
  value i k p c d:=∑e:Fin 3,E.value i p.1 p.2.1 c e*F.value p.1 k p.2.2 e d
  nonneg _ _ _ _ _:=Finset.sum_nonneg (fun e _=>mul_nonneg (E.nonneg _ _ _ _ _) (F.nonneg _ _ _ _ _))

def add {A:ActualCountableColorPath I J Read}(E F:ActualOldNativePathEnvelope432 A):ActualOldNativePathEnvelope432 A where
  value i j p c d:=E.value i j p c d+F.value i j p c d
  nonneg _ _ _ _ _:=add_nonneg (E.nonneg _ _ _ _ _) (F.nonneg _ _ _ _ _)

theorem mulBankCoeff {A:ActualCountableColorPath I J Read}{B:ActualCountableColorPath J K Read}
    (E:ActualOldNativePathEnvelope432 A)(F:ActualOldNativePathEnvelope432 B)
    (i:I)(k:K)(p:(A.mul B).Path i k)(c d:Fin 3):
    (E.mul F).bank.coeff i k p c d=(E.bank.mul F.bank).coeff i k p c d:=by
  change ((∑e:Fin 3,E.value i p.1 p.2.1 c e*F.value p.1 k p.2.2 e d:ℝ):ℂ)=_
  simp [ActualCountableColorPath.mul,bank,Matrix.mul_apply]


theorem productBound {A:ActualCountableColorPath I J Read}{B:ActualCountableColorPath J K Read}
    (E:ActualOldNativePathEnvelope432 A)(F:ActualOldNativePathEnvelope432 B)
    (i:I)(j:J)(k:K)(p:A.Path i j)(q:B.Path j k)
    (X Y:Matrix (Fin 3) (Fin 3) ℂ)
    (hx:∀c d,‖X c d‖≤E.value i j p c d)(hy:∀c d,‖Y c d‖≤F.value j k q c d)(c d:Fin 3):
    ‖(X*Y) c d‖≤(E.mul F).value i k ⟨j,p,q⟩ c d:=by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Finset.sum_le_sum (fun e _=>mul_le_mul (hx c e) (hy e d) (norm_nonneg _) (E.nonneg _ _ _ _ _))

theorem deltaProductBound {A:ActualCountableColorPath I J Read}{B:ActualCountableColorPath J K Read}
    (E dE:ActualOldNativePathEnvelope432 A)(F dF:ActualOldNativePathEnvelope432 B)
    (i:I)(j:J)(k:K)(p:A.Path i j)(q:B.Path j k)
    (X X' Y Y':Matrix (Fin 3) (Fin 3) ℂ)
    (hx:∀c d,‖X' c d‖≤E.value i j p c d)(hy:∀c d,‖Y c d‖≤F.value j k q c d)
    (t:ℝ)(ht:0≤t)
    (hX:∀c d,‖(X-X') c d‖≤t*dE.value i j p c d)
    (hY:∀c d,‖(Y-Y') c d‖≤t*dF.value j k q c d)(c d:Fin 3):
    ‖(X*Y-X'*Y') c d‖≤t*((dE.mul F).add (E.mul dF)).value i k ⟨j,p,q⟩ c d:=by
  rw [show X*Y-X'*Y'=(X-X')*Y+X'*(Y-Y') by noncomm_ring,Matrix.add_apply]
  refine (norm_add_le _ _).trans ?_
  have h1:‖((X-X')*Y) c d‖≤t*(dE.mul F).value i k ⟨j,p,q⟩ c d:=by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    change (∑e,‖(X-X') c e*Y e d‖)≤t*∑e,dE.value i j p c e*F.value j k q e d
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [norm_mul,←mul_assoc]
    exact mul_le_mul (hX c e) (hy e d) (norm_nonneg _) (mul_nonneg ht (dE.nonneg _ _ _ _ _))
  have h2:‖(X'*(Y-Y')) c d‖≤t*(E.mul dF).value i k ⟨j,p,q⟩ c d:=by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    change (∑e,‖X' c e*(Y-Y') e d‖)≤t*∑e,E.value i j p c e*dF.value j k q e d
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [norm_mul,←mul_left_comm]
    exact mul_le_mul (hx c e) (hY e d) (norm_nonneg _) (E.nonneg _ _ _ _ _)
  exact (add_le_add h1 h2).trans_eq (by simp [add];ring)
end ActualOldNativePathEnvelope432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativePathEnvelope432.productBound
#print axioms Step17Source.Occupied.Marked.ActualOldNativePathEnvelope432.deltaProductBound
