import ActualEvenResidualYear
import ActualSameTagFlatRead
/-! Extract the mixed coefficient of the actual *full* even owner
polynomial, and use the neutral projection only for local mixed
coefficient gauge covariance. No projection of the physical law.
Candidate. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Oath.SameTag
open Finset Fock Pastry Scree Haro Prism SU Matrix
open YM.CF.Scree.EvenSource
open scoped BigOperators Classical Matrix
variable {N B:Side}
variable (u0:Ket SU.Aux)(hu0:‖u0‖=1)
variable (F:Bool→Rock (mid N B)→Rock (mid N B)→Op SU.Slot)
variable (H:Rock (mid N B)→Rock (mid N B)→Op SU.Slot)
lemma allFlat_mixed_read (i j:Rock (mid N B))(a b:SU.Slot):
    portB (allFlat u0 F H) (true,(i,a)) (false,(j,b))=H i j a b:=by
  unfold allFlat
  rw [Prism.SameTag.port_add_exact]
  have hs:portB (∑ t:Bool,∑ p:Rock (mid N B),∑ q:Rock (mid N B),
      carsSame u0 t p q 1 (F t p q)) (true,(i,a)) (false,(j,b))=0:=by
    simp_rw [carsSame,taxiSame_one u0 hu0,lineSame,Prism.SameTag.port_finsum,
      Prism.SameTag.port_linear,Prism.SameTag.port_put_pair]
    apply sum_eq_zero
    intro t _
    cases t <;> simp
  rw [hs,add_zero]
  simp_rw [roll_P,lineY,Prism.SameTag.port_finsum,
    Prism.SameTag.port_linear,Prism.SameTag.port_put_pair]
  -- The old true,false tray injectivity is exact here; no ordered
  -- factor two because the native mixed emitter has a fixed order.
  rw [sum_eq_single i]
  swap
  · intro i' _ hi
    exact sum_eq_zero fun j' _=>sum_eq_zero fun a' _=>sum_eq_zero fun b' _=>by
      simp [gateY,hi,apply_ite]
  swap
  · simp
  rw [sum_eq_single j]
  swap
  · intro j' _ hj
    exact sum_eq_zero fun a' _=>sum_eq_zero fun b' _=>by simp [gateY,hj,apply_ite]
  swap
  · simp
  rw [sum_eq_single a]
  swap
  · intro a' _ ha
    exact sum_eq_zero fun b' _=>by simp [gateY,ha,apply_ite]
  swap
  · simp
  rw [sum_eq_single b] <;> simp [gateY]
lemma allFlat_mixed_norm(i j:Rock (mid N B))(a b:SU.Slot):
    ‖H i j a b‖≤‖allFlat u0 F H‖:=by
  rw [←allFlat_mixed_read u0 hu0 F H i j a b,port_eq,if_neg (by simp)]
  rw [norm_mul,show ‖parity (true,(i,a)) {(false,(j,b))}‖=1 from by simp [parity],one_mul]
  exact norm_entry ..

variable {I:Type*}[LinearOrder I][Fintype I]
lemma neutralProof_mixed_coeff (A:ribbon I)(i j:I):
    portB (phasePlus A).val (true,i) (false,j)=portB A.val (true,i) (false,j):=by
  rw [port_eq,port_eq,if_neg (by simp),if_neg (by simp),phasePlus_kept]
  have he:(true,i)≠(false,j):=by simp
  simp [phaseWeight,he,quarterRot,Urn.turn]

end YM.CF.Oath.SameTag
