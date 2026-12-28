import XuGap.ActualNativeBandQReality
import XuGap.ActualNativeBandSignConvolution
namespace XuGap.ActualNativeQOperatorReality
noncomputable section
open scoped BigOperators
open XuGap.MagneticSpin947 XuGap.ActualNativeBandHaar XuGap.ActualNativeBandSignHaar
open XuGap.ActualNativeBandSpinReality XuGap.ActualNativeBandQReality
open XuGap.ActualNativeBandSignConvolution XuGap.ActualNativeBandOperatorMoments
open UnitAddTorus

theorem spinSign_rev (i:Fin 4):spinSign (Fin.rev i)= -spinSign i:=by
  fin_cases i
  · change spinSign (3:Fin 4)= -spinSign 0
    norm_num [spinSign,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠2 by decide]
  · change spinSign (2:Fin 4)= -spinSign 1
    norm_num [spinSign,show (1:Fin 4)≠0 by decide,show (1:Fin 4)≠2 by decide]
  · change spinSign (1:Fin 4)= -spinSign 2
    norm_num [spinSign,show (1:Fin 4)≠0 by decide,show (1:Fin 4)≠2 by decide]
  · change spinSign (0:Fin 4)= -spinSign 3
    norm_num [spinSign,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠2 by decide]

theorem QOp_spinJ_basis (k:ℕ) (n:HIndex) (j:Fin 4):
    spinJ (QOp k n (basisSpin j))=QOp k n (spinJ (basisSpin j)):=by
  apply PiLp.ext
  intro i
  rw [spinJ_entry,spinJ_basis,map_smul,PiLp.smul_apply,smul_eq_mul]
  have h:=signHaar_coeff_reality k i (Fin.rev j) n
  rw [Fin.rev_rev,←QOp_entry,←QOp_entry,entryCLM_apply,entryCLM_apply] at h
  rw [h]
  push_cast
  simp only [spinSign_rev,Complex.ofReal_neg]
  have hs:=spinSign_sq j
  calc
    _=(spinSign i:ℂ)*(((spinSign j:ℂ)*(spinSign j:ℂ))*star (QOp k n (basisSpin j) (Fin.rev i))):=by rw [hs,one_mul]
    _=_:=by ring

theorem QOp_spinJ (k:ℕ) (n:HIndex) (v:Spin):
    spinJ (QOp k n v)=QOp k n (spinJ v):=by
  have basis_expansion:v=∑ l:Fin 4,(v l) • basisSpin l:=by
    apply PiLp.ext
    intro a
    change v a=(EuclideanSpace.proj a) (∑ l:Fin 4,(v l) • basisSpin l)
    rw [map_sum]
    simp [basisSpin,map_smul,EuclideanSpace.single_apply,Finset.sum_ite_eq,eq_comm]
  conv_lhs => rw [basis_expansion]
  conv_rhs => rw [basis_expansion]
  simp_rw [map_sum,spinJ_sum_actual,map_smul,spinJ_smul,QOp_spinJ_basis]
  rw [map_sum]
  simp only [map_smul]
end
end XuGap.ActualNativeQOperatorReality
#print axioms XuGap.ActualNativeQOperatorReality.spinSign_rev
#print axioms XuGap.ActualNativeQOperatorReality.QOp_spinJ_basis
#print axioms XuGap.ActualNativeQOperatorReality.QOp_spinJ
