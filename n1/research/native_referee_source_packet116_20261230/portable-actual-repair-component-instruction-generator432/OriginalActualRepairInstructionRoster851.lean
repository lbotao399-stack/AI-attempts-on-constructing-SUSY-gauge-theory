import OriginalActualRepairInstructionDistinct851
import Mathlib.Tactic

/-! Actual finite displacement and auxiliary-offset rosters in the
integer lift, not a newly independent site color. Every bounded
integer offset is encoded in a genuine Fin box and signed-axis
transforms preserve these complete rosters bijectively. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section

def RecordBall (R:ℕ):Type:={v:Index // ∀j,|v j|≤(R:ℤ)}
def RecordDisplacement (R:ℕ):Type:={v:RecordBall R // v.val≠0}

def recordOffsetEquiv (R:ℕ):(Fin 4→Fin (2*R+1))≃RecordBall R where
  toFun o:=⟨actualBoxOffset R o,fun j=>by
    unfold actualBoxOffset
    have h:((o j).val:ℤ)≤(2*R:ℕ):=by exact_mod_cast Nat.le_of_lt_succ (o j).isLt
    rw [abs_le]
    omega⟩
  invFun v:=fun j=>⟨(v.val j+(R:ℤ)).toNat,by
    have h:=abs_le.mp (v.property j)
    omega⟩
  left_inv o:=by
    funext j
    apply Fin.ext
    change (((o j).val:ℤ)-(R:ℤ)+(R:ℤ)).toNat=(o j).val
    simp
  right_inv v:=by
    apply Subtype.ext
    funext j
    unfold actualBoxOffset
    change (((v.val j+(R:ℤ)).toNat:ℕ):ℤ)-(R:ℤ)=v.val j
    have h:=abs_le.mp (v.property j)
    rw [Int.toNat_of_nonneg (by omega)]
    ring

instance (R:ℕ):Fintype (RecordBall R):=Fintype.ofEquiv _ (recordOffsetEquiv R)
instance (R:ℕ):Fintype (RecordDisplacement R):=by
  unfold RecordDisplacement
  classical infer_instance

def signedInverse (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(v:Index):Index:=
  fun j=>if e (p.symm j) then -(v (p.symm j)) else v (p.symm j)

theorem signedInverseLeft (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(v:Index):
    signedInverse p e (signedAxis p e v)=v:=by
  funext j
  change (if e (p.symm j) then -(if e (p.symm j) then -(v (p (p.symm j))) else v (p (p.symm j))) else
    (if e (p.symm j) then -(v (p (p.symm j))) else v (p (p.symm j))))=v j
  by_cases h:e (p.symm j) <;> simp [h]

theorem signedInverseRight (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(v:Index):
    signedAxis p e (signedInverse p e v)=v:=by
  funext j
  change (if e j then -(signedInverse p e v (p j)) else signedInverse p e v (p j))=v j
  unfold signedInverse
  simp only [Equiv.symm_apply_apply]
  by_cases h:e j <;> simp [h]

theorem signedInverseBound (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(v:Index)(R:ℕ)
    (h:∀j,|v j|≤(R:ℤ)):∀j,|signedInverse p e v j|≤(R:ℤ):=by
  intro j
  unfold signedInverse
  by_cases he:e (p.symm j) <;> simp [he,h]

def signedBallEquiv (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(R:ℕ):RecordBall R≃RecordBall R where
  toFun v:=⟨signedAxis p e v.val,signedAxisBound p e _ _ v.property⟩
  invFun v:=⟨signedInverse p e v.val,signedInverseBound p e _ _ v.property⟩
  left_inv v:=Subtype.ext (signedInverseLeft p e v.val)
  right_inv v:=Subtype.ext (signedInverseRight p e v.val)

theorem signedAxisNeZero (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(v:Index)(hv:v≠0):
    signedAxis p e v≠0:=by
  intro h
  apply hv
  have hh:=congrArg (signedInverse p e) h
  rw [signedInverseLeft] at hh
  have h0:signedInverse p e 0=0:=by funext j;simp [signedInverse]
  rw [h0] at hh
  exact hh

def signedDisplacementRead (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(R:ℕ)
    (v:RecordDisplacement R):RecordDisplacement R:=
  ⟨signedBallEquiv p e R v.val,signedAxisNeZero p e _ v.property⟩

def finiteColorRead (R:ℕ)(color:Index→Index→Fin 4)(x:Index)
    (v:RecordDisplacement R)(z:RecordBall R):Fin 4:=
  color v.val.val (x+z.val)

def finiteAuxRead {G:Type}(h R:ℕ)(aux:Index→G)(x:Index)(z:RecordBall R):G:=
  aux (h•x+z.val)

end
end XuGap.ActualRepairInstructionOrbit851
#print axioms XuGap.ActualRepairInstructionOrbit851.recordOffsetEquiv
#print axioms XuGap.ActualRepairInstructionOrbit851.signedBallEquiv
#print axioms XuGap.ActualRepairInstructionOrbit851.signedDisplacementRead
