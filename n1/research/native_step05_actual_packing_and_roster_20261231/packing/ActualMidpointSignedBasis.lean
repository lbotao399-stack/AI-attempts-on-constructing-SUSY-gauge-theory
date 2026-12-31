import ActualMidpointCarrier

/-! The literal temporal R is a real signed spin permutation. This
identifies the actual physical occupancy with native splitOcc exactly. -/
namespace Paper.ActualMidpointSignedBasis
open Matrix Complex
open Paper.ActualWilsonHeatRows Paper.ActualMidReflection
open Paper.ActualMidpointAssembleCross Paper.ActualMidpointCarrier
open Paper.ActualMidpointPackedXY
noncomputable section
variable {N : ℕ+}

def spinSwap : Fin 4≃Fin 4 :=
  (Equiv.swap 0 2).trans (Equiv.swap 1 3)

def spinSign (s : Fin 4) : ℂ := if s.val<2 then 1 else -1

theorem R_signed (i j : Fin 4) :
    temporalR i j = if i=spinSwap j then spinSign j else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [temporalR,gamma,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,
      spinSwap,spinSign,Equiv.swap_apply_def] <;> norm_num

theorem spinSwap_occ (s : Fin 4) :
    decide ((spinSwap s).val<2)= !(decide (s.val<2)) := by
  fin_cases s <;> decide

def signedPhysicalEquiv (P : ℕ) (hP : 0<P) (hN : N.val=2*P) :
    Bool × HalfRow (N:=N) P ≃ Component N :=
  let spinEquiv : Bool × HalfRow (N:=N) P ≃ Bool × HalfRow (N:=N) P :=
    { toFun := fun x => (x.1,x.2.1,(if x.1 then spinSwap x.2.2.1 else x.2.2.1),x.2.2.2)
      invFun := fun x => (x.1,x.2.1,(if x.1 then spinSwap.symm x.2.2.1 else x.2.2.1),x.2.2.2)
      left_inv := by
        rintro ⟨b,p,s,a⟩
        cases b <;> simp
      right_inv := by
        rintro ⟨b,p,s,a⟩
        cases b <;> simp }
  spinEquiv.trans (componentEquiv P hP hN)

def physicalSign (P : ℕ) (q : Bool × HalfRow (N:=N) P) : ℂ :=
  if q.1 then spinSign q.2.2.1 else 1

theorem physicalSign_sq (P : ℕ) (q : Bool × HalfRow (N:=N) P) :
    physicalSign P q * physicalSign P q=1 := by
  rcases q with ⟨b,p,s,a⟩
  cases b <;> simp [physicalSign,spinSign] <;> split_ifs <;> norm_num

theorem actual_occupancy (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (q : Bool × HalfRow (N:=N) P) :
    decide ((signedPhysicalEquiv P hP hN q).2.1.val<2) =
      if q.1 then !(decide (q.2.2.1.val<2)) else decide (q.2.2.1.val<2) := by
  rcases q with ⟨b,p,s,a⟩
  cases b <;> simp [signedPhysicalEquiv,componentEquiv,spinSwap_occ]

/-- Exact similarity without a sum, because physical R is a signed
permutation rather than a genuinely dense change of spin basis. -/
theorem physicalPacked_signed (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (H : FieldOp N) (i j : Bool × HalfRow (N:=N) P) :
    physicalPacked P H i j =
      physicalSign P i * H (signedPhysicalEquiv P hP hN i)
        (signedPhysicalEquiv P hP hN j) * physicalSign P j := by
  rcases i with ⟨b,p,s,a⟩
  rcases j with ⟨c,q,t,d⟩
  cases b <;> cases c
  all_goals
    simp [physicalPacked,physicalSign,signedPhysicalEquiv,componentEquiv,siteEquiv,
      Paper.ActualMidpointDiagonalBlock.spinConj,Paper.ActualMidpointDiagonalBlock.spinBlock,
      Matrix.mul_apply,Matrix.conjTranspose_apply,R_signed,spinSign,Finset.sum_ite_eq',
      mul_assoc]

end
end Paper.ActualMidpointSignedBasis
#print axioms Paper.ActualMidpointSignedBasis.R_signed
#print axioms Paper.ActualMidpointSignedBasis.actual_occupancy
#print axioms Paper.ActualMidpointSignedBasis.physicalPacked_signed
