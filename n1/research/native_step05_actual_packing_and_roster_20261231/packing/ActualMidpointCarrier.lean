import ActualMidpointPackedXY

/-! Explicit physical site-carrier equivalence. Its spin block is
identity on the positive half and the literal R on the reflected half. -/
namespace Paper.ActualMidpointCarrier
open Matrix Complex
open Paper.ActualWilsonHeatRows Paper.ActualMidReflection
open Paper.ActualPackedColorChannels Paper.ActualMidpointAssembleCross
open Paper.ActualMidpointPackedXY
noncomputable section
variable {N : ℕ+}

def siteEquiv (P : ℕ) (hP : 0<P) (hN : N.val=2*P) :
    Bool × HalfSite (N:=N) P ≃ Lattice N where
  toFun x := if x.1 then midReflect 3 x.2.val else x.2.val
  invFun x := if h : midPlus P 3 x then (false,⟨x,h⟩)
    else (true,⟨midReflect 3 x,(midReflect_changes_half P hP hN 3 x).mpr h⟩)
  left_inv := by
    rintro ⟨b,p⟩
    cases b
    · simp [p.property]
    · have h : ¬midPlus P 3 (midReflect 3 p.val) := by
        intro hh
        exact (midReflect_changes_half P hP hN 3 p.val).mp hh p.property
      simp [h,midReflect_twice]
  right_inv := by
    intro x
    by_cases h : midPlus P 3 x
    · simp [h]
    · simp [h,midReflect_twice]

/-- No multiplicity: literal underlying physical spin/color site index. -/
def componentEquiv (P : ℕ) (hP : 0<P) (hN : N.val=2*P) :
    Bool × HalfRow (N:=N) P ≃ Component N where
  toFun x := (siteEquiv P hP hN (x.1,x.2.1),x.2.2.1,x.2.2.2)
  invFun x := let y := (siteEquiv P hP hN).symm x.1
    (y.1,y.2,(x.2.1,x.2.2))
  left_inv := by
    rintro ⟨b,p,(s,a)⟩
    simp
  right_inv := by
    rintro ⟨x,s,a⟩
    simp

/-- The additional spin-coordinate change on the reindexed lattice. -/
def spinChange (P : ℕ) :
    Matrix (Bool × HalfRow (N:=N) P) (Bool × HalfRow (N:=N) P) ℂ :=
  fun i j => if i.1=j.1 ∧ i.2.1=j.2.1 ∧ i.2.2.2=j.2.2.2 then
    if i.1 then temporalR i.2.2.1 j.2.2.1
    else (1 : Matrix (Fin 4) (Fin 4) ℂ) i.2.2.1 j.2.2.1 else 0

theorem spinChange_unitary (P : ℕ) :
    (spinChange (N:=N) P)ᴴ * spinChange P = 1 := by
  classical
  ext i j
  rcases i with ⟨b,p,s,a⟩
  rcases j with ⟨c,q,t,d⟩
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
  -- Each Kronecker delta fixes the bit, site, and color of the summand.
  by_cases h : b=c ∧ p=q ∧ a=d
  · obtain ⟨rfl,rfl,rfl⟩ := h
    simp only [spinChange, Fintype.sum_prod_type]
    cases b
    · simp [Matrix.one_apply]
    · simpa [Matrix.mul_apply,Matrix.conjTranspose_apply] using
        congrFun (congrFun temporalR_unitary s) t
  · simp [spinChange,h,Matrix.one_apply]

/-- Matrix before spin change, in the exact physical reindexed carrier. -/
def reindexedH (P : ℕ) (hP : 0<P) (hN : N.val=2*P) (H : FieldOp N) :
    Matrix (Bool × HalfRow (N:=N) P) (Bool × HalfRow (N:=N) P) ℂ :=
  fun i j => H (componentEquiv P hP hN i) (componentEquiv P hP hN j)

theorem physicalPacked_similarity (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (H : FieldOp N) :
    (spinChange P)ᴴ * reindexedH P hP hN H * spinChange P = physicalPacked P H := by
  classical
  ext i j
  rcases i with ⟨b,p,s,a⟩
  rcases j with ⟨c,q,t,d⟩
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
  cases b <;> cases c
  all_goals
    simp [spinChange,reindexedH,componentEquiv,siteEquiv,physicalPacked,
      Paper.ActualMidpointDiagonalBlock.spinConj,Paper.ActualMidpointDiagonalBlock.spinBlock,
      Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type]

end
end Paper.ActualMidpointCarrier
#print axioms Paper.ActualMidpointCarrier.componentEquiv
#print axioms Paper.ActualMidpointCarrier.spinChange_unitary
#print axioms Paper.ActualMidpointCarrier.physicalPacked_similarity
