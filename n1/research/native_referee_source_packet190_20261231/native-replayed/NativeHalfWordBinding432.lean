import NativeCAR432
import ActualHeatHalfWord432

/-! Bind the exact previously audited #2098 abstract finite right-word
formula to the original native source's actual Jordan-Wigner / Klein /
twoSides operators. This does not identify the paper's physical
overlap gluino or contact insertion with this word; that is separate. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate
set_option autoImplicit false
variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
theorem totalSign_star (r : State Q) : star (totalSign r)=totalSign r := by
  simp only [totalSign,star_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases r i <;> simp [signBit]

theorem klein_star : (klein Q)ᴴ=klein Q := by
  ext r s
  by_cases h : r=s
  · subst s
    simp [Matrix.conjTranspose_apply,klein,totalSign_star]
  · simp [Matrix.conjTranspose_apply,klein,h,Ne.symm h]

theorem adjoint_odd_klein (p : Bool) (i : Q) :
    (act p i)ᴴ*klein Q=-(klein Q*(act p i)ᴴ) := by
  rw [act_star,klein_odd,neg_neg]

/-- Exact source lower action of one slot, as left multiplication by the
previously audited finite formula A=-i K a_p. -/
theorem first_actualHalf (p : Bool) (i : Q) (M : Carrier Q) :
    first p i M=ActualHeatHalfWord432.left (klein Q) (act p i)*M := by
  rw [first_apply,ActualHeatHalfWord432.left,smul_mul_assoc]

/-- Exact source upper action of the opposite letter. The -i / +i phase
and adjoint are actual native holePhase and act_star. -/
theorem second_actualHalf (p : Bool) (i : Q) (M : Carrier Q) :
    secondSide (!p) i M=ActualHeatHalfWord432.right (klein Q) (act p i) p M := by
  rw [second_apply,ActualHeatHalfWord432.right,act_star]
  cases p <;> simp [holePhase,ActualHeatHalfWord432.sign]

def nativeWordMatrices (w : List (Bool × Q)) : List (Bool × Carrier Q) :=
  w.map (fun q => (q.1,act q.1 q.2))

def nativeLowerEnd (w : List (Bool × Q)) : Carrier Q :=
  ActualHeatHalfWord432.lowerWord (klein Q) (nativeWordMatrices w)

def nativeLowerAction : List (Bool × Q) → Carrier Q → Carrier Q
  | [],M => M
  | (p,i)::w,M => first p i (nativeLowerAction w M)

def nativeUpperAction : List (Bool × Q) → Carrier Q → Carrier Q
  | [],M => M
  | (p,i)::w,M => secondSide (!p) i (nativeUpperAction w M)

/-- Written order, rightmost first. No anticommuting reordering needed,
including repeated slots. -/
theorem native_lower_action (w : List (Bool × Q)) (M : Carrier Q) :
    nativeLowerAction w M=nativeLowerEnd w*M := by
  induction w with
  | nil => simp [nativeLowerAction,nativeLowerEnd,nativeWordMatrices,ActualHeatHalfWord432.lowerWord]
  | cons q w ih =>
    rcases q with ⟨p,i⟩
    simp only [nativeLowerAction,nativeLowerEnd,nativeWordMatrices,List.map_cons,
      ActualHeatHalfWord432.lowerWord]
    rw [first_actualHalf,ih]
    simp [nativeLowerEnd,nativeWordMatrices,Matrix.mul_assoc]

theorem native_upper_action (w : List (Bool × Q)) (M : Carrier Q) :
    nativeUpperAction w M=
      ActualHeatHalfWord432.upperWord (klein Q) (nativeWordMatrices w) M := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    rcases q with ⟨p,i⟩
    simp only [nativeUpperAction,nativeWordMatrices,List.map_cons,ActualHeatHalfWord432.upperWord]
    rw [second_actualHalf,ih]
    rfl

/-- Bind the previous finite grade-word proof to the native carrier. The
grade premise is on the ACTUAL matrix, not a freely assigned integer. -/
theorem native_upper_pair (w : List (Bool × Q)) (M : Carrier Q) (v : Bool)
    (hM : ActualHeatHalfWord432.Grade (klein Q) M v) :
    nativeUpperAction w M =
      ActualHeatHalfWord432.wordPhase v (nativeWordMatrices w) • (M*(nativeLowerEnd w)ᴴ) := by
  rw [native_upper_action]
  apply ActualHeatHalfWord432.whole_upper_pair _ _ _ _ klein_star klein_unit
  · intro q hq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    exact adjoint_odd_klein t.1 t.2
  · exact hM

/-- For disjoint slots the literal original CAR first actions anticommute;
one must not silently use this for repeated slots (where the contact
term can be nonzero). -/
theorem first_distinct_anticommute (p q : Bool) (i j : Q) (h : i≠j) :
    first p i * first q j + first q j * first p i=0 := by
  ext1 M
  rw [add_apply,first_first,first_first,← add_mul,act_other p q h,zero_mul,zero_apply]

#print axioms totalSign_star
#print axioms klein_star
#print axioms adjoint_odd_klein
#print axioms first_actualHalf
#print axioms second_actualHalf
#print axioms native_lower_action
#print axioms native_upper_action
#print axioms native_upper_pair
#print axioms first_distinct_anticommute
end TwistedVacuum
end
