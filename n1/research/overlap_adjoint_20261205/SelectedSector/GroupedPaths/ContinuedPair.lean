import GroupedPaths.PhysicalArguments

/-! The two orientations coexist only inside a single list. Different lists retain their original order. The price identity precedes every row estimate. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948
variable {Ω f c : Type} {α : ℝ} [Fintype f] [DecidableEq f]

variable {n : Type}

def continuation (side : n → ActualList) (A : Paths Ω α n n) : Paths Ω α n n :=
  ⟨fun i j => if side i = side j then
      ((A.scale (1/2)).add (A.transpose.scale (-1/2))).get i j
    else A.get i j⟩

theorem continuation_read (side : n → ActualList) (A : Paths Ω α n n)
    (ha : 0 ≤ α) (x : Ω) (i j : n) :
    (continuation side A).read x i j = continuedPair side (A.read x) i j := by
  by_cases h : side i = side j
  · have e : (continuation side A).read x i j =
        ((A.scale (1/2)).add (A.transpose.scale (-1/2))).read x i j := by
      simp only [Paths.read, continuation, if_pos h]
    rw [e, Paths.add_read _ _ ha, Paths.scale_read _ _ ha, Paths.scale_read _ _ ha,
      Paths.transpose_read, continuedPair_same _ _ _ _ h]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
    ring
  · simp only [continuedPair_mixed _ _ _ _ h, Paths.read, continuation, if_neg h]

theorem continuation_price (side : n → ActualList) (A : Paths Ω α n n) (i j : n) :
    (continuation side A).price i j =
      if side i = side j then (A.price i j + A.price j i)/2 else A.price i j := by
  by_cases h : side i = side j
  · have e : (continuation side A).price i j =
        ((A.scale (1/2)).add (A.transpose.scale (-1/2))).price i j := by
      simp only [Paths.price, continuation, if_pos h]
    rw [e, if_pos h, Paths.add_price, Paths.scale_price, Paths.scale_price,
      Paths.transpose_price]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
    norm_num [norm_div]
    ring
  · simp only [Paths.price, continuation, if_neg h]

def pairPaths (Pplus J Pc Pminus P M Mc : Paths Ω α f f) :
    Paths Ω α (ActualSlots f) (ActualSlots f) :=
  continuation actualSide (ordered (removal Pminus P) M Mc (creation Pplus J Pc))

theorem pair_read (Pplus J Pc Pminus P M Mc : Paths Ω α f f) (ha : 0 ≤ α) (x : Ω)
    (compP : Pc.read x = 1 - P.read x) (compM : Mc.read x = 1 - M.read x)
    (i j : ActualSlots f) :
    (pairPaths Pplus J Pc Pminus P M Mc).read x i j =
    continuedPair actualSide (orderedContract (M.read x)
      (actualCreation (Pplus.read x) (J.read x) (P.read x))
      (actualRemoval (Pminus.read x) (P.read x))) i j := by
  rw [pairPaths, continuation_read _ _ ha, ordered_read _ _ _ _ ha _ compM,
    creation_read _ _ _ _ ha _ compP, removal_read]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.continuation
#print axioms XuGap.GroupedPaths.continuation_read
#print axioms XuGap.GroupedPaths.continuation_price
#print axioms XuGap.GroupedPaths.pairPaths
#print axioms XuGap.GroupedPaths.pair_read
