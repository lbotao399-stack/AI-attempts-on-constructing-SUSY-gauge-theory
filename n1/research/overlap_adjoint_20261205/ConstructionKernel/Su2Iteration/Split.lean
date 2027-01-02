import Su2Iteration.Images

/-! Cutting the tower at any retained depth gives the same density and ordered transports. Heterogeneous equality identifies the equal periods on the two sides of the cut. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable (r : FixedRegulator) (j : ℕ)

theorem refined_add (i : ℕ) : refined r (j+i) = refined (refined r j) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.add_succ,refined,refined,ih]

theorem period_add (i : ℕ) : period r (j+i) = period (refined r j) i :=
  congrArg (fun s : FixedRegulator => s.geometry.n) (refined_add r j i)

theorem split_image (i : ℕ) :
    HEq (iterateBlock r (j+i))
      (fun D => iterateBlock r j (iterateBlock (refined r j) i D)) := by
  induction i with
  | zero => exact HEq.rfl
  | succ i ih =>
    have he {n l : ℕ} (hn : n = l) (f : Density n → Density r.geometry.n)
        (g : Density l → Density r.geometry.n) (h : HEq f g) :
        HEq (fun D => f (block (n:=n) D)) (fun D => g (block (n:=l) D)) := by
      subst l
      rw [eq_of_heq h]
    exact he (period_add r j i) _ _ ih

theorem split_links (i : ℕ) :
    HEq (coarsen r (j+i))
      (fun U => coarsen r j (coarsen (refined r j) i U)) := by
  induction i with
  | zero => exact HEq.rfl
  | succ i ih =>
    have he {n l : ℕ} (hn : n = l) (f : Config n → r.gaugeConfig)
        (g : Config l → r.gaugeConfig) (h : HEq f g) :
        HEq (fun U => f (path (n:=n) U)) (fun U => g (path (n:=l) U)) := by
      subst l
      rw [eq_of_heq h]
    exact he (period_add r j i) _ _ ih

theorem split_average (i : ℕ) :
    HEq (hierarchical r (j+i)) (fun U =>
      hierarchical r j (coarsen (refined r j) i U) * hierarchical (refined r j) i U) := by
  induction i with
  | zero =>
    have he (U : Config (period r j)) :
        hierarchical r j U = hierarchical r j U * (1 : Op (period r j)) :=
      (Matrix.mul_one _).symm
    exact heq_of_eq (funext he)
  | succ i ih =>
    have he {n l : ℕ} (hn : n = l) (f : Config n → Matrix r.slots (Slot n) ℂ)
        (g : Config l → Matrix r.slots (Slot l) ℂ) (h : HEq f g) :
        HEq (fun U => f (path (n:=n) U) * average (n:=n) U)
            (fun U => g (path (n:=l) U) * average (n:=l) U) := by
      subst l
      rw [eq_of_heq h]
    apply HEq.trans (he (period_add r j i) _ _ ih)
    apply heq_of_eq
    funext U
    exact Matrix.mul_assoc _ _ _

end XuGap.Su2Construction.Block
end
