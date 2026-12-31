import PhysicalWaveAmplitude

/-! Some exact point-level clauses directly from the concrete data.
These proofs are independent of the still-uncompiled analytic free
Wick positivity and classical-quotient descent proofs. -/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeDag LatticeDag.FieldNodes GoT
namespace LinearJets.RadialGaussian

theorem wickRec_translate {k : ℕ} (x : Fin k → R4) (y : R4)
    (n : ℕ) (l : List (Tagged k)) :
    wickRec (fun i => x i + y) n l = wickRec x n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a l =>
      simp only [wickRec]
      apply Finset.sum_congr rfl
      intro i _
      split
      · rw [add_sub_add_right_eq_sub,ih]
      · rfl

theorem wickWord_translate {k : ℕ} (x : Fin k → R4) (y : R4)
    (w : Fin k → FreeMonoid Factor) :
    wickWord (fun i => x i + y) w = wickWord x w := by
  unfold wickWord
  exact wickRec_translate x y _ _

theorem dfinsupp_translate {k : ℕ} (x : Fin k → R4) (y : R4) :
    dfinsuppMoment (fun i => x i + y) = dfinsuppMoment x := by
  unfold dfinsuppMoment
  congr 1
  funext w
  rw [wickWord_translate]

theorem rawMoment_translate {k : ℕ} (x : Fin k → R4) (y : R4) :
    rawMomentML (fun i => x i + y) = rawMomentML x := by
  unfold rawMomentML
  rw [dfinsupp_translate]

theorem oldCoords_add (x y : E4) : oldCoords (x+y) = oldCoords x + oldCoords y := by
  funext μ
  rfl

theorem pointRaw_translate {k : ℕ} (x : Fin k → E4) (y : E4) :
    pointRawML (fun i => x i + y) = pointRawML x := by
  unfold pointRawML
  simp only [oldCoords_add]
  rw [rawMoment_translate]

theorem translation : TranslationClause G := by
  intro k y x V _
  change pointRawML (fun i => x i+y) (fun i => labelRepresentative (V i)) =
    pointRawML x (fun i => labelRepresentative (V i))
  rw [pointRaw_translate]

theorem empty_word (V : Fin 0 → Label) (f : Fin 0 → Test) : S 0 V f = 1 := by
  simp [S]

theorem ordered_kernel_nonempty {k : ℕ} (hk : k ≠ 0)
    (V : Fin k → Label) (f : Fin k → Test) (h : TimeOrdered f) :
    S k V f = ∫ x : Fin k → E4, G k x V * ∏ j, f j (x j) := by
  simp [S,hk,h]

theorem reflected_twice (L : RawProducerLaws) (V : Label) :
    (freeOps L).star ((freeOps L).star V) - V ∈ FieldNodes.null G := by
  change starLabel (starLabel V) - V ∈ _
  rw [star_twice,sub_self]
  exact (FieldNodes.null G).zero_mem

#print axioms LinearJets.RadialGaussian.wickRec_translate
#print axioms LinearJets.RadialGaussian.wickWord_translate
#print axioms LinearJets.RadialGaussian.dfinsupp_translate
#print axioms LinearJets.RadialGaussian.rawMoment_translate
#print axioms LinearJets.RadialGaussian.oldCoords_add
#print axioms LinearJets.RadialGaussian.pointRaw_translate
#print axioms LinearJets.RadialGaussian.translation
#print axioms LinearJets.RadialGaussian.empty_word
#print axioms LinearJets.RadialGaussian.ordered_kernel_nonempty
#print axioms LinearJets.RadialGaussian.reflected_twice
end LinearJets.RadialGaussian
