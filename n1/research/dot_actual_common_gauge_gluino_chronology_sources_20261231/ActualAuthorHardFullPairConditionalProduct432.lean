import ActualAuthorHardFullPairProduct432

/-! Full actual original doubled positive retained roster: all
factorized joint hidden-half/retained-link tests on the fixed original
tag law use the product of their exact normalized conditional fibers,
and literal unused raw moments. No arbitrary cross-pair test or
postselection independence claim beyond this product identity. -/
noncomputable section
set_option autoImplicit false
namespace YM.RG
open MeasureTheory Lattice Wilson
open scoped BigOperators
open YM.CF.Cube

variable {N f : Side} {G : Gauge} (S : StepData (More N) f)

theorem actualAuthorHardPairDistinct432 (e : ActualAuthorRetained432 N) :
    actualAuthorHardHalfEdge432 N (e,false) ≠ actualAuthorHardHalfEdge432 N (e,true) := by
  intro h
  have he := actualAuthorHardHalfEdgeInjective432 N h
  have hf : false = true := congrArg Prod.snd he
  cases hf

theorem actualAuthorHardPairRawConditional432
    (β : ℝ) (Q : Config G (More N))
    (T : ActualAuthorRetained432 N → G.El → G.El → ℝ)
    (e : ActualAuthorRetained432 N) (M : ℝ)
    (hT : Measurable (fun p : G.El × G.El => T e p.1 p.2))
    (hM : 0 ≤ M) (hbound : ∀ z w, ‖T e z w‖ ≤ M) :
    (∫ p : G.El × G.El,actualAuthorHardPairRawTest432 S β Q T e p
      ∂(G.probHaar.prod G.probHaar)) =
      ∫ w : G.El,
        actualAuthorPairMarginalDensity432 S β
          (Q (actualAuthorHardHalfEdge432 N (e,false))) w *
        (∫ z : G.El,actualAuthorPairFiberDensity432 S β
          (Q (actualAuthorHardHalfEdge432 N (e,false))) w z * T e z w
            ∂G.probHaar) ∂G.probHaar := by
  let a := actualAuthorHardHalfEdge432 N (e,false)
  let b := actualAuthorHardHalfEdge432 N (e,true)
  have hne : a ≠ b := actualAuthorHardPairDistinct432 e
  let B : G.El → G.El → ℝ := fun z v => T e z (z*(Q a*v*(Q a)⁻¹))
  calc
    _ = ∫ V : Config G (More N), S.noise β Q V *
      T e (V a*(Q a)⁻¹) (V a*V b*(Q a*Q b)⁻¹) ∂prior G (More N) := by
      symm
      simp_rw [actualAuthorRetainedTwoLinkResidual432 Q]
      exact actualAuthorTwoBondPhysicalJointIntegral432 S β Q a b hne B
    _ = _ := actualAuthorTwoBondConditionalIntegral432 S β Q a b hne (T e) M hT hM hbound

theorem actualAuthorHardFullPairConditionalProduct432
    (β : ℝ) (Q : Config G (More N))
    (T : ActualAuthorRetained432 N → G.El → G.El → ℝ)
    (U : ActualAuthorHardUnused432 N → G.El → ℝ)
    (M : ActualAuthorRetained432 N → ℝ)
    (hT : ∀ e,Measurable (fun p : G.El × G.El => T e p.1 p.2))
    (hM : ∀ e,0 ≤ M e) (hbound : ∀ e z w,‖T e z w‖ ≤ M e) :
    (∫ V : Config G (More N), S.noise β Q V *
      (∏ e : ActualAuthorRetained432 N,
        T e (V (actualAuthorHardHalfEdge432 N (e,false)) *
          (Q (actualAuthorHardHalfEdge432 N (e,false)))⁻¹)
          (links V e*(links Q e)⁻¹)) *
      (∏ i : ActualAuthorHardUnused432 N,U i (V i.val*(Q i.val)⁻¹))
        ∂prior G (More N)) =
      (∏ e : ActualAuthorRetained432 N,
        ∫ w : G.El,actualAuthorPairMarginalDensity432 S β
          (Q (actualAuthorHardHalfEdge432 N (e,false))) w *
          (∫ z : G.El,actualAuthorPairFiberDensity432 S β
            (Q (actualAuthorHardHalfEdge432 N (e,false))) w z * T e z w
              ∂G.probHaar) ∂G.probHaar) *
      (∏ i : ActualAuthorHardUnused432 N,actualAuthorResidualMoment432 S β (U i)) := by
  rw [actualAuthorHardFullPairProduct432 S β Q T U]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  exact actualAuthorHardPairRawConditional432 S β Q T e (M e) (hT e) (hM e) (hbound e)

end YM.RG
#print axioms YM.RG.actualAuthorHardFullPairConditionalProduct432
