import Su2Block.Observable
import Su2Construction.TestSeparation
import Su2Block.Noise

/-! The pullback of all retained coefficients is bounded Borel on the original link space. This does not divide by the output vacuum density. -/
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

variable {I J : Type} {k m : ℕ}

theorem Bounded.prod (s : Finset J) (f : J → Config n → ℂ)
    (h : ∀ i ∈ s, Bounded n (f i)) : Bounded n (fun U => ∏ i ∈ s, f i U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact bounded_continuous continuous_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem observable_word [Fintype I] (f : Config n → Fin k → Test I)
    (hf : ∀ i j, Bounded n (fun U => f U i j)) :
    Observable n I (fun U => blade (f U)) := by
  classical
  simp_rw [blade_basis (f _)]
  exact Observable.sum Finset.univ _ fun v _ =>
    .mulScalar (Bounded.prod Finset.univ _ fun j _ => hf j (v j)) (.const _)

theorem mapped_blade (A : Test I →ₗ[ℂ] Test J) (f : Fin k → Test I) :
    ExteriorAlgebra.map A (blade f) = blade (fun j => A (f j)) := by
  induction k with
  | zero => rw [blade_nil,blade_nil,map_one]
  | succ k ih =>
    rw [blade_head,map_mul,ih,blade_head (fun j => A (f j)),gen,ExteriorAlgebra.map_apply_ι]
    rfl

theorem observable_map [Fintype J] (A : Config n → Test I →ₗ[ℂ] Test J)
    (ha : ∀ u i, Bounded n (fun U => A U u i)) (p : Bra I) :
    Observable n J (fun U => ExteriorAlgebra.map (A U) p) := by
  apply blade_span p (fun q => Observable n J (fun U => ExteriorAlgebra.map (A U) q))
  · intro d f
    simp only [mapped_blade]
    exact observable_word _ fun i j => ha (f i) j
  · intro z q hq
    have hs (U : Config n) : ExteriorAlgebra.map (A U) (z • q) =
        z • ExteriorAlgebra.map (A U) q := (ExteriorAlgebra.map (A U)).toLinearMap.map_smul z q
    simp only [hs]
    exact .mulScalar (bounded_continuous continuous_const) hq
  intro q r hq hr
  simp only [map_add]
  exact hq.add hr

theorem observable_pull (M : Config l → Matrix (Slot n) (Slot m) ℂ) (h : Continuous M) (c : ℂ)
    {P : Config l → Bra (Slot n)} (hp : Observable l (Slot n) P) :
    Observable l (Slot m) (fun U => pull (M U) c (P U)) := by
  refine hp.linear (fun U => pull (M U) c) fun p =>
    observable_map (fun U => (M U).vecMulLinear) ?_ (wick n (-c) p)
  intro v i
  apply bounded_continuous
  simp only [Matrix.vecMulLinear_apply,Matrix.vecMul,dotProduct]
  exact continuous_finset_sum _ fun j _ =>
    continuous_const.mul ((continuous_apply i).comp ((continuous_apply j).comp h))

theorem mean_continuous (n : ℕ) : Continuous (mean (n:=n)) :=
  continuous_const.smul (average_continuous n)

end XuGap.Su2Construction.Block
end
