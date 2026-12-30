import WilsonPatch.ColorFields

/-!
# Transport paired bases without fixing a phase of the charged sea
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 1050000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module Matrix
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config SU2 adjColor liftSpin
  chir polarity signCoeff slack advance spinJ gammaSpin)
open XuGap.ActualU1BlockShiftU01 (blockShift blockShift_mul blockShift_star
  blockShift_unitaryL blockShift_unitaryR)
open XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable {n m k : ℕ} {P Q : Submodule ℂ (Fields n)}


theorem color_plus (g : Sites n) :
    (physicalPlus n).map (recolor g).toLinearMap = physicalPlus n := by
  have h : (physicalPlus n).map (recolor g).toLinearMap ≤ physicalPlus n := by
    rintro _ ⟨v,e,rfl⟩
    change v ∈ physicalPlus n at e
    rw [physicalPlus_iff] at e ⊢
    intro x j
    change recolor g v x j 2 = 0 ∧ recolor g v x j 3 = 0
    simp only [color_apply,(e _ _).1,(e _ _).2,mul_zero,sum_const_zero,and_self]
  exact Submodule.eq_of_le_of_finrank_le h
    ((physicalPlus n).equivMapOfInjective (recolor g).toLinearMap (recolor g).injective).finrank_eq.le

def rotated (g : Sites n) (h : P.map (recolor g).toLinearMap = Q) (a : Roster P m) :
    Roster Q m where
  v := recolor g ∘ a.v
  pair i := by simp only [Function.comp_apply,a.pair,color_partner]
  orth := a.orth.comp_linearIsometry (recolor g)
  full := by
    change span ℂ (Set.range (recolor g ∘ a.v)) = Q
    calc
      _ = a.toBare.space.map (recolor g).toLinearMap := by
        rw [Bare.space,Submodule.map_span,Set.range_comp]
        rfl
      _ = Q := (congrArg (Submodule.map (recolor g).toLinearMap) a.full).trans h

theorem color_wedge (g : Sites n) (a : Roster P m)
    (h : P.map (recolor g).toLinearMap = Q) (l : List (Fields n)) :
    ⟪(rotated g h a).ket,filled (l.map (recolor g))⟫_ℂ = ⟪a.ket,filled l⟫_ℂ := by
  by_cases e : 2*m = l.length
  · have ex : ∃ v : Fin (2*m) → Fields n, List.ofFn v = l := by
      rw [e]
      exact ⟨_,List.ofFn_getElem l⟩
    obtain ⟨v,rfl⟩ := ex
    rw [Bare.ket,Bare.ket,List.map_ofFn,slater_cross _ _ (rotated g h a).orth,slater_cross _ _ a.orth]
    apply congrArg Matrix.det
    ext i j
    exact color_inner g (a.v i) (v j)
  rw [Bare.ket,Bare.ket,degree_zero,degree_zero] <;> simpa using e

#print axioms XuGap.MagneticGrid.WilsonPatch.color_plus
#print axioms XuGap.MagneticGrid.WilsonPatch.rotated
#print axioms XuGap.MagneticGrid.WilsonPatch.color_wedge

end XuGap.MagneticGrid.WilsonPatch
