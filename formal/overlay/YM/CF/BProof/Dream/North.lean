import YM.CF.BProof.Dream.Guild
import YM.CF.BProof.Dream.Sub
import YM.CF.Matter.Pair
/-! The pairing of the adjoint is constant: the path from the pairing at `e₀` to the reference
pairing stays at one point. (For the SU(5) matter `10 ⊕ 5̄` this module turned one into the other.) -/
--@upstream 5 10

/-- The path of pairings, constant in the parameter. -/
def shiftB (_ : ℝ) : Op Sheet := pairM e0
lemma shiftB_U (t : ℝ) : shiftB t ∈ unitary _ := pairing_mem
lemma shiftB_T (t : ℝ) : (shiftB t)ᵀ = shiftB t := pairing_trans
lemma shiftB_D (t : ℝ) : (shiftB t).det = 1 := pairing_det
lemma shiftB_star (t : ℝ) : star (shiftB t) = shiftB t := pairing_star
lemma shiftB_0 : shiftB 0 = pairM e0 := rfl
-- smooth entry helper
section
variable {I X : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup X] [NormedSpace ℝ X]
def smoothView : (I → I → ℂ) →ₗ[ℝ] Op I where
 toFun := Matrix.of
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
lemma smoothM (f : X → Op I) (h : ∀ i j, ContDiff ℝ ∞ (fun x => f x i j)) : ContDiff ℝ ∞ f := (smoothView (I := I)).toContinuousLinearMap.contDiff.comp (contDiff_pi.mpr fun i => contDiff_pi.mpr (h i))
end
lemma shiftB_S : ContDiff ℝ ∞ shiftB := contDiff_const
end YM.CF.BProof.Dream
