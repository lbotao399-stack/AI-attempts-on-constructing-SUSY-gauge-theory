import ActualPortOriginalBareSigmaBasis432
/-! Exact old native time reflection coefficient at its genuine
partner. Finite spin/color table with actual postC and the physical
cut, not an abstract independently chosen J. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1600000
variable {B m:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortOriginalReflectJEntry432(X:Sheen m B)(i j:Single (CSide m B)):
    (postC X*cutM (Tset (CSide m B))ᶜ) i j=
      if i.1.1=j.1.1 ∧ j.1.2∉plusHalf then
        spinJ i.1.2 j.1.2 * Pair.pairing i.2.2 j.2.2 else 0:=by
  rw [cutM,Matrix.mul_diagonal,actualPortOriginalPostCEntry432]
  have hb:=actualPortOriginalSigmaBasisCut432 (CSide m B) j
  by_cases hj:j∈(Tset (CSide m B))ᶜ
  · have hj':j.1.2∉plusHalf:=hb.mp hj
    rw [if_pos hj,mul_one]
    by_cases hs:i.1.1=j.1.1
    · rw [if_pos hs,if_pos ⟨hs,hj'⟩]
      have hSlot:i.2.1=j.2.1:=Subsingleton.elim _ _
      have he:Pair.fullM (hook X (node i.1.1)) i.2 j.2=Pair.pairing i.2.2 j.2.2:=by
        simp only [Pair.fullM,Matrix.kroneckerMap_apply,Matrix.one_apply,hSlot,if_true,one_mul,Pair.pairM]
      rw [he]
    · rw [if_neg hs,if_neg fun h=>hs h.1]
  · have hj':¬j.1.2∉plusHalf:=fun h=>hj (hb.mpr h)
    rw [if_neg hj,mul_zero,if_neg fun h=>hj' h.2]

end
end Paper
#print axioms Paper.actualPortOriginalReflectJEntry432
