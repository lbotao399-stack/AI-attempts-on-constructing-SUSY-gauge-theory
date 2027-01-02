import ActualPortAuxSupportedContactPoly432
/-! Fixed auxiliary partial contraction tested with arbitrary first-copy
spectators. This proves equality of contact words as exterior polynomials,
rather than equality only after a chosen physical Gaussian average. -/
namespace Paper
open YM YM.CF Matrix Finset Module
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
theorem actualPortContactSpectatorTerm432(B:Op n)
    (hB:actualPortBerezinLight432 (actualPortGrassGaussian432 B)≠0)
    (Q:actualPortGrass432 n)(t:ActualPortCenteredSplitTerm432 n):
    actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks (0:Op n) 0 0 B)*
      (actualPortAuxFirstAlg432 Q*actualPortCenteredSplitEval432 t))=
      (actualPortAuxBzPair432 (actualPortAuxTop432 (n:=n)) actualPortAuxTop432*
        actualPortBerezinLight432 (actualPortGrassGaussian432 B))*
      actualPortBerezinLight432 (Q*actualPortCenteredContactTerm432 B t):=by
  have hz:actualPortGrassGaussian432 (0:Op n)=1:=by
    unfold actualPortGrassGaussian432
    rw [actualPortAuxFormZero432,Finset.sum_eq_single 0]
    · simp
    · intro j hj hn;simp [zero_pow hn]
    · simp
  unfold actualPortCenteredSplitEval432 actualPortCenteredContactTerm432
  rw [mul_smul_comm,←mul_assoc (actualPortAuxFirstAlg432 Q),←map_mul,mul_smul_comm,map_smul,
    actualPortCenteredTwoBlockWordIntegral432,mul_smul_comm,map_smul,hz]
  simp only [one_mul,smul_eq_mul]
  field_simp
  <;> ring
theorem actualPortContactSpectatorWord432(B:Op n)
    (hB:actualPortBerezinLight432 (actualPortGrassGaussian432 B)≠0)
    (Q:actualPortGrass432 n)(l:List n):
    actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks (0:Op n) 0 0 B)*
        (actualPortAuxFirstAlg432 Q*(l.map fun i=>(1:ℂ) • actualPortGrassGen432 (Sum.inl i:n⊕n)+
          (1:ℂ) • actualPortGrassGen432 (Sum.inr i:n⊕n)).prod))=
      (actualPortAuxBzPair432 (actualPortAuxTop432 (n:=n)) actualPortAuxTop432*
        actualPortBerezinLight432 (actualPortGrassGaussian432 B))*
      actualPortBerezinLight432 (Q*actualPortCenteredContactMap432 B 1 1 l):=by
  rw [←actualPortCenteredSplitExpandEval432]
  unfold actualPortCenteredContactMap432
  generalize actualPortCenteredSplitExpand432 1 1 l=t
  induction t with
  | nil=>simp
  | cons x t ih=>
    simp only [List.map_cons,List.sum_cons,mul_add,map_add]
    rw [actualPortContactSpectatorTerm432 B hB Q x,ih]
def actualPortContactSplitAlg432:actualPortGrass432 n→ₐ[ℂ]actualPortGrass432 (n⊕n):=
    (ExteriorAlgebra.map (actualPortAuxCopySwap432 (n:=n)).toLin').comp
      (actualPortAuxFullShearAlg432.comp actualPortAuxFirstAlg432)
theorem actualPortContactSpectatorPoly432(B:Op n)
    (hB:actualPortBerezinLight432 (actualPortGrassGaussian432 B)≠0)
    (Q O:actualPortGrass432 n):
    actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks (0:Op n) 0 0 B)*
        (actualPortAuxFirstAlg432 Q*actualPortContactSplitAlg432 O))=
      (actualPortAuxBzPair432 (actualPortAuxTop432 (n:=n)) actualPortAuxTop432*
        actualPortBerezinLight432 (actualPortGrassGaussian432 B))*
      actualPortBerezinLight432 (Q*actualPortAuxWholeContactPoly432 B O):=by
  let e:Module.Basis (Finset n) ℂ (actualPortGrass432 n):=(Pi.basisFun ℂ n).ExteriorAlgebra
  have he:O=∑s:Finset n,(e.repr O s) • actualPortGrassWord432 (actualPortContactBasisWord432 s):=by
    simp_rw [←actualPortContactBasisWordEq432]
    exact (e.sum_repr O).symm
  nth_rw 1 [he]
  unfold actualPortAuxWholeContactPoly432
  simp only [map_sum,map_smul,Finset.mul_sum,mul_smul_comm,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s hs
  have hs:=actualPortContactSpectatorWord432 B hB Q (actualPortContactBasisWord432 s)
  have hsplit:actualPortContactSplitAlg432 (actualPortGrassWord432 (actualPortContactBasisWord432 s))=
      ((actualPortContactBasisWord432 s).map fun i=>(1:ℂ) • actualPortGrassGen432 (Sum.inl i:n⊕n)+
        (1:ℂ) • actualPortGrassGen432 (Sum.inr i:n⊕n)).prod:=actualPortAuxSwapSigmaWord432 _
  rw [hsplit]
  calc
    _=e.repr O s*actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks (0:Op n) 0 0 B)*
      (actualPortAuxFirstAlg432 Q*((actualPortContactBasisWord432 s).map fun i=>(1:ℂ) • actualPortGrassGen432 (Sum.inl i:n⊕n)+
        (1:ℂ) • actualPortGrassGen432 (Sum.inr i:n⊕n)).prod)):=by ring
    _=_:=by rw [hs];dsimp only [e];ring
end
end Paper
#print axioms Paper.actualPortContactSpectatorTerm432
#print axioms Paper.actualPortContactSpectatorWord432
#print axioms Paper.actualPortContactSpectatorPoly432
