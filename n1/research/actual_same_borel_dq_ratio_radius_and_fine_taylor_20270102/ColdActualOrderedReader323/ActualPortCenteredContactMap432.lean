import ActualPortCenteredContactExpand432
import ActualPortAuxBlockSecondIntegral432
import ActualPortGrassmannEvenGaussian432
/-! Exact finite partial auxiliary Berezin contraction on an actual
ordered whole raw word. One common reference Gaussian is used for
every auxiliary letter, including repeated occurrences. The
contraction is not multiplicative; no physical kernel inverse. -/
namespace Paper
open YM YM.CF Matrix Finset
noncomputable section
set_option maxHeartbeats 900000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]

theorem actualPortCenteredTwoBlockWordIntegral432(A B:Op n)(X Y:actualPortGrass432 n):
    actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks A 0 0 B)*
      (actualPortAuxFirstAlg432 X*actualPortAuxSecondAlg432 Y))=
      actualPortAuxBzPair432 (actualPortAuxTop432 (n:=n)) actualPortAuxTop432*
        actualPortBerezinLight432 (actualPortGrassGaussian432 A*X)*
        actualPortBerezinLight432 (actualPortGrassGaussian432 B*Y):=by
  rw [actualPortAuxBlockGaussianProduct432]
  have hb:Commute (actualPortAuxSecondAlg432 (actualPortGrassGaussian432 B)) (actualPortAuxFirstAlg432 X):=by
    have h:=actualPortGrassGaussianCommute432 (fromBlocks (0:Op n) 0 0 B) (actualPortAuxFirstAlg432 X)
    rw [actualPortAuxBlockGaussianProduct432] at h
    have hz:actualPortGrassGaussian432 (0:Op n)=1:=by
      unfold actualPortGrassGaussian432 actualPortGrassForm432
      simp only [Matrix.zero_apply,zero_smul,Finset.sum_const_zero,smul_zero]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hn;simp [zero_pow hn]
      · simp
    rw [hz,map_one,one_mul] at h
    exact h
  rw [mul_assoc,mul_assoc,←mul_assoc (actualPortAuxSecondAlg432 _) (actualPortAuxFirstAlg432 X),
    hb.eq,mul_assoc,←mul_assoc (actualPortAuxFirstAlg432 (actualPortGrassGaussian432 A)),
    ←map_mul,←map_mul]
  simpa [actualPortAuxBzPair432,mul_assoc] using
    actualPortAuxBzPairFactor432 (n:=n) (actualPortGrassGaussian432 A*X) (actualPortGrassGaussian432 B*Y)

def actualPortCenteredContactTerm432(B:Op n)(t:ActualPortCenteredSplitTerm432 n):
    actualPortGrass432 n:=
  (t.c*actualPortBerezinLight432 (actualPortGrassGaussian432 B*actualPortGrassWord432 t.r)/
    actualPortBerezinLight432 (actualPortGrassGaussian432 B)) • actualPortGrassWord432 t.l

def actualPortCenteredContactMap432(B:Op n)(a b:ℂ)(l:List n):actualPortGrass432 n:=
  ((actualPortCenteredSplitExpand432 a b l).map (actualPortCenteredContactTerm432 B)).sum

theorem actualPortCenteredContactTermIntegral432(A B:Op n)
    (hB:actualPortBerezinLight432 (actualPortGrassGaussian432 B)≠0)(t:ActualPortCenteredSplitTerm432 n):
    actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks A 0 0 B)*
      actualPortCenteredSplitEval432 t)=
      (actualPortAuxBzPair432 (actualPortAuxTop432 (n:=n)) actualPortAuxTop432*
        actualPortBerezinLight432 (actualPortGrassGaussian432 B))*
      actualPortBerezinLight432 (actualPortGrassGaussian432 A*actualPortCenteredContactTerm432 B t):=by
  unfold actualPortCenteredSplitEval432 actualPortCenteredContactTerm432
  rw [mul_smul_comm,map_smul,actualPortCenteredTwoBlockWordIntegral432,mul_smul_comm,map_smul]
  simp only [smul_eq_mul]
  field_simp <;> ring

theorem actualPortCenteredContactWordIntegral432(A B:Op n)
    (hB:actualPortBerezinLight432 (actualPortGrassGaussian432 B)≠0)(a b:ℂ)(l:List n):
    actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks A 0 0 B)*
      (l.map fun i=>a • actualPortGrassGen432 (Sum.inl i)+b • actualPortGrassGen432 (Sum.inr i)).prod)=
      (actualPortAuxBzPair432 (actualPortAuxTop432 (n:=n)) actualPortAuxTop432*
        actualPortBerezinLight432 (actualPortGrassGaussian432 B))*
      actualPortBerezinLight432 (actualPortGrassGaussian432 A*actualPortCenteredContactMap432 B a b l):=by
  rw [←actualPortCenteredSplitExpandEval432]
  unfold actualPortCenteredContactMap432
  generalize actualPortCenteredSplitExpand432 a b l=t
  induction t with
  | nil=>simp
  | cons x t ih=>
    simp only [List.map_cons,List.sum_cons,mul_add,map_add]
    rw [actualPortCenteredContactTermIntegral432 A B hB x,ih]

end
end Paper
#print axioms Paper.actualPortCenteredTwoBlockWordIntegral432
#print axioms Paper.actualPortCenteredContactTermIntegral432
#print axioms Paper.actualPortCenteredContactWordIntegral432
