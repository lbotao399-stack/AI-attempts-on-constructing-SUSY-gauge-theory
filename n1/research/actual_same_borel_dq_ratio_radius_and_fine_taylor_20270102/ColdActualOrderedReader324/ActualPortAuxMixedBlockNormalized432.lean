import ActualPortAuxMixedBlockBerezinFactor432
import ActualPortGrassmannEvenGaussian432
/-! Exact normalized auxiliary factorization on two disjoint coordinate
blocks, with unequal sizes allowed. Only the full fixed auxiliary
reference needs to be nonzero. No interacting gauge independence. -/
namespace Paper
open YM YM.CF Matrix
noncomputable section
set_option maxHeartbeats 700000
variable {n m:Type*}[Fintype n][LinearOrder n][Fintype m][LinearOrder m][LinearOrder (n⊕m)]

theorem actualPortAuxMixedBlockMarked432(A:Op n)(B:Op m)
    (X:actualPortGrass432 n)(Y:actualPortGrass432 m):
    actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks A 0 0 B)*
      (actualPortAuxFirstAlgMixed432 X*actualPortAuxSecondAlgMixed432 Y))=
      actualPortAuxBzPairMixed432 (actualPortAuxTopMixed432 (n:=n)) (actualPortAuxTopMixed432 (n:=m))*
      actualPortBerezinLight432 (actualPortGrassGaussian432 A*X)*
      actualPortBerezinLight432 (actualPortGrassGaussian432 B*Y):=by
  rw [actualPortAuxBlockGaussianProductMixed432]
  have hb:Commute (actualPortAuxSecondAlgMixed432 (actualPortGrassGaussian432 B)) (actualPortAuxFirstAlgMixed432 X):=by
    have h:=actualPortGrassGaussianCommute432 (fromBlocks (0:Op n) 0 0 B)
      (actualPortAuxFirstAlgMixed432 X)
    rw [actualPortAuxBlockGaussianProductMixed432] at h
    have hz:actualPortGrassGaussian432 (0:Op n)=1:=by
      unfold actualPortGrassGaussian432
      rw [actualPortAuxFormZeroMixed432]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hn;simp [zero_pow hn]
      · simp
    rw [hz,map_one,one_mul] at h
    exact h
  rw [mul_assoc,mul_assoc,←mul_assoc (actualPortAuxSecondAlgMixed432 _) (actualPortAuxFirstAlgMixed432 X),
    hb.eq,mul_assoc,←mul_assoc (actualPortAuxFirstAlgMixed432 (actualPortGrassGaussian432 A)),
    ←map_mul,←map_mul]
  simpa [actualPortAuxBzPairMixed432,mul_assoc] using
    actualPortAuxBzPairFactorMixed432 (n:=n) (m:=m) (actualPortGrassGaussian432 A*X) (actualPortGrassGaussian432 B*Y)

theorem actualPortAuxMixedBlockNormalized432(A:Op n)(B:Op m)
    (hG:actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks A 0 0 B))≠0)
    (X:actualPortGrass432 n)(Y:actualPortGrass432 m):
    actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks A 0 0 B)*
      (actualPortAuxFirstAlgMixed432 X*actualPortAuxSecondAlgMixed432 Y))/
      actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks A 0 0 B))=
      (actualPortBerezinLight432 (actualPortGrassGaussian432 A*X)/
        actualPortBerezinLight432 (actualPortGrassGaussian432 A))*
      (actualPortBerezinLight432 (actualPortGrassGaussian432 B*Y)/
        actualPortBerezinLight432 (actualPortGrassGaussian432 B)):=by
  let κ:=actualPortAuxBzPairMixed432 (actualPortAuxTopMixed432 (n:=n)) (actualPortAuxTopMixed432 (n:=m))
  have he:=actualPortAuxMixedBlockMarked432 A B (1:actualPortGrass432 n) (1:actualPortGrass432 m)
  simp only [map_one,one_mul,mul_one] at he
  change actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks A 0 0 B))=
    κ*actualPortBerezinLight432 (actualPortGrassGaussian432 A)*
      actualPortBerezinLight432 (actualPortGrassGaussian432 B) at he
  have hκ:κ≠0:=by intro h;apply hG;rw [he,h,zero_mul,zero_mul]
  rw [actualPortAuxMixedBlockMarked432,he]
  change (κ*_*_)/(κ*_*_)=_
  simp only [mul_assoc]
  rw [mul_div_mul_left _ _ hκ,mul_div_mul_comm]

end
end Paper
#print axioms Paper.actualPortAuxMixedBlockMarked432
#print axioms Paper.actualPortAuxMixedBlockNormalized432
