import ActualPortGrassmannCongruence432
import ActualPortSeamMarkedFields432
import ActualPortMarkedBilinearLiteral432
/-! Actual exterior parity involution, even Gaussian and even
physical target cardinality. An odd marked fibre vanishes for
every C matrix, so no mixed-parity correlation can be rescued
by a phase or denominator assumption. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 800000
variable {n:Type*}[Fintype n][LinearOrder n]

def actualPortGrassParity432:actualPortGrass432 n→ₐ[ℂ]actualPortGrass432 n:=
    ExteriorAlgebra.map (-1:Op n).toLin'

theorem actualPortGrassParityGen432(i:n):
    actualPortGrassParity432 (actualPortGrassGen432 i)= -actualPortGrassGen432 i:=by
  unfold actualPortGrassParity432
  rw [actualPortGrassMapGen432]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji; simp [Matrix.one_apply,hji]
  · simp

theorem actualPortGrassParityGaussian432(C:Op n):
    actualPortGrassParity432 (actualPortGrassGaussian432 C)=actualPortGrassGaussian432 C:=by
  unfold actualPortGrassParity432
  rw [actualPortGrassMapGaussian432]
  simp

theorem actualPortGrassParityBerezinEven432(hn:Even (Fintype.card n))(O:actualPortGrass432 n):
    actualPortBerezinLight432 (actualPortGrassParity432 O)=actualPortBerezinLight432 O:=by
  unfold actualPortGrassParity432
  have h:=actualPortBerezinMapApply432 (-1:Op n).toLin' O
  rw [LinearMap.det_toLin',Matrix.det_neg,Matrix.det_one,mul_one,hn.neg_one_pow,one_mul] at h
  exact h

theorem actualPortOddGaussianFibreZero432(hn:Even (Fintype.card n))(C:Op n)(O:actualPortGrass432 n)
    (hO:actualPortGrassParity432 O= -O):
    actualPortBerezinLight432 (actualPortGrassGaussian432 C*O)=0:=by
  have h:=actualPortGrassParityBerezinEven432 hn (actualPortGrassGaussian432 C*O)
  rw [map_mul,actualPortGrassParityGaussian432,hO,mul_neg,map_neg] at h
  exact (neg_eq_self.mp h)

variable {N:Side}[LinearOrder (Tx N (Fin 3))]

theorem actualPortPhysicalCardEven432(N:Side):Even (Fintype.card (Tx N (Fin 3))):=by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact ⟨Fintype.card (Site N)*6,by omega⟩

def actualPortFieldParityScalar432(l:ActualPortFieldLight432):ℂ:=
  if actualPortFieldOdd432 l then -1 else 1

theorem actualPortTargetLocalParity432(V:TargetNativeGaugeField (N*2))(x:Site N)(l:ActualPortFieldLight432):
    actualPortGrassParity432 (actualPortLocalTargetField432 V x l)=
      actualPortFieldParityScalar432 l • actualPortLocalTargetField432 V x l:=by
  cases l with
  | strength rho sigma b=>
    unfold actualPortLocalTargetField432 actualPortFieldParityScalar432 actualPortFieldOdd432
    simp [map_sum,map_smul,actualPortGrassParityGen432,Finset.smul_sum,smul_neg]
  | bilinear u=>
    simp only [actualPortLocalTargetField432,actualPortFieldParityScalar432,actualPortFieldOdd432,Bool.false_eq_true,if_false,one_smul]
    rw [actualPortMarkedBilinearLiteral432]
    simp [map_sub,map_nsmul,map_one,map_sum,map_smul,map_mul,actualPortGrassParityGen432,one_smul,map_natCast,map_ofNat]
    all_goals exact map_natCast actualPortGrassParity432 6

theorem actualPortTargetMixedParity432(V:TargetNativeGaugeField (N*2))(x:Site N)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)(l:ActualPortFieldLight432):
    actualPortGrassParity432 (∑g,Z l g • actualPortLocalTargetField432 V x g)=
      actualPortFieldParityScalar432 l • (∑g,Z l g • actualPortLocalTargetField432 V x g):=by
  simp only [map_sum,map_smul,actualPortTargetLocalParity432,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro g hg
  by_cases h:actualPortFieldOdd432 l=actualPortFieldOdd432 g
  · simp [actualPortFieldParityScalar432,h,mul_comm]
  · simp [hZ l g h]

theorem actualPortTargetWholeParity432(V:TargetNativeGaugeField (N*2))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site N×ActualPortFieldLight432)):
    actualPortGrassParity432 (actualPortTargetWord432 V Z w)=
      (w.map fun a=>actualPortFieldParityScalar432 a.2).prod • actualPortTargetWord432 V Z w:=by
  unfold actualPortTargetWord432
  induction w with
  | nil=>simp
  | cons a w ih=>
    simp only [List.map_cons,List.prod_cons,map_mul,actualPortTargetMixedParity432 V a.1 Z hZ a.2,ih,
      smul_mul_smul_comm]

end
end Paper
#print axioms Paper.actualPortGrassParityGen432
#print axioms Paper.actualPortGrassParityGaussian432
#print axioms Paper.actualPortGrassParityBerezinEven432
#print axioms Paper.actualPortOddGaussianFibreZero432
#print axioms Paper.actualPortPhysicalCardEven432
#print axioms Paper.actualPortTargetLocalParity432
#print axioms Paper.actualPortTargetMixedParity432
#print axioms Paper.actualPortTargetWholeParity432
