import Step05ActualRawTopDirectPhysicalTaylor432

/-! Exact homogeneous degree of each actual numbered raw physical
signed exponential/face/transported face coefficient. Every path
occurrence and full order-k convolution is retained. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem rawTopNativePhysicalStoredScale432(s:ℝ)(A:RawTopPhysicalPotential432 n)(e:Link n):
    rawTopPhysicalStoredMatrix432 (s • A) e=(s:ℂ) • rawTopPhysicalStoredMatrix432 A e:=by
  unfold rawTopPhysicalStoredMatrix432
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Finset.smul_sum,mul_smul]

theorem rawTopNativePhysicalSignedScale432(s:ℝ)(A:RawTopPhysicalPotential432 n)(x:Site n)(t:Step):
    rawTopPhysicalSignedMatrix432 (s • A) x t=(s:ℂ) • rawTopPhysicalSignedMatrix432 A x t:=by
  cases t <;> simp [rawTopPhysicalSignedMatrix432,rawTopNativePhysicalStoredScale432,smul_neg]

theorem rawTopNativePhysicalExpScale432(s:ℝ)(B:Mat2)(k:ℕ):
    rawTopPhysicalExpCoeff432 ((s:ℂ) • B) k=(s:ℂ)^k • rawTopPhysicalExpCoeff432 B k:=by
  unfold rawTopPhysicalExpCoeff432
  rw [smul_pow,smul_smul,smul_smul,mul_comm]

theorem rawTopNativePhysicalPathScale432(s:ℝ)(A:RawTopPhysicalPotential432 n)(x:Site n)(p:List Step)(k:ℕ):
    rawTopPhysicalPathCoeff432 (s • A) x p k=(s:ℂ)^k • rawTopPhysicalPathCoeff432 A x p k:=by
  induction p generalizing x k with
  | nil=>
    by_cases hk:k=0 <;> simp [rawTopPhysicalPathCoeff432,hk]
  | cons t p ih=>
    simp only [rawTopPhysicalPathCoeff432,rawTopNativePhysicalSignedScale432,rawTopNativePhysicalExpScale432,ih,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have hak:a≤k:=by simp only [Finset.mem_range] at ha;omega
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,←pow_add,Nat.add_sub_of_le hak]

theorem rawTopNativePhysicalFaceScale432(s:ℝ)(A:RawTopPhysicalPotential432 n)(x:Site n)(i j:Fin 4)(k:ℕ)(c:Fin 3):
    rawTopPhysicalFaceCoeff432 (s • A) x i j k c=s^k*rawTopPhysicalFaceCoeff432 A x i j k c:=by
  unfold rawTopPhysicalFaceCoeff432
  rw [rawTopNativePhysicalPathScale432,←Complex.ofReal_pow,colorCoeff_smul]

theorem rawTopNativePhysicalFaceLieScale432(s:ℝ)(A:RawTopPhysicalPotential432 n)(x:Site n)(i j:Fin 4)(k:ℕ):
    rawTopPhysicalFaceLieCoeff432 (s • A) x i j k=(s:ℂ)^k • rawTopPhysicalFaceLieCoeff432 A x i j k:=by
  unfold rawTopPhysicalFaceLieCoeff432
  simp only [rawTopNativePhysicalFaceScale432,Complex.ofReal_mul,Complex.ofReal_pow,Finset.smul_sum,mul_smul]

theorem rawTopNativePhysicalCovFaceScale432(s:ℝ)(A:RawTopPhysicalPotential432 n)(x:Site n)
    (p:List Step)(i j:Fin 4)(k:ℕ)(c:Fin 3):
    rawTopPhysicalCovFaceCoeff432 (s • A) x p i j k c=s^k*rawTopPhysicalCovFaceCoeff432 A x p i j k c:=by
  unfold rawTopPhysicalCovFaceCoeff432
  have he:(∑ a∈Finset.range (k+1),∑ b∈Finset.range (k-a+1),
    rawTopPhysicalPathCoeff432 (s • A) x p a*
      rawTopPhysicalFaceLieCoeff432 (s • A) (endSigned x p) i j b*
      star (rawTopPhysicalPathCoeff432 (s • A) x p (k-a-b)))=
    (s:ℂ)^k • (∑ a∈Finset.range (k+1),∑ b∈Finset.range (k-a+1),
    rawTopPhysicalPathCoeff432 A x p a*
      rawTopPhysicalFaceLieCoeff432 A (endSigned x p) i j b*
      star (rawTopPhysicalPathCoeff432 A x p (k-a-b))):=by
    simp only [rawTopNativePhysicalPathScale432,rawTopNativePhysicalFaceLieScale432,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    have hsum:a+b+(k-a-b)=k:=by
      simp only [Finset.mem_range] at ha hb
      omega
    rw [star_smul,star_pow]
    simp only [Complex.star_def,Complex.conj_ofReal]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
    congr 1
    rw [←pow_add,←pow_add]
    congr 1
    omega
  rw [he,←Complex.ofReal_pow,colorCoeff_smul]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalPathScale432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalFaceScale432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCovFaceScale432
