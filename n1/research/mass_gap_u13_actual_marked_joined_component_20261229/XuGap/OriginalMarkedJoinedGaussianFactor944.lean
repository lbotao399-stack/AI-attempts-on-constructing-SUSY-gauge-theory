import XuGap.OriginalMarkedJoinedRegistration944
import XuGap.OriginalMarkedComplexMarginal944

/-! Actual two components of the original (11.9) first gas. The
single joint complex Gaussian selected covariance is literally the
same #1589 w.cov; its cross blocks vanish by complete joined
support. Hence the actual Gaussian density factors on those two
component rosters, with each normalization from its true block. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix Finset
open XuGap.Sprint19
variable {I₁ I₂ G R V C Label:Type}
  [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
  [DecidableEq G] [Fintype R] [Fintype V] [DecidableEq C]

omit [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] in
theorem originalJoinedMarkedCovBlock944 (w:Windows (I₁⊕I₂) G) (A:Rows G R)
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (hp:∀ v u,p v=p u ↔
      (mixedPackingGraph944 (fun v=>(a v).complete)).Reachable v u)
    (owner:(I₁⊕I₂)→V) (hW:∀ i,w.patch i⊆(a (owner i)).numerical)
    (h:∀ i:I₁,∀ j:I₂,p (owner (.inl i))≠p (owner (.inr j))):
    w.cov A=fromBlocks (w.cov A).toBlocks₁₁ 0 0 (w.cov A).toBlocks₂₂:=by
  exact originalActualJoinedCovarianceBlocks944 w
    (originalJoinedMarkedWindow944 w a p hp owner hW) A h

theorem originalJoinedMarkedPrecisionBlock944 (w:Windows (I₁⊕I₂) G) (A:Rows G R)
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (hp:∀ v u,p v=p u ↔
      (mixedPackingGraph944 (fun v=>(a v).complete)).Reachable v u)
    (owner:(I₁⊕I₂)→V) (hW:∀ i,w.patch i⊆(a (owner i)).numerical)
    (h:∀ i:I₁,∀ j:I₂,p (owner (.inl i))≠p (owner (.inr j)))
    (hC:(w.cov A).PosDef):
    (w.cov A)⁻¹=fromBlocks ((w.cov A).toBlocks₁₁)⁻¹ 0 0 ((w.cov A).toBlocks₂₂)⁻¹:=by
  let C0:=w.cov A
  have hB:C0=fromBlocks C0.toBlocks₁₁ 0 0 C0.toBlocks₂₂:=
    originalJoinedMarkedCovBlock944 w A a p hp owner hW h
  have h1:C0.toBlocks₁₁.PosDef:=originalSelectedCovariancePD944 C0 hC (Function.Embedding.inl)
  have h2:C0.toBlocks₂₂.PosDef:=originalSelectedCovariancePD944 C0 hC (Function.Embedding.inr)
  change C0⁻¹=fromBlocks C0.toBlocks₁₁⁻¹ 0 0 C0.toBlocks₂₂⁻¹
  apply Matrix.inv_eq_right_inv
  conv_lhs => lhs; rw [hB]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
    Matrix.mul_nonsing_inv _ h1.det_pos.ne'.isUnit,
    Matrix.mul_nonsing_inv _ h2.det_pos.ne'.isUnit,Matrix.fromBlocks_one]

theorem originalJoinedMarkedGaussianFactor944 (w:Windows (I₁⊕I₂) G) (A:Rows G R)
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (hp:∀ v u,p v=p u ↔
      (mixedPackingGraph944 (fun v=>(a v).complete)).Reachable v u)
    (owner:(I₁⊕I₂)→V) (hW:∀ i,w.patch i⊆(a (owner i)).numerical)
    (h:∀ i:I₁,∀ j:I₂,p (owner (.inl i))≠p (owner (.inr j)))
    (hC:(w.cov A).PosDef) (b:ℂ) (hb:0<b.re)
    (x:I₁→ℝ) (y:I₂→ℝ):
    let Q:=(w.cov A)⁻¹
    let Q1:=((w.cov A).toBlocks₁₁)⁻¹
    let Q2:=((w.cov A).toBlocks₂₂)⁻¹
    Complex.exp (-b*(originalRealQuadratic944 Q (Sum.elim x y):ℂ)/2) /
        originalComplexPartition944 Q b =
      (Complex.exp (-b*(originalRealQuadratic944 Q1 x:ℂ)/2) /
        originalComplexPartition944 Q1 b) *
      (Complex.exp (-b*(originalRealQuadratic944 Q2 y:ℂ)/2) /
        originalComplexPartition944 Q2 b):=by
  intro Q Q1 Q2
  have hB:Q=fromBlocks Q1 0 0 Q2:=originalJoinedMarkedPrecisionBlock944 w A a p hp owner hW h hC
  have hQ:Q.PosDef:=hC.inv
  have h2:Q2.PosDef:=(originalSelectedCovariancePD944 _ hC (Function.Embedding.inr)).inv
  have hBQ:(fromBlocks Q1 (0:Matrix I₁ I₂ ℝ) (0:Matrix I₂ I₁ ℝ) Q2).PosDef:=hB ▸ hQ
  have hp0:=originalComplexPartitionFactor944 Q1 (0:Matrix I₁ I₂ ℝ) Q2 h2
    (by simpa using hBQ) b hb
  have hs:originalSchur944 Q1 (0:Matrix I₁ I₂ ℝ) Q2=Q1:=by simp [originalSchur944]
  rw [hs,Matrix.conjTranspose_zero] at hp0
  have hpart:originalComplexPartition944 Q b=
      originalComplexPartition944 Q1 b*originalComplexPartition944 Q2 b:=by rw [hB,hp0]
  have he:=originalSchurSquare944 Q1 (0:Matrix I₁ I₂ ℝ) Q2 h2 x y
  rw [hs,Matrix.conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mulVec,zero_add] at he
  have hquad:originalRealQuadratic944 Q (Sum.elim x y)=
      originalRealQuadratic944 Q1 x+originalRealQuadratic944 Q2 y:=by rw [hB,he]
  rw [hquad,hpart,←mul_div_mul_comm]
  push_cast
  rw [←Complex.exp_add]
  congr 2
  ring

#print axioms originalJoinedMarkedCovBlock944
#print axioms originalJoinedMarkedPrecisionBlock944
#print axioms originalJoinedMarkedGaussianFactor944
end XuGap.MagneticGrid
