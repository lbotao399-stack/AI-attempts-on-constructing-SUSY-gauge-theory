import XuGap.NativeMagneticColorPerturbL2947
import XuGap.NativeMagneticUnperturbedOpposite947
import XuGap.NativeMagneticGroundReaders947
import XuGap.MagneticCoverCov947
namespace XuGap.NativeMagneticPhysicalRows947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace Matrix
open XuGap.MagneticSpin947 XuGap.MagneticCoverDescent947 XuGap.MagneticMeasureBounds947
open XuGap.MagneticCoverCov947 XuGap.MagneticNegativeFlux947 XuGap.MagneticPhysicalSeam947
open XuGap.NativeMagneticColorL2947 XuGap.NativeMagneticColorPerturbL2947
open XuGap.MagneticDiracAnticommutator947 XuGap.MagneticMixedDerivatives947
open XuGap.NativeMagneticUnperturbedOpposite947 XuGap.NativeMagneticGroundReaders947
open XuGap.MagneticGroundCover947

theorem row_mem (f:MagCoord→Spin) (hf:Continuous f)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x) :
    MemLp (descend f) 2 mu :=
  continuous_product_memLp 2 _ (descend_continuous f hf h1 h3)

theorem row_D_mem (m n:ℕ) (i j:Fin 4) (f:MagCoord→Spin) (hf:ContDiff ℝ 2 f)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x) :
    MemLp (descend (D m n i j f)) 2 mu :=
  row_mem _ (D_contDiff_one m n i j f hf).continuous
    (D_periodic_y m n i j 1 (Or.inl rfl) f (hf.differentiable (by norm_num)) h1)
    (D_periodic_y m n i j 3 (Or.inr rfl) f (hf.differentiable (by norm_num)) h3)

theorem row_negativeD_mem (m n:ℕ) (i j:Fin 4) (f:MagCoord→Spin) (hf:ContDiff ℝ 2 f)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x) :
    MemLp (descend (negativeD m n i j f)) 2 mu :=by
  let F:=spinJ ∘ f
  have hF:ContDiff ℝ 2 F:=(spinJ_contDiff 2).comp hf
  have hs1(x:MagCoord):F (x+e 1)=F x:=by simp [F,h1]
  have hs3(x:MagCoord):F (x+e 3)=F x:=by simp [F,h3]
  have hh:=row_D_mem m n i j F hF hs1 hs3
  have he : descend (negativeD m n i j f) = fun z=> -spinJ (descend (D m n i j F) z):=by
    funext z
    unfold descend F
    rw [spinJ_negative_D m n i j f _ ((hf.differentiable (by norm_num)) _),spinJ_sq,neg_neg]
  rw [he]
  exact ((spinJReal.toContinuousLinearMap.comp_memLp' hh)).neg

theorem read_Dplus_zero (f:MagCoord→Spin) (hf:ContDiff ℝ 2 f)
    (hs:∀ i x,f (x+e i)=phase 1 2 i x • f x)
    (i j:Fin 4) (hij:(i=0∧j=1)∨(i=2∧j=3))
    (h:MemLp (descend (D 1 2 i j f)) 2 mu):
    ⟪groundPlusL2,rowOf _ h⟫_ℂ=0:=by
  rw [readerPlus_integral]
  have hh:=ground_reader_zero_D f (hf.of_le (by norm_num)) hs i j hij
  simp_rw [positiveGroundCover_descend] at hh
  exact hh

theorem read_Dminus_zero (f:MagCoord→Spin) (hf:ContDiff ℝ 2 f)
    (hs:∀ i x,f (x+e i)=negativePhase 1 2 i x • f x)
    (i j:Fin 4) (hij:(i=0∧j=1)∨(i=2∧j=3))
    (h:MemLp (descend (negativeD 1 2 i j f)) 2 mu):
    ⟪groundMinusL2,rowOf _ h⟫_ℂ=0:=by
  rw [readerMinus_integral]
  have hh:=negative_ground_reader_zero_D f (hf.of_le (by norm_num)) hs i j hij
  change (∫ z,⟪spinJ (descend (positiveGroundCover 1 2 (by norm_num) (by norm_num) (0,0)) z),descend (negativeD 1 2 i j f) z⟫_ℂ∂mu)=0 at hh
  simp_rw [positiveGroundCover_descend] at hh
  exact hh
end
end XuGap.NativeMagneticPhysicalRows947
#print axioms XuGap.NativeMagneticPhysicalRows947.row_mem
#print axioms XuGap.NativeMagneticPhysicalRows947.row_D_mem
#print axioms XuGap.NativeMagneticPhysicalRows947.row_negativeD_mem
#print axioms XuGap.NativeMagneticPhysicalRows947.read_Dplus_zero
#print axioms XuGap.NativeMagneticPhysicalRows947.read_Dminus_zero
