import XuGap.LineBessel
import XuGap.ModeProjection

/-!
# The zero projection has total mass two on the plus colour lines

The minus lines vanish by the grade equation. The total is
exactly half the complex trace.
-/

noncomputable section
open Matrix Module
open scoped Kronecker
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}

theorem plusKernel.line_total (k : plusKernel D K) (h : chargedOverlap D)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4) :
    ∑ p, lineMass K p = 2 := by
  have ht := congrArg Complex.re (k.trace_four hd)
  rw [trace, ← (pairOrder n).sum_comp, Fintype.sum_prod_type,Complex.re_sum] at ht
  have hs (p : MajoranaPairs n) :
      (∑ a, K.diag (pairOrder n (p,a))).re = 2 * lineMass K p := by
    change (∑ a, lineBlock K p p a a).re = _
    rw [Fin.sum_univ_two, k.diagonal h p]
    simp [two_mul]
  simp only [hs,← Finset.mul_sum] at ht
  norm_num at ht
  linarith

theorem plusKernel.minus_zero (k : plusKernel D K) (x : BoxSite n) (a : Fin 3) :
    lineMass K ((x,1),a) = 0 := by
  let i := lineIndex ((x,1),a) 0
  have hg : (spinGrade n * K) i i = -K i i := by
    simp only [i,lineIndex,pairOrder, Equiv.coe_fn_mk,spinGrade,liftSpin,boxChir,
      Matrix.mul_apply,Fintype.sum_prod_type, kronecker_apply,Matrix.one_apply,
      Prod.mk.injEq,ite_mul, mul_ite,mul_zero,zero_mul,mul_one,one_mul,ite_and,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp [Fin.sum_univ_two,sigmaZ]
  rw [k.plus] at hg
  have hz : K i i = 0 := by linear_combination hg / 2
  change (K i i).re = 0
  rw [hz,Complex.zero_re]

theorem plus_sum (w : MajoranaPairs n → ℝ)
    (hz : ∀ x a, w ((x,1),a) = 0) :
    ∑ p, w p = ∑ x, ∑ a, w (plusLabel x a) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, plusLabel, hz]

def siteMass (K : CBlock (FullSlot n)) (x : BoxSite n) :=
  ∑ a, lineMass K (plusLabel x a)

def siteOverlap (K : CBlock (FullSlot n)) (x y : BoxSite n) :=
  ∑ a, ∑ b, lineOverlap K (plusLabel x a) (plusLabel y b)

theorem plusKernel.site_total (k : plusKernel D K) (h : chargedOverlap D)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4) : ∑ x, siteMass K x = 2 := by
  rw [← k.line_total h hd,plus_sum _ k.minus_zero]
  rfl

theorem plusKernel.site_bessel (k : plusKernel D K) (h : chargedOverlap D)
    (x : BoxSite n) : ∑ y, siteOverlap K x y = siteMass K x := by
  unfold siteOverlap siteMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← k.bessel]
  symm
  apply plus_sum
  intro y b
  rw [k.overlap_comm h]
  exact le_antisymm ((k.overlap_le _ _).trans_eq (k.minus_zero y b)) (lineOverlap_nonneg _ _ _)

end XuGap

#print axioms XuGap.plusKernel.line_total
#print axioms XuGap.plusKernel.minus_zero
#print axioms XuGap.plus_sum
#print axioms XuGap.plusKernel.site_total
#print axioms XuGap.plusKernel.site_bessel
