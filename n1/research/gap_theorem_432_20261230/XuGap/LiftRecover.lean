import XuGap.CompactProduct
import XuGap.LiftColumn
import XuGap.ShortTime

/-!
# Undo a single fixed real average on the compressed unit band
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : H →L[ℂ] H} {Ω : H} {Y : ℕ → H →L[ℂ] H} {m : ℕ} {C : ℝ}

variable (p : LiftCuts V Ω) (h : LiftGrowth V Y m C)

def LiftCuts.forward : BandFlow H 1 where
  U := p.U 0
  G := Complex.I • p.generator 0
  initial := p.start 0
  generator := by
    rw [norm_smul Complex.I (p.generator 0),Complex.norm_I,one_mul]
    simpa using unit_generator_bound (p.unit 0)
  contract := p.contract 0
  derivative := p.positive 0

def LiftCuts.backward : BandFlow H 1 where
  U t := p.U 0 (-t)
  G := -Complex.I • p.generator 0
  initial := by rw [neg_zero,p.start]
  generator := by
    rw [norm_smul (-Complex.I) (p.generator 0),norm_neg,Complex.norm_I,one_mul]
    simpa using unit_generator_bound (p.unit 0)
  contract t := p.contract 0 (-t)
  derivative t := by
    rw [smul_mul_assoc,(p.commute _).eq,← mul_smul_comm]
    exact p.negative t

theorem LiftCuts.read (h : LiftGrowth V Y m C) (f : TimeTest) :
    V * p.column h f = V * (p.transfer h).part f 0 0 := by
  let L := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) V
  change L ((p.transfer h).translate f 0) = _
  rw [LowerTransfer.translate,L.map_tsum ((p.transfer h).summable f 0),
    tsum_eq_single (f := fun j => L ((p.transfer h).part f j 0)) 0
      (fun j hj => p.zero_high h f j hj)]
  rfl

theorem LiftCuts.first (h : LiftGrowth V Y m C) (t : ℝ) :
    V * p.block Y 0 t = bandConjugation p.forward p.backward t (Y 0) := by
  have e : V * (V * Y 0 * V) = Y 0 := by
    rw [← mul_assoc,← mul_assoc,p.idem,h.low]
  change V * p.block Y 0 t = p.U 0 t * Y 0 * p.U 0 (-t)
  rw [block,p.initial,← mul_assoc,← mul_assoc,(p.reduce _ _).eq,
    mul_assoc _ V _,e]

end XuGap
