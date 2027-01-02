import MayerSeries.Exchange

/-! Use the exact Hölder dual of the fourth norm. No independence of the insertion or of the selected labels is required. -/
namespace XuGap.MayerSeries
noncomputable section
open scoped BigOperators

open MeasureTheory Filter
open scoped ENNReal
variable {T X : Type} [MeasurableSpace X] {ν : Measure X} {F : T → X → ℂ}

theorem conjugate : ENNReal.HolderTriple 4 (4/3) 1 := by
  apply ENNReal.HolderConjugate.of_toReal
  norm_num
  constructor <;> norm_num

theorem insert_bound {f h : X → ℂ} {b : ℝ} (hf : MemLp f 4 ν)
    (bound : eLpNorm f 4 ν ≤ ENNReal.ofReal b) (hb : 0 ≤ b)
    (ht : MemLp h (4/3) ν) :
    Integrable (fun z => f z * h z) ν ∧
    (∫ z, ‖f z * h z‖ ∂ν) ≤ b * (eLpNorm h (4/3) ν).toReal := by
  letI := conjugate
  have ih : Integrable (fun z => f z * h z) ν := hf.integrable_mul ht
  refine ⟨ih,?_⟩
  have v : eLpNorm (fun z => f z * h z) 1 ν ≤ ENNReal.ofReal b * eLpNorm h (4/3) ν :=
    (eLpNorm_smul_le_mul_eLpNorm (p:=4) (q:=4/3) (r:=1) ht.1 hf.1).trans
      (mul_le_mul_left bound _)
  rw [integral_norm_eq_lintegral_enorm ih.1,← eLpNorm_one_eq_lintegral_enorm]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht.2.ne) v).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb]

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.conjugate
#print axioms XuGap.MayerSeries.insert_bound
