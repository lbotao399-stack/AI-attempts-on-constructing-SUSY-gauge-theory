import ReadingFit.Part

/-! The donor free projection in the notation of Bands (3), with its literal smooth value at the origin. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
namespace ReadingFit

def naive (v : Vector4) : SpinMat :=
  (1/2:ℂ) • (1:SpinMat) +
    (((1 - (sq v:ℂ)) / (2*(1+(sq v:ℂ)))) • gradingSpin +
    ∑ μ, ((v μ:ℂ)/(1+(sq v:ℂ))) • vertex μ)

variable (M j : ℕ) [NeZero M] (θ : ℝ)

def band (p : Vector4) := projector (scalar M j θ p) (vector M j θ p)

theorem projection (p : Vector4) :
    star (band M j θ p) = band M j θ p ∧ band M j θ p * band M j θ p = band M j θ p :=
  ⟨projector_adj _ _,projector_square _ _ (sphere _ _ _ _)⟩

theorem true_formula (p : Vector4) (e : low (scale M p) ≠ 0) :
    band M j θ p = naive (aliasSum M j θ p) := by
  obtain ⟨a,b⟩ := regularized M j θ p e
  have ne : 1 + (sq (aliasSum M j θ p):ℂ) ≠ 0 := by
    have x : 0 ≤ sq (aliasSum M j θ p) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact_mod_cast (ne_of_gt (show 0 < 1 + sq (aliasSum M j θ p) by linarith))
  rw [band,projector,mid,a,naive,slash]
  simp only [b,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one]
  congr 3
  field_simp
  ring

theorem minus (i k : Fin 4) :
    band M j θ 0 i k = if i.val < 2 then 0 else if i = k then 1 else 0 := by
  have v : vector M j θ 0 = 0 := funext (vector_zero M j θ)
  rw [band,scalar_zero,v,projector,mid,slash]
  simp only [Pi.zero_apply,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero,
    add_zero,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  fin_cases i <;> fin_cases k <;> norm_num [gradingSpin]

end ReadingFit

#print axioms ReadingFit.projection
#print axioms ReadingFit.true_formula
#print axioms ReadingFit.minus
