import XuGap.WardGramWeight

/-!
# The physical spacing cancels once per smeared insertion

The counting norm of a test times a² is the discrete physical L²
norm. The factor a⁴ inside its square has not been dropped.
-/

noncomputable section
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {n k : ℕ}

def physicalLen (a : ℝ) (v : Slot n → ℂ) := a^2 * len v

theorem physicalLen_sq (a : ℝ) (v : Slot n → ℂ) :
    physicalLen a v ^ 2 = a^4 * ∑ j, ‖v j‖ ^ 2 := by
  rw [physicalLen,mul_pow,len_sq,← pow_mul]

theorem physicalLen_nn (a : ℝ) (v : Slot n → ℂ) :
    0 ≤ physicalLen a v := mul_nonneg (sq_nonneg _) (len_nonneg _)

theorem spacing {a : ℝ} (ha : 0 < a) (v : Slot n → ℂ) :
    Real.sqrt a⁻¹ * len (smearedGluinoRow a v) = physicalLen a v := by
  change Real.sqrt a⁻¹ * len (((a^2 * Real.sqrt a:ℝ):ℂ) • v) = _
  rw [len_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    Real.sqrt_inv,physicalLen]
  have hs := Real.sqrt_pos.mpr ha
  field_simp
  ring

variable [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)

theorem physical_word (e : Even n) (hU : gaugeDensity β U ≠ 0)
    (hm : 0 ≤ m) {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 0 < p)
    (f : Fin k → Slot n → ℂ) :
    ‖fieldWord U m k (fun i => smearedGluinoRow a (f i))‖ ≤
      pressure (kernel U m) p a * ∏ i, physicalLen a (f i) := by
  have h := soft_word β U m (fun i => smearedGluinoRow a (f i)) e hU hm ha hp
  simpa only [spacing ha] using h

#print axioms XuGap.WardGram.physicalLen
#print axioms XuGap.WardGram.physicalLen_sq
#print axioms XuGap.WardGram.physicalLen_nn
#print axioms XuGap.WardGram.spacing
#print axioms XuGap.WardGram.physical_word

end XuGap.WardGram
