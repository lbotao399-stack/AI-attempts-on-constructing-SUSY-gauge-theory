import RankBounds

/-! Uniform finite-rank connected logarithm estimates using exact signed
positional convolution. The constants are finite rank combinatorial costs,
not RG or volume bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology SchwartzMap BigOperators
open Step18.Canonical Step17Prep.Product Step17Prep.Subset Step17Prep.Exponent
open Step17Prep.Log Step17Prep.Jet Step17Prep.TranslationAverage
open Step17Prep.JointDensity Step17Prep.JointRealization Step17Prep.JointUniform
namespace Step17Prep.CorrectedUniform

/-- The actual augmentation differs from Z by the exact vacuum unit. -/
theorem aug_profileBound (m N : ℕ) (C : ℝ) (Z : Coeff Letter)
    (hZ : ProfileBound (jetWeight m) N C Z) :
    ProfileBound (jetWeight m) N (C+1) (aug Z) := by
  intro w hw
  change ‖Z w-oneCoeff w‖≤_
  calc
    _ ≤ ‖Z w‖+‖(oneCoeff : Coeff Letter) w‖ := norm_sub_le _ _
    _ ≤ C*weight (jetWeight m) w+1*weight (jetWeight m) w :=
      add_le_add (hZ w hw) (one_profileBound (jetWeight m) (jetWeight_nonneg m) N w hw)
    _ = _ := by ring

/-- Dropping 1/(n+1) costs at most one, but the actual positive power
n+1 and rank cutoff are preserved. No bound on the raw scalar C is used. -/
def logConstant (N : ℕ) (C : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N,((2:ℝ)^N*(C+1))^(n+1)

theorem logConstant_nonneg (N : ℕ) (C : ℝ) (hC : 0≤C) : 0≤logConstant N C := by
  unfold logConstant
  positivity

theorem log_profileBound (m N : ℕ) (C : ℝ) (hC : 0≤C) (Z : Coeff Letter)
    (hZ : ProfileBound (jetWeight m) N C Z) :
    ProfileBound (jetWeight m) N (logConstant N C) (actualLog grade Z) := by
  intro w hw
  rw [actualLog,truncLog_apply,logConstant,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ Finset.range w.length,((2:ℝ)^N*(C+1))^(n+1)*weight (jetWeight m) w := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_inv,Complex.norm_natCast]
      have hn' : (((n+1:ℕ):ℝ)⁻¹)≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
      calc
        _ ≤ 1*(((2:ℝ)^N*(C+1))^(n+1)*weight (jetWeight m) w) :=
          mul_le_mul hn' (power_profileBound (jetWeight m) (jetWeight_nonneg m) N (C+1)
            (by positivity) (aug Z) (aug_profileBound m N C Z hZ) (n+1) w hw)
            (norm_nonneg _) (by norm_num)
        _ = _ := one_mul _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hw)
      (fun _ _ _=>mul_nonneg (by positivity) (weight_jet_nonneg _ _))

theorem restrictedLog_bound {Z : Coeff Letter} (h : UniformTranslatedProductBound Z) (N : ℕ) :
    ProfileBound (jetWeight (rankOrder h N)) N (logConstant N (rankConstant h N))
      (boxRestrict (actualLog grade Z)) := by
  rw [←boxRestrict_log]
  exact log_profileBound _ N _ (rankConstant_nonneg h N) _ (boxRestrict_profileBound h N)

theorem boxLog_bound {Z : Coeff Letter} (h : UniformTranslatedProductBound Z) (N : ℕ)
    (w : List Letter) (hw : w.length≤N) (hb : BoxWord w) :
    ‖actualLog grade Z w‖≤logConstant N (rankConstant h N)*weight (jetWeight (rankOrder h N)) w := by
  have hh := restrictedLog_bound h N w hw
  rwa [boxRestrict_at _ _ hb] at hh

theorem translatedLog_bound {Z : Coeff Letter} (h : UniformTranslatedProductBound Z) (N : ℕ)
    (w : List Letter) (hw : w.length≤N) (hb : BoxWord w) (x : Coordinates) :
    ‖translatedCoeff (actualLog grade Z) x w‖≤
      logConstant N (rankConstant h N)*weight (jetWeight (rankOrder h N)) w := by
  let v : Paper.Space := WithLp.toLp 2 x
  have hh := boxLog_bound h N (w.map (translateLetter v)) (by simpa using hw)
    ((boxWord_translate v w).mpr hb)
  rw [weight_translate] at hh
  exact hh

end Step17Prep.CorrectedUniform
