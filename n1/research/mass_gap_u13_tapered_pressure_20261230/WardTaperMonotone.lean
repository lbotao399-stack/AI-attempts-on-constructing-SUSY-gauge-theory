import XuGap.WardTaperOrder

/-!
# Componentwise increase of the modulus with zeros and unit mass allowed
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I] [DecidableEq I]

variable {a b : I → ℝ} {O : Matrix I I ℂ}

theorem diag_diff (hab : ∀ i, a i < b i) :
    rem b = rem a - root (b-a) * root (b-a) := by
  rw [rem,rem,root,diag_mul]
  ext i j
  by_cases hij : i=j
  · subst j
    have h : 0 ≤ b i - a i := (sub_pos.mpr (hab i)).le
    simp [diag, ← pow_two,← Complex.ofReal_pow, Real.sq_sqrt h]
  · simp [diag,hij]

theorem amplitude_strict_step (ho : circle O) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i < b i) : amplitude a O ≤ amplitude b O := by
  apply Real.sqrt_le_sqrt
  rw [diag_diff hab]
  have hp : IsUnit (root (b-a)).det :=
    diag_unit fun i => Real.sqrt_pos.mpr (sub_pos.mpr (hab i))
  exact raise_mono ho (diag_star _) (remainder ha) hp

theorem amplitude_cont (b : I → ℝ) (O : Matrix I I ℂ) :
    Continuous (fun t : ℝ => amplitude (fun i => b i+t) O) := by
  have h : Continuous (fun (t : ℝ) (i : I) => ((1-(b i+t) : ℝ):ℂ)) := by
    apply continuous_pi
    intro i
    fun_prop
  have hb : Continuous fun t : ℝ => base (rem (fun i => b i+t)) O :=
    continuous_const.sub (h.matrix_diagonal.mul continuous_const)
  exact hb.matrix_det.norm.sqrt

open Filter Topology in
theorem amplitude_mono (ho : circle O) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ b i) : amplitude a O ≤ amplitude b O := by
  have ht := (amplitude_cont b O).continuousWithinAt (s := Set.Ioi 0) (x := 0)
  have he : Tendsto (fun t : ℝ => amplitude (fun i => b i+t) O) (𝓝[>] 0)
        (𝓝 (amplitude b O)) := by
    simpa only [ContinuousWithinAt,add_zero] using ht
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact amplitude_strict_step ho ha fun i => (hab i).trans_lt (lt_add_of_pos_right _ ht)

#print axioms XuGap.WardTaper.diag_diff
#print axioms XuGap.WardTaper.amplitude_strict_step
#print axioms XuGap.WardTaper.amplitude_cont
#print axioms XuGap.WardTaper.amplitude_mono

end XuGap.WardTaper
