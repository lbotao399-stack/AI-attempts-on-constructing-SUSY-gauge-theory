import ChargeLimit.ContactPair

/-! Exact SU(2) plaquette energy in the article's normalization. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Complex
open scoped Matrix.Norms.L2Operator

def energy (g : SU2) : ℝ := 1 - (g.val 0 0).re ^ 2

lemma unit_coordinates (g : SU2) :
    (g.val 0 0).re ^ 2 + (g.val 0 0).im ^ 2 +
      (g.val 0 1).re ^ 2 + (g.val 0 1).im ^ 2 = 1 := by
  have h := (mem_specialUnitaryGroup_iff.mp g.property).2
  obtain ⟨h₁,h₂⟩ := quaternion_su g
  rw [det_fin_two,h₁,h₂] at h
  have e := congrArg Complex.re h
  simp only [sub_re,mul_re,star_def,conj_re,conj_im,neg_re,neg_im,one_re] at e
  linarith

lemma energy_nonneg (g : SU2) : 0 ≤ energy g := by
  unfold energy
  nlinarith [unit_coordinates g,sq_nonneg (g.val 0 0).im,
    sq_nonneg (g.val 0 1).re,sq_nonneg (g.val 0 1).im]

lemma energy_upper (g : SU2) : energy g ≤ ‖g.val - 1‖ ^ 2 := by
  rw [size_trace,trace_fin_two,(quaternion_su g).1]
  simp only [add_re,star_def,conj_re]
  apply le_trans _ (le_abs_self _)
  unfold energy
  nlinarith [sq_nonneg (1 - (g.val 0 0).re)]

lemma energy_continuous : Continuous energy := by
  have h : Continuous fun g : SU2 => g.val 0 0 := continuous_subtype_val.matrix_elem 0 0
  exact continuous_const.sub ((Complex.continuous_re.comp h).pow 2)

lemma energy_arc (t : ℝ) : energy (arc 0 t) = Real.sin t ^ 2 := by
  simp [energy,arc,pauli,-Complex.ofReal_cos]
  linarith [Real.sin_sq_add_cos_sq t]

lemma energy_formula (g : SU2) :
    ∑ a, (trace (pauli a * g.val) / (2 * I)) ^ 2 = (energy g : ℂ) := by
  have e (a : Fin 3) : trace (pauli a * g.val) / (2 * I) =
      ((![ (g.val 0 1).im, (g.val 0 1).re, (g.val 0 0).im ] a : ℝ) : ℂ) := by
    rw [div_eq_iff (by exact mul_ne_zero (by norm_num) I_ne_zero)]
    obtain ⟨h₁,h₂⟩ := quaternion_su g
    simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,h₁,h₂]
    fin_cases a <;> apply Complex.ext <;> simp [pauli] <;> ring
  simp only [e,Fin.sum_univ_three]
  change ((g.val 0 1).im:ℂ) ^ 2 + ((g.val 0 1).re:ℂ) ^ 2 +
    ((g.val 0 0).im:ℂ) ^ 2 = (energy g : ℂ)
  norm_cast
  unfold energy
  linarith [unit_coordinates g]

def curvature (x : Lattice N) (i k : Fin 4) (U : GaugeField (N*2)) :=
  energy (plaquette U (fineSite x) i k)

theorem local_energy {cut : Lattice N} {V : GaugeField N} {j : ℤ}
    (hr : Paper.Regular V) (hj : latticeIndex cut V = 4*j)
    (x : Lattice N) (i k : Fin 4) (U : GaugeField (N*2)) :
    reading cut V (localPair x i k U) = (curvature x i k U : ℂ) * reading cut V 1 := by
  rw [local_pair hr hj]
  exact congrArg (· * _) (energy_formula _)

end ChargeLimit.Contact
