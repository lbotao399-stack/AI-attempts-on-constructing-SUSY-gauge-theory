import TargetReconstruction.Rotation.StepSym

/-! # Positivity and monotonicity on the time axis -/

namespace TargetReconstruction.Rotation.Step
open Filter Topology MeasureTheory Paper Complex
noncomputable section


open scoped ComplexConjugate
variable {K : Tensor}

private def test (K : Tensor) (c : I4 → I4 → ℂ) (t : ℝ) :=
  ∑ i, ∑ j, ∑ k, ∑ l, conj (c i j) * c k l * tensorSign i j * A (K i j k l) 3 t

private lemma decreasingTest (h : StressPair K) (c : I4 → I4 → ℂ)
    {s t : ℝ} (hs : 0 < s) (st : s ≤ t) : ‖test K c t‖ ≤ (test K c s).re := by
  obtain ⟨m,hm,hc,e⟩ := h.spectral c s hs
  let F (r : ℝ) (p : Space) := Real.exp (-((r-s) * p 3))
  have formula (r : ℝ) (hr : s ≤ r) : test K c r = ((∫ p, F r p ∂m) : ℝ) := by
    have u : (r • axis 3) 3 = r := by simp [axis]
    unfold test A slice
    rw [e (r • axis 3) (u.symm ▸ hr),u,← integral_complex_ofReal]
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    have z : ∑ i ∈ Finset.univ.erase (3 : I4), (r • axis 3) i * p i = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [axis,(Finset.mem_erase.mp hi).1]
    simp [weight,z,F]
  rw [formula t st,formula s le_rfl,ofReal_re,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun _ => Real.exp_pos _ |>.le))]
  have le : F t ≤ᵐ[m] F s := by
    have ae : ∀ᵐ p ∂m, p ∈ ConeAt 3 := ae_iff.mpr hc
    filter_upwards [ae] with p hp
    apply Real.exp_le_exp.mpr
    simpa only [sub_self,zero_mul,neg_zero] using neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr st) hp.1)
  have i : Integrable (F s) m := by simp [F]
  refine integral_mono_ae (i.mono' (show Continuous (F t) by unfold F;fun_prop).aestronglyMeasurable ?_) i le
  filter_upwards [le] with p hp
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact hp

private def oneAt (a b i j : I4) : ℂ := if i = a then if j = b then 1 else 0 else 0

lemma positive (h : StressPair K) (a b : I4) (s t : ℝ) (hs : 0 < s) (st : s ≤ t) :
    ‖tensorSign a b * A (K a b a b) 3 t‖ ≤
      (tensorSign a b * A (K a b a b) 3 s).re := by
  simpa [test,oneAt,apply_ite (conj : ℂ → ℂ),ite_mul,mul_ite] using
    decreasingTest h (oneAt a b) hs st

private lemma signD (i : I4) : tensorSign i i = 1 := by
  unfold tensorSign
  split <;> norm_num

private lemma both (a b : I4) (u : ℝ) {t : ℝ} (ht : 0 < t) (h : StressPair K) :
    test K (oneAt a a + (u : ℂ) • oneAt b b) t =
      A (K a a a a) 3 t + 2 * u * A (K a a b b) 3 t + (u : ℂ)^2 * A (K b b b b) 3 t := by
  have e : A (K b b a a) 3 t = A (K a a b b) 3 t :=
    field_eq h _ _ _ _ (axis_ne 3 ht)
  simp only [test,Pi.add_apply, Pi.smul_apply, smul_eq_mul,map_add,map_mul,conj_ofReal,
    add_mul,mul_add,Finset.sum_add_distrib]
  simp [oneAt,apply_ite (conj : ℂ → ℂ), ite_mul,mul_ite,signD,e]
  <;> ring

private lemma bound {x y z : ℂ}
    (p : ‖x + 2*z + y‖ ≤ (x + 2*z + y).re)
    (n : ‖x - 2*z + y‖ ≤ (x - 2*z + y).re) : ‖z‖ ≤ ‖x‖ + ‖y‖ := by
  have e := norm_sub_le (x+2*z+y) (x-2*z+y)
  rw [show x+2*z+y-(x-2*z+y) = 4*z by ring, norm_mul,Complex.norm_ofNat] at e
  simp only [add_re,sub_re] at p n
  linarith [re_le_norm x,re_le_norm y,norm_nonneg x,norm_nonneg y]

lemma cross (h : StressPair K) (a b : I4) {t : ℝ} (ht : 0 < t) :
    ‖A (K a a b b) 3 t‖ ≤ ‖A (K a a a a) 3 t‖ + ‖A (K b b b b) 3 t‖ := by
  have aux (u : ℝ) := decreasingTest h (oneAt a a + (u : ℂ) • oneAt b b) ht le_rfl
  simp_rw [both a b _ ht h] at aux
  apply bound
  · simpa using aux 1
  · simpa [sub_eq_add_neg] using aux (-1)
