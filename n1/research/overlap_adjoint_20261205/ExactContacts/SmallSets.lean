import ExactContacts.TubeSize

/-!
# Small-set estimates for an arbitrary measurable observable
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {r K δ : ℝ}

def scarce (δ : ℝ) (s : Set (Config n)) : Prop :=
  (linkMeasure n).real s ≤ (δ*(n:ℝ)⁻¹^9)^(n^4)

theorem many_tubes {I : Type} [Fintype I] (U : I → Config n)
    (c : (Fintype.card I:ℝ) ≤ K^(n^4)) (p : 0 < r) (t : r ≤ 1) :
    scarce (K * (46656 * 24^12 * r^9)) (⋃ j, tube (U j) (r/n)) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have h := zero_lt_one.trans_le hn
  have e : r/n ≤ 1 := (div_le_one h).mpr (t.trans hn)
  unfold scarce
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => tube_upper (by positivity) (U i) e)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right c (by positivity)).trans ?_
  rw [←mul_pow,div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem tube_radius (k : 0 < K) (d : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ n : ℕ, ∀ [NeZero n], ∀ I : Type, ∀ [Fintype I],
      (Fintype.card I:ℝ) ≤ K^(n^4) → ∀ U : I → Config n,
        scarce δ (⋃ j, tube (U j) (r/n)) := by
  let r := min 1 (δ/(K*(46656*24^12)))
  have p : 0 < r := by unfold r; positivity
  have a : r ≤ 1 := min_le_left _ _
  refine ⟨r,p,a,fun n _ I _ c U => ?_⟩
  refine le_trans (many_tubes U c p a) (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right ?_ (by positivity)) _)
  rw [←mul_assoc]
  exact (le_div_iff₀' (by positivity)).mp
    ((pow_le_of_le_one p.le a (by decide : (9:ℕ) ≠ 0)).trans (min_le_right _ _))

omit [NeZero n] in
theorem scarce_integral {β q d : ℝ} {s : Set (Config n)} (k : 0 < K)
    (t : scarce (q*d/K) s) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Config n → E) (h : ∀ A ∈ s, ‖f A‖ ≤ K^(n^4) * Real.exp β^(6*n^4)) :
    ‖∫ A in s, f A ∂linkMeasure n‖ ≤ q^(n^4) *
      (Real.exp β^(6*n^4) * (d*(n:ℝ)⁻¹^9)^(n^4)) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) h).trans ?_
  refine (mul_le_mul_of_nonneg_left t (by positivity)).trans ?_
  rw [mul_right_comm,←mul_pow,←mul_assoc K,mul_div_cancel₀ _ k.ne',mul_assoc q,mul_pow]
  exact le_of_eq (by ring)

end ExactContacts.Marked
