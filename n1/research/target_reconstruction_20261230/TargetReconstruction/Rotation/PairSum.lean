import TargetReconstruction.Rotation.PairBase

/-! # Summation of the spectral estimates in energy intervals -/

namespace TargetReconstruction.Rotation.Pair
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

def Local (m : Measure Space) (ε D : ℝ) (M : ℕ) :=
  ∀ n : ℕ, 1 ≤ n → ∃ g : Space → ℝ, Integrable g m ∧ (∀ q, 0 ≤ g q) ∧
    (∀ q ∈ ConeAt 3, ε * q 3 ≤ n → Real.exp (-(ε*q 3))^2 ≤ g q) ∧
    (∫ q, g q ∂m) ≤ D * n^M

def factor (M : ℕ) : ℝ := ∑' n : ℕ, (n : ℝ)^M * Real.exp (-1)^n

private lemma series (M : ℕ) :
    Summable (fun n : ℕ => (n : ℝ)^M * Real.exp (-1)^n) :=
  summable_pow_mul_geometric_of_norm_lt_one M
    (by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]; norm_num)

lemma sumBound {m : Measure Space} [IsFiniteMeasure m] (hm : m (ConeAt 3)ᶜ = 0)
    {ε D : ℝ} {M : ℕ} (he : 0 < ε) (hd : 0 ≤ D) (h : Local m ε D M) (x : Space) :
    ‖∫ q, weight 3 (3*ε) x q ∂m‖ ≤ Real.exp 1 * D * factor M := by
  choose! g hi hp hg hu using h
  let a (n : ℕ) := Real.exp 1 * Real.exp (-1)^n
  have ap (n : ℕ) : 0 ≤ a n := by unfold a; positivity
  have ae (n : ℕ) : a n = Real.exp (1 - n) := by
    rw [show (1 - (n : ℝ)) = 1 + (n:ℝ) * (-1) by ring, Real.exp_add,Real.exp_nat_mul]
  have estimate (N : ℕ) :
      ‖∫ q, weight 3 (3*ε) x q ∂m‖ ≤ Real.exp 1 * D * factor M +
        m.real Set.univ * Real.exp (-(N:ℝ)) := by
    let s := Finset.Icc 1 N
    have hgi (i : ℕ) (his : i ∈ s) : Integrable (fun q => a i * g i q) m :=
      (hi i (Finset.mem_Icc.mp his).1).const_mul _
    have si := integrable_finsetSum s hgi
    apply (norm_integral_le_integral_norm _).trans
    refine (integral_mono_ae (wi hm (show 0 ≤ 3*ε by positivity) x).norm
      (si.add (integrable_const (Real.exp (-(N:ℝ))))) ?_).trans ?_
    swap
    · simp only [Pi.add_apply]
      rw [integral_add si (integrable_const _),integral_const, smul_eq_mul,
        integral_finsetSum s hgi]
      apply add_le_add_left
      calc
        _ ≤ ∑ n ∈ s, Real.exp 1 * D * ((n:ℝ)^M * Real.exp (-1)^n) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [integral_const_mul]
          apply (mul_le_mul_of_nonneg_left (hu n (Finset.mem_Icc.mp hn).1) (ap n)).trans
          unfold a
          exact le_of_eq (by ring)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left ((series M).sum_le_tsum s
            (fun n _ => by positivity)) (by positivity)
    · filter_upwards [cone_ae hm] with q hq
      change ‖weight 3 (3*ε) x q‖ ≤ (∑ n ∈ s, a n * g n q) + Real.exp (-(N:ℝ))
      rw [wn]
      have nn (n : ℕ) (hn : n ∈ s) : 0 ≤ a n * g n q :=
        mul_nonneg (ap n) (hp n (Finset.mem_Icc.mp hn).1 q)
      have eq : 0 ≤ ε*q 3 := mul_nonneg he.le hq.1
      by_cases b : ε*q 3 < N
      · let n := ⌊ε*q 3⌋₊ + 1
        have hn : n ∈ s := Finset.mem_Icc.mpr ⟨Nat.succ_pos _,
          Nat.succ_le_of_lt (Nat.floor_lt eq |>.mpr b)⟩
        have lo : (n:ℝ) - 1 ≤ ε*q 3 := by
          simp only [n,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
          exact Nat.floor_le eq
        have up : ε*q 3 ≤ (n:ℝ) := by
          simpa [n] using (Nat.lt_floor_add_one (ε*q 3)).le
        refine le_add_of_le_of_nonneg (le_trans ?_ (Finset.single_le_sum nn hn)) (Real.exp_pos _).le
        apply le_trans _ (mul_le_mul_of_nonneg_left (hg n (Finset.mem_Icc.mp hn).1 q hq up) (ap n))
        rw [ae,sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
        linarith
      · exact le_add_of_nonneg_of_le (Finset.sum_nonneg nn)
          (Real.exp_le_exp.mpr (by linarith))
  have ht : Tendsto (fun N : ℕ => Real.exp (-(N:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have ht' := (ht.const_mul (m.real Set.univ)).const_add (Real.exp 1 * D * factor M)
  simpa using ge_of_tendsto ht' (Eventually.of_forall estimate)

end
end TargetReconstruction.Rotation.Pair
