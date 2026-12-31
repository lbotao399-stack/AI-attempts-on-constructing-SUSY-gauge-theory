import TargetReconstruction.FluxInputs.EndsEst
import TargetReconstruction.FluxInputs.EndsScale
import TargetReconstruction.FluxInputs.EndsFast

namespace TargetReconstruction.Flux.Ends
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {G : Points V} {k : ℕ} {D : Module.End ℂ V}

variable {Ω : T.domain} {X : ℕ → T.domain}
set_option linter.unusedSectionVars false

/-- The lattice mean differs from a constant by at most the largest deviation. -/
theorem avg_bound {n : ℕ} (hn : 1 ≤ n) (f : (Fin 3 → Fin n) → ℂ) (z : ℂ) (B : ℝ)
    (h : ∀ a, ‖z - f a‖ ≤ B) : ‖z - conj (((n : ℂ)^3)⁻¹) * ∑ a, f a‖ ≤ B := by
  have card : Fintype.card (Fin 3 → Fin n) = n ^ 3 := by simp
  have pos : 0 < n := hn
  have e : z - conj (((n : ℂ)^3)⁻¹) * ∑ a, f a =
      ((n : ℂ)^3)⁻¹ * ∑ a, (z - f a) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,
      Nat.cast_pow,mul_sub,inv_mul_cancel_left₀ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr pos.ne'))]
    simp
  rw [e,norm_mul,norm_inv,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ ((n : ℝ)^3)⁻¹ * ∑ _ : Fin 3 → Fin n, B := by
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun a _ => h a)) (by positivity)
    _ = B := by
      rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,Nat.cast_pow,
        inv_mul_cancel_left₀ (by positivity)]

/-- Covariance identifies translation of the vector with moving every test function. -/
theorem translated (W : Wightman o T) (hΩ : (Ω:T.H) = T.vacuum) (a : Space)
    (v : Fin k → V) (f : Fin k → Test) :
    T.poincare a 1 (T.word (List.ofFn fun i => (v i,f i)) Ω) = T.word (moved v f a) Ω := by
  induction k with
  | zero =>
    simp only [moved,List.ofFn_zero,Theory.word,List.foldr_nil,hΩ,W.vacuum_invariant]
  | succ k ih =>
    rw [List.ofFn_succ,moved,List.ofFn_succ]
    exact Ward.Orthogonal.translate_field W a _ _
      (ih (fun i => v i.succ) (fun i => f i.succ))

/-- Translation invariance bounds the cost of replacing a word by its spatial mean. -/
theorem mean_cost (W : Wightman o T) (hΩ : (Ω:T.H) = T.vacuum) (v : Fin k → V)
    (f : Fin k → Test) (x : T.domain) (n : ℕ) (hn : 1 ≤ n) (B : ℝ)
    (h : ∀ a : Spatial, ‖a‖ ≤ n → ‖T.poincare (inSpace a) 1 x - x‖ ≤ B) :
    ‖⟪T.word (List.ofFn fun i => (v i,f i)) Ω, x⟫_ℂ - ⟪meanWord T Ω v f n, x⟫_ℂ‖ ≤
      ‖T.word (List.ofFn fun i => (v i,f i)) Ω‖ * B := by
  rw [meanWord,inner_smul_left,sum_inner]
  apply avg_bound hn
  intro a
  let b : Spatial := fun i => (a i : ℝ)
  have hb : ‖b‖ ≤ n := by
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun i => ?_
    simp only [b,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (a i).isLt.le
  let U := T.poincare (inSpace b) 1
  let y := T.word (List.ofFn fun i => (v i,f i)) Ω
  change ‖⟪(y : T.H), (x : T.H)⟫_ℂ - ⟪(T.word (moved v f (inSpace b)) Ω : T.H), (x : T.H)⟫_ℂ‖ ≤ _
  rw [← translated W hΩ,← U.inner_map_map (y : T.H) (x : T.H)]
  change ‖⟪U y, U x⟫_ℂ - ⟪U y, (x:T.H)⟫_ℂ‖ ≤ _
  rw [← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [U.norm_map]
  exact mul_le_mul_of_nonneg_left (h b hb) (norm_nonneg _)

/-- The translation cost tends to zero for truncated words. -/
theorem cost_lim (W : Wightman o T) (reg : Regular T) (hΩ : (Ω:T.H) = T.vacuum)
    (hx : Estimate T X) (v : Fin k → V) (f : Fin k → Test) :
    Tendsto (fun R => ⟪T.word (clip R (List.ofFn fun i => (v i,f i))) Ω,X R⟫_ℂ -
      ⟪meanWord T Ω v (fun i => trunc R (f i)) (side R),X R⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := hx.bounds
  have l := (clip_lim W reg (List.ofFn fun i => (v i,f i)) Ω).norm.mul
    (shift_lim.const_mul C).sqrt
  rw [mul_zero,Real.sqrt_zero,mul_zero] at l
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [side_le] with R hR
  simp only [clip,List.map_ofFn,comp_def]
  apply mean_cost W hΩ v (fun i => trunc R (f i)) _ _ (side_one R)
  intro a ha
  apply Real.le_sqrt_of_sq_le
  refine ((h R).2 a (ha.trans hR)).trans ?_
  rw [← mul_div_assoc]
  have hr := rad_pos R
  gcongr

/-- The mean of a truncated odd word paired with the current tends to zero. -/
theorem mean_pair (M : MeanOddNode) (W : Wightman o T) (reg : Regular T)
    (hΩ : (Ω:T.H) = T.vacuum) (hx : Estimate T X) (v : Fin k → V) (f : Fin k → Test)
    (e : Fin k → ℂ) (he : ∀ i, (e i = 1 ∨ e i = -1) ∧ o.par (v i) = e i • v i)
    (odd : ∏ i, e i = -1) :
    Tendsto (fun R => ⟪meanWord T Ω v (fun i => trunc R (f i)) (side R), X R⟫_ℂ)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := hx.bounds
  obtain ⟨A,s,hm⟩ := M V o T W reg _ v e he odd
  have l := (mean_lim.const_mul (A*C)).mul (tendsto_finsetProd Finset.univ fun i _ =>
    (((sem_cont s).tendsto (f i)).comp (trunc_lim (f i))).pow 2)
  rw [mul_zero,zero_mul] at l
  apply sq_lim
  refine squeeze_zero (fun _ => sq_nonneg _) (fun R => ?_) l
  have bound := hm Ω hΩ (2 * len R) (by linarith [len_one R]) (fun i => trunc R (f i))
    (fun i => trunc_support R (f i)) (side R) (side_one R)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul bound (h R).1 (sq_nonneg _) ((sq_nonneg _).trans bound)).trans_eq ?_
  simp only [comp_apply,sem]
  ring

end
end TargetReconstruction.Flux.Ends
