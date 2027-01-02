import OrbitTranslate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Exact averaging on one translation axis

A scalar integral of localized translates agrees with the initial
functional on its invariant compact test domain. The verification uses
only finite sums of smooth functions and ordinary scalar integrals. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Paper.Occupied.Axis
open Filter MeasureTheory
open scoped Topology SchwartzMap
noncomputable section

private theorem tile_sum {N : ℕ} {x u : ℝ} (hx : |x|+1 < (N:ℝ)) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∑ j ∈ Finset.range (2*N), tile (x - (u + (j - (N:ℝ)))) = 1 := by
  let a (j : ℕ) : ℂ := Real.smoothTransition (x - (u+(j-(N:ℝ)))+1)
  have h (j : ℕ) : tile (x - (u+(j-(N:ℝ)))) = a j - a (j+1) := by
    unfold tile a
    rw [show x - (u+((↑(j+1):ℝ)-(N:ℝ)))+1 = x - (u+(j-(N:ℝ))) by push_cast; ring]
  rw [Finset.sum_congr rfl (fun j _ => h j),Finset.sum_range_sub']
  have h1 : 1 ≤ x - (u+((↑(0:ℕ):ℝ)-(N:ℝ)))+1 := by
    norm_num
    linarith [neg_le_abs x,hu.2]
  have h2 : x - (u+((↑(2*N):ℝ)-(N:ℝ)))+1 ≤ 0 := by
    push_cast
    linarith [le_abs_self x,hu.1]
  unfold a
  rw [Real.smoothTransition.one_of_one_le h1,Real.smoothTransition.zero_of_nonpos h2]
  simp

private theorem sum_integral (g : ℝ → ℂ) (hg : Continuous g) (N : ℕ)
    (hs : Function.support g ⊆ Set.Ioc (-(N:ℝ)) N)
    (c : ℂ) (hc : ∀ u ∈ Set.Icc (0:ℝ) 1,
      ∑ j ∈ Finset.range (2*N), g (u+(j-(N:ℝ))) = c) : (∫ t, g t) = c := by
  let a (j : ℕ) := (j:ℝ) - (N:ℝ)
  have ha (j : ℕ) : a (j+1) = 1+a j := by unfold a; push_cast; ring
  have h0 : a 0 = -(N:ℝ) := by simp [a]
  have hN : a (2*N) = (N:ℝ) := by unfold a; push_cast; ring
  calc
    _ = ∫ t in a 0..a (2*N), g t := by
      rw [h0,hN,intervalIntegral.integral_eq_integral_of_support_subset hs]
    _ = ∑ j ∈ Finset.range (2*N), ∫ t in a j..a (j+1), g t :=
      (intervalIntegral.sum_integral_adjacent_intervals (a:=a)
        (fun _ _ => hg.intervalIntegrable _ _)).symm
    _ = ∑ j ∈ Finset.range (2*N), ∫ u in (0:ℝ)..1, g (u + a j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_comp_add_right,zero_add,ha]
    _ = ∫ u in (0:ℝ)..1, ∑ j ∈ Finset.range (2*N), g (u + a j) :=
      (intervalIntegral.integral_finsetSum (f:=fun j u => g (u + a j))
        (fun _ _ => (hg.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)).symm
    _ = ∫ _u in (0:ℝ)..1, c :=
      intervalIntegral.integral_congr (fun u hu => hc u (by rwa [Set.uIcc_of_le zero_le_one] at hu))
    _ = c := by simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E →L[ℝ] ℝ) (v : E) (T : 𝓢(E,ℂ) →L[ℂ] ℂ)

/-- The localized average before packaging it as a continuous functional. -/
def average (f : 𝓢(E,ℂ)) : ℂ := ∫ t : ℝ, T (localize φ v t f)

theorem average_translation (f : 𝓢(E,ℂ)) (s : ℝ) :
    average φ v T (orbitTranslate (s • v) f) = average φ v T f := by
  have h (t : ℝ) : localize φ v t (orbitTranslate (s • v) f) = localize φ v (t+s) f := by
    ext x
    simp only [localize_apply,orbitTranslate_apply,add_smul,add_assoc]
  unfold average
  simp_rw [h]
  exact integral_add_right_eq_self (fun t => T (localize φ v t f)) s

theorem average_preserves (z : E) (hz : φ z = 0)
    (h : ∀ f, T (orbitTranslate z f) = T f) (f : 𝓢(E,ℂ)) :
    average φ v T (orbitTranslate z f) = average φ v T f := by
  have he (t : ℝ) : localize φ v t (orbitTranslate z f) = orbitTranslate z (localize φ v t f) := by
    ext x
    simp only [localize_apply,orbitTranslate_apply,map_add,hz,add_zero,add_right_comm x z]
  unfold average
  simp_rw [he,h]

theorem average_agrees (he : φ v = 1) {K : Set E}
    (hT : ∀ g : 𝓢(E,ℂ), HasCompactSupport g → tsupport g ⊆ K →
      ∀ t : ℝ, T (orbitTranslate (t • v) g) = T g)
    (f : 𝓢(E,ℂ)) (hf : HasCompactSupport f) (hs : tsupport f ⊆ K) :
    average φ v T f = T f := by
  let G (t : ℝ) := orbitTranslate (-(t • v)) (localize φ v t f)
  have hg (t : ℝ) (x : E) : G t x = tile (φ x - t) * f x := by
    unfold G
    rw [orbitTranslate_apply,localize_apply,map_add,map_neg,map_smul,he,
      smul_eq_mul,mul_one,← sub_eq_add_neg,neg_add_cancel_right]
  have hs' (t : ℝ) : tsupport (G t) ⊆ tsupport f := by
    refine closure_mono (fun x hx => ?_)
    change G t x ≠ 0 at hx
    exact fun h => hx (by rw [hg,h,mul_zero])
  have hread (t : ℝ) : T (localize φ v t f) = T (G t) := by
    have H := hT (G t) (hf.of_isClosed_subset (isClosed_tsupport _) (hs' t)) ((hs' t).trans hs) t
    rw [show orbitTranslate (t • v) (G t) = localize φ v t f by
      unfold G
      rw [orbitTranslate_comp,add_neg_cancel]
      ext x
      rw [orbitTranslate_apply,add_zero]] at H
    exact H
  obtain ⟨C,hC⟩ := hf.exists_bound_of_continuousOn φ.continuous.continuousOn
  obtain ⟨N,hN⟩ := exists_nat_gt (C+1)
  have hbound (x : E) (hx : f x ≠ 0) : |φ x|+1 < (N:ℝ) :=
    lt_of_le_of_lt (add_le_add_left (hC x (subset_tsupport f hx)) 1) hN
  apply sum_integral (fun t => T (localize φ v t f)) (T.continuous.comp (localize_continuous φ v f)) N
  · intro t ht
    change T (localize φ v t f) ≠ 0 at ht
    rw [hread] at ht
    by_contra ht'
    apply ht
    have h0 : G t = 0 := by
      ext x
      rw [hg]
      by_cases hx : f x = 0
      · rw [hx,mul_zero]; rfl
      · have hz : tile (φ x - t) = 0 := by
          by_contra hn
          have ha := abs_le.mp (tile_strip hn)
          have hb := hbound x hx
          apply ht'
          constructor <;> linarith [le_abs_self (φ x),neg_le_abs (φ x)]
        rw [hz,zero_mul]; rfl
    rw [h0,map_zero]
  · intro u hu
    simp_rw [hread]
    rw [← map_sum]
    apply congrArg T
    ext x
    simp only [sum_apply,hg,← Finset.sum_mul]
    by_cases hx : f x = 0
    · rw [hx,mul_zero]
    · rw [tile_sum (hbound x hx) hu,one_mul]

end
end Paper.Occupied.Axis
