import XuGap.RealBand
import XuGap.LevelSelection

/-!
# One initial test for the entire family of vacuum sectors

Fix the constants in the normalized band inequalities, then the
exponents and the tolerance. Only then choose a level. A proof
returning an unspecified smaller band in each sector would not
suffice for the common conclusion.
-/
noncomputable section
open Real Filter Topology
namespace XuGap

/-- Each sample uses the *same* scale e in all denominators. B is the
maximum norm of the compressed tensor and G its gradient counterpart.
The first bound is the transfer split, the second the Ward estimate. -/
structure TrialBounds (B G : ℝ → ℝ) (C T e : ℝ) : Prop where
  positive : 0 < e
  field : ∀ E, 0 ≤ B E
  grad : ∀ E, 0 ≤ G E
  lower : ∀ n, B (e/2) ≤ B (band e n)
  split : ∀ n m : ℕ, B (band e (n+1)) / e^5 ≤
    C * ((1/2:ℝ)^(3*m) + 2^(2*m) * (G (band e (n+1)) / e^6))
  quad : ∀ l : ℕ, 2 ≤ l → ∀ n : ℕ, G (band e (n+1)) / e^6 ≤
    C * 2^(4*l+8*n) * ((B (band e n)/e^5) * (B (band e n)/e^5)) +
      T * (1/2:ℝ)^(44*l+40*n)

theorem trial_tolerance (C T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (B G : ℝ → ℝ) (e : ℝ),
      TrialBounds B G C T e → B e ≤ δ * e^5 → B (e/2) = 0 := by
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt T (by norm_num : (1:ℝ) < 2)
  obtain ⟨k,a,l₀,hk,ha,hl⟩ := MassGapBootstrap.exponents_exist c t
  let l := l₀+2
  have hl' : a + 2*k + t + c + 26 ≤ 24*l := by omega
  refine ⟨(1/2:ℝ)^(a+12*l),by positivity,?_⟩
  intro B G e w start
  have he := w.positive
  let b (n : ℕ) := B (band e n) / e^5
  let g (n : ℕ) := G (band e n) / e^6
  have hb (n) : 0 ≤ b n := div_nonneg (w.field _) (by positivity)
  have hg (n) : 0 ≤ g n := div_nonneg (w.grad _) (by positivity)
  have split (n m : ℕ) :
      b (n+1) ≤ 2^c * ((1/2:ℝ)^(3*m) + 2^(2*m)*g (n+1)) :=
    (w.split n m).trans (mul_le_mul_of_nonneg_right hc.le
      (add_nonneg (by positivity) (mul_nonneg (by positivity) (hg _))))
  have quad (n : ℕ) : g (n+1) ≤ 2^(c+4*l+8*n) * (b n*b n) +
      2^t * (1/2:ℝ)^(44*l+40*n) := by
    rw [Nat.add_assoc c (4*l) (8*n),pow_add (2:ℝ) c]
    exact (w.quad l (by omega) n).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc.le (by positivity))
        (mul_self_nonneg _)) (mul_le_mul_of_nonneg_right ht.le (by positivity)))
  have init : b 0 ≤ (1/2:ℝ)^(a+12*l) := by
    rw [show b 0 = B e/e^5 by simp only [b,band_zero]]
    exact (div_le_iff₀ (by positivity : 0 < e^5)).mpr start
  have z := vanishes_real c t l k a b g (B (e/2)/e^5) hb hg
    (div_nonneg (w.field _) (by positivity)) hk ha hl' split quad init
    (fun n => div_le_div_of_nonneg_right (w.lower n) (by positivity))
  exact (div_eq_zero_iff.mp z).resolve_right (by positivity)

theorem common_empty_band {Λ : Type*} {f : ℕ → Λ → ℕ → ℝ}
    (hf : ∀ K, MeanSmall (f K)) (B G : Λ → ℝ → ℝ) {C T r : ℝ} (hr : 0 < r)
    (mono : ∀ l x y, 0 < x → x ≤ y → B l x ≤ B l y)
    (bounds : ∀ l e, 0 < e → e ≤ r → TrialBounds (B l) (G l) C T e)
    (lift : ∀ (l : ℕ → Λ) (j : ℕ → ℕ), Tendsto j atTop atTop →
      (∀ K, Tendsto (fun m => f K (l m) (j m)) atTop (𝓝 0)) →
      Tendsto (fun m => B (l m) (trialEnergy (j m)) / trialEnergy (j m)^5) atTop (𝓝 0)) :
    ∃ d : ℝ, 0 < d ∧ ∀ l, B l (2*d) = 0 := by
  obtain ⟨δ,hd,h⟩ := trial_tolerance C T
  apply common_threshold hf B (fun l d => B l (2*d) = 0) hd hr _ lift
  · intro l E he he' hs
    rw [show (2:ℝ)*(E/4) = E/2 by ring]
    exact h _ _ E (bounds l E he he') hs
  intro l x y hx hxy hz
  exact le_antisymm ((mono l (2*x) (2*y) (by positivity) (by linarith)).trans_eq hz)
    ((bounds l r hr le_rfl).field _)

#print axioms XuGap.trial_tolerance
#print axioms XuGap.common_empty_band
end XuGap
