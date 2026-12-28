import XuGap.ChiralDilation

/-!
# Reading a chiral polynomial from two halvings

The common change-of-variables factor selects at most one degree.
The argument only uses four real values. In particular it does not
use an index theorem or a hypothesis on the zero-mode count.
-/

noncomputable section
namespace XuGap

def dyadicScale (f : ℝ → ℝ) (L R : ℂ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t ∧ (f t : ℂ)^2 * R = L * (f (t/2) : ℂ)^2

variable {f : ℝ → ℝ} {L R : ℂ}

theorem dyadicScale.cross (h : dyadicScale f L R) (hL : L ≠ 0)
    {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    f (s/2) * f t = f (t/2) * f s := by
  have h₂ {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : u/2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  apply (sq_eq_sq₀ (mul_nonneg (h _ (h₂ hs)).1 (h _ ht).1)
    (mul_nonneg (h _ (h₂ ht)).1 (h _ hs).1)).mp
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ hL
  rw [Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_mul,
    mul_pow, mul_pow, ← mul_assoc, ← (h _ hs).2, ← mul_assoc L, ← (h _ ht).2]
  ring

theorem dyadicScale.select (h : dyadicScale f L R) (hL : L ≠ 0)
    {a b c : ℝ} (hp : ∀ t ∈ Set.Icc (0:ℝ) 1, f t = a + t*b + t^2*c) :
    (0 ≤ a ∧ b = 0 ∧ c = 0) ∨
    (a = 0 ∧ 0 ≤ b ∧ c = 0) ∨
    (a = 0 ∧ b = 0 ∧ 0 ≤ c) := by
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have hh : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have hq : (1/2/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have ha := (h _ h0).1
  have hz := (h _ h1).1
  rw [hp _ h0] at ha
  rw [hp _ h1] at hz
  norm_num at ha hz
  by_cases he : a = 0
  · have hsq := h.cross hL hh h1
    rw [hp _ hq, hp _ h1, hp _ hh, he] at hsq
    have hbc : b*c = 0 := by linear_combination 16 * hsq
    rcases mul_eq_zero.mp hbc with hb | hc
    · exact Or.inr (Or.inr ⟨he,hb,by linarith⟩)
    · exact Or.inr (Or.inl ⟨he,by linarith,hc⟩)
  · have hf {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f t = f (t/2) := by
      have hft := h.cross hL h0 ht
      rw [zero_div, hp _ h0, mul_comm (f (t/2))] at hft
      exact mul_left_cancel₀ (by simpa using he) hft
    have hx := hf h1
    have hy := hf hh
    rw [hp _ h1, hp _ hh] at hx
    rw [hp _ hh, hp _ hq] at hy
    exact Or.inl ⟨ha, by linarith, by linarith⟩

theorem dyadicScale.degree_two (h : dyadicScale f L R) (hL : L ≠ 0)
    {a b c : ℝ} (hp : ∀ t ∈ Set.Icc (0:ℝ) 1, f t = a + t*b + t^2*c) (hc : c ≠ 0) :
    a = 0 ∧ b = 0 ∧ 0 < c ∧ 16 * R = L := by
  obtain ⟨ha,hb,hpos⟩ := ((h.select hL hp).resolve_left (fun h => hc h.2.2)).resolve_left
    (fun h => hc h.2.2)
  refine ⟨ha,hb,lt_of_le_of_ne hpos hc.symm,?_⟩
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have hh : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have he := (h _ h1).2
  rw [hp _ h1, hp _ hh, ha, hb] at he
  push_cast at he
  apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc))
  linear_combination 16 * he

end XuGap

#print axioms XuGap.dyadicScale.cross
#print axioms XuGap.dyadicScale.select
#print axioms XuGap.dyadicScale.degree_two
