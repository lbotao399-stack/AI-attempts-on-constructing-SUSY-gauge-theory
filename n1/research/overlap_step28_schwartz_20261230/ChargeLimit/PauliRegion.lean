import ChargeLimit.Numerical

/-! Exact cone, including the vertex. This uses the article's
time-last convention and the sign of each of the three spatial
derivatives, without assuming boost covariance. -/
noncomputable section
open Paper Complex
namespace ChargeLimit.Spectral

def spin (u : Fin 2 → ℂ) (μ : Fin 4) : ℂ :=
  ∑ i, ∑ j, star (u i) * u j * sigma μ i j

def form (a b c d : ℝ) (x y : ℂ) : ℝ :=
  a * (x.re^2+x.im^2) + b * (y.re^2+y.im^2) - 2*c*(x.re*y.re+x.im*y.im) +
    2*d*(x.im*y.re-x.re*y.im)

set_option maxHeartbeats 600000 in
lemma spin_weight (p : Fin 4 → ℝ) (x y : ℂ) :
    (weight (spin ![x,y]) p).re = form (p 3-p 2) (p 3+p 2) (p 0) (p 1) x y := by
  have h₀ : sigma 0 = !![0,1;1,0] := rfl
  have h₁ : sigma 1 = !![0,-I;I,0] := rfl
  have h₂ : sigma 2 = !![1,0;0,-1] := rfl
  have h₃ : sigma 3 = !![1,0;0,1] := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  simp only [weight,Fin.sum_univ_four,spin,Fin.sum_univ_two,h₀,h₁,h₂,h₃]
  simp [metric,show (0:Fin 4) ≠ 3 by decide,show (1:Fin 4) ≠ 3 by decide,
    show (2:Fin 4) ≠ 3 by decide,form,mul_re,mul_im]
  ring

lemma form_cone {a b c d : ℝ} (h : ∀ x y, 0 ≤ form a b c d x y) :
    0 ≤ a+b ∧ c^2 + d^2 ≤ a*b := by
  have ha : 0 ≤ a := by simpa [form] using h 1 0
  have hb : 0 ≤ b := by simpa [form] using h 0 1
  refine ⟨add_nonneg ha hb,?_⟩
  have he (r : ℝ) : 0 ≤ a*(c^2+d^2) + b*r^2 - 2*(c^2+d^2)*r := by
    refine (h ⟨c,-d⟩ r).trans_eq ?_
    simp [form]
    ring
  have hf (r : ℝ) : 0 ≤ a*r^2 + b*(c^2+d^2) - 2*(c^2+d^2)*r := by
    refine (h r ⟨c,d⟩).trans_eq ?_
    simp [form]
    ring
  rcases ha.eq_or_lt with h₁|h₁
  · rcases hb.eq_or_lt with h₂|h₂
    · have hz := he 1
      rw [← h₁,← h₂] at hz ⊢
      nlinarith only [hz]
    · apply le_of_mul_le_mul_left _ h₂
      linarith only [hf b]
  · apply le_of_mul_le_mul_left _ h₁
    linarith only [he a]

lemma cone (p : Fin 4 → ℝ) (h : ∀ u, 0 ≤ (weight (spin u) p).re) :
    0 ≤ p 3 ∧ 0 ≤ lorentzForm p p := by
  have hc := form_cone (a:=p 3-p 2) (b:=p 3+p 2) (c:=p 0) (d:=p 1)
    (fun x y => (h ![x,y]).trans_eq (spin_weight p x y))
  refine ⟨by linarith only [hc.1],?_⟩
  simp [lorentzForm,metric,Fin.sum_univ_four,show (0:Fin 4) ≠ 3 by decide,
    show (1:Fin 4) ≠ 3 by decide,show (2:Fin 4) ≠ 3 by decide]
  linarith only [hc.2]

end ChargeLimit.Spectral
