import ExteriorRead.Direct
import ExteriorRead.Creation

/-! Sum the two-filter estimate without dividing by an occupation
probability. The one common uncut vector need only be nonzero. -/

namespace ExteriorRead
open Matrix
open scoped InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {κ τ : Type} [Fintype κ] [Fintype τ]

theorem double_sum (ξ : E) (U : κ → Creator ξ) (W : τ → E)
    (b : κ → τ → ℂ) (P : E →ₗ[ℂ] F) (hp : ∀ t, ‖P t‖ ≤ ‖t‖) :
    ‖ξ‖ * (∑ i, ∑ j, ‖P ((U i).A (W j) + b i j • ξ)‖) ≤
      (∑ i, ‖(U i).A ξ‖) * (∑ j, ‖W j‖) + ‖ξ‖ * (total b * ‖P ξ‖) := by
  calc
    _ ≤ ∑ i, ∑ j, (‖(U i).A ξ‖ * ‖W j‖ + ‖ξ‖ * (‖b i j‖ * ‖P ξ‖)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        read_double (U i) (W j) (b i j) P hp
    _ = _ := by
      rw [Finset.sum_mul]
      simp only [total, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

theorem compress_sum {x u v b m d z f t : ℝ} (hz : 0 < z) (hm : 0 ≤ m)
    (h : z*x ≤ u + z*(b*f)) (hu : u ≤ t*v) (ht : 0 ≤ t)
    (hv : m*v ≤ 2*d*z*f) (hb : m*b ≤ (d+1)*t) (hf : 0 ≤ f) :
    m*x ≤ (3*d+1)*t*f := by
  apply le_of_mul_le_mul_left _ hz
  have h₁ := mul_le_mul_of_nonneg_left (h.trans (add_le_add_right hu _)) hm
  have h₂ := mul_le_mul_of_nonneg_left hv ht
  have h₃ := mul_le_mul_of_nonneg_left hb (mul_nonneg hz.le hf)
  linarith

variable {ι α : Type} [Fintype ι] [Fintype α]

/-- The physical reading is any contraction with small value on
the common uncut vector. Examples are charge two and the orthogonal complement. -/
theorem pair_price (X : Matrix α ι ℂ) {R T : ℝ} (L : Frame κ ι R) (G : Frame τ ι T)
    {ξ : E} (U : κ → Creator ξ) (W : τ → E)
    (b : κ → τ → ℂ) (P : E →ₗ[ℂ] F) (hp : ∀ t, ‖P t‖ ≤ ‖t‖)
    (hl : ∀ i, ‖(U i).A ξ‖ = ‖col X L i‖) (hg : ∀ j, ‖W j‖ = ‖col X G j‖)
    {m d f : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ T) (hm : 0 ≤ m)
    (hz : 0 < ‖ξ‖) (hf : ‖P ξ‖ ≤ f)
    (hv : m*energy X ≤ 2*d*‖ξ‖*f)
    (hb : m*total b ≤ (d+1)*(R*T)) :
    m*(∑ i, ∑ j, ‖P ((U i).A (W j) + b i j • ξ)‖) ≤ (3*d+1)*(R*T)*f := by
  have h := double_sum ξ U W b P hp
  simp only [hl, hg] at h
  have hb' := mul_le_mul_of_nonneg_left hf (total_nonneg b)
  have he := h.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hb' hz.le))
  exact compress_sum hz hm he (two_column_sum X L G hr ht) (mul_nonneg hr ht)
    hv hb ((norm_nonneg _).trans hf)

end ExteriorRead

#print axioms ExteriorRead.double_sum
#print axioms ExteriorRead.compress_sum
#print axioms ExteriorRead.pair_price
