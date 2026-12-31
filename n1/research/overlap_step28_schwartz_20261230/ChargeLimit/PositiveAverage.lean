import ChargeLimit.MomentAverage

/-! Passing from averaged moments to an operator identity almost
everywhere. A separate null set for each bounded-degree polynomial
suffices. Positivity is used only after the formal adjoint has been
placed inside the available word length bound. -/
noncomputable section
open MeasureTheory Filter Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Moment

variable {A B : Family} {m n : ℕ} {p : Bool} {M : Functional}

lemma test_left (A : Family)
    (h : ∀ u : Word, CompactWord u → u.length ≤ m → M ((fun T => product T u) * A) = 0)
    (hb : B ∈ words m) : M (B * A) = 0 := by
  induction hb using Submodule.span_induction with
  | mem _ hB =>
    obtain ⟨u,hu,hl,rfl⟩ := hB
    exact h u hu hl
  | zero => rw [zero_mul,map_zero]
  | add _ _ _ _ ih ik => rw [add_mul,map_add,ih,ik,add_zero]
  | smul z _ _ ih => rw [smul_mul_assoc,map_smul,ih,smul_zero]

lemma squared {R : QuantumTheory} (V : Kinematics R) (h : Adj (A R) (B R)) :
    (value R (B * A)).re = ‖(A R (vacuum V):R.H)‖^2 := by
  rw [value_eq V,Pi.mul_apply,Module.End.mul_apply]
  change (⟪(vacuum V:R.H),(B R (A R (vacuum V)):R.H)⟫_ℂ).re = _
  rw [← h.symm _ _]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) (A R (vacuum V):R.H)

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}

lemma Represents.of_zero (h : Represents P T n M) (ha : A ∈ words n)
    (hz : ∀ᵐ s ∂P, A (T s) = 0) : M A = 0 := by
  rw [h.average ha]
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with s hs
  by_cases V : Kinematics (T s)
  · rw [value_eq V,hs]; simp
  · simp [value,V]

theorem Represents.squared_zero (h : Represents P T n M)
    (hw : ∀ᵐ s ∂P, IsWightman (T s)) (ha : Form m p A) (hm : m + m ≤ n)
    (hB : B ∈ words m) (hb : ∀ {R : QuantumTheory}, Kinematics R → Adj (A R) (B R))
    (he : M (B * A) = 0) : ∀ᵐ s ∂P, A (T s) = 0 := by
  have hp : ∀ᵐ s ∂P, 0 ≤ (value (T s) (B * A)).re := by
    filter_upwards [hw] with s W
    rw [squared (kin W) (hb (kin W))]
    exact sq_nonneg _
  have hs := h.positive_zero (words_mono hm (mul hB ha.degree))
    (by rw [he,Complex.zero_re]) hp
  filter_upwards [hw,hs] with s W h₀
  rw [squared (kin W) (hb (kin W)),sq_eq_zero_iff,norm_eq_zero] at h₀
  exact ha.separating W (Subtype.ext h₀)

theorem Represents.separating (h : Represents P T n M)
    (hw : ∀ᵐ s ∂P, IsWightman (T s)) (ha : Form m p A) (hm : m + m ≤ n)
    (hz : ∀ u : Word, CompactWord u → u.length ≤ m → M ((fun R => product R u) * A) = 0) :
    ∀ᵐ s ∂P, A (T s) = 0 := by
  obtain ⟨B,hB,hb⟩ := adjoint ha.degree
  have he := test_left A hz hB
  exact h.squared_zero hw ha hm hB hb he

end ChargeLimit.Physical.Moment
